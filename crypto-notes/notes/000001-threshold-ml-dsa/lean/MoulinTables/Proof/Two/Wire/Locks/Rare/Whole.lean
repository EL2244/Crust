import MoulinTables.Proof.Two.Wire.Locks.Rare.Guess
import MoulinTables.Proof.Two.Wire.Locks.Rare.KeepsAll

/-! # The chance that a guess at a shut key is true -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (blur_test lazy_or lazy_pure)
open MoulinTables.Wire.Locks (coupled_and test_stays)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {I : Board R × Side R → Offs R → Prop}

abbrev State (R : Rings p) := (Board R × Side R) × Offs R
variable (C C') in
/-- The last board, with a record of what has shown and a way `f` to read the tables. -/
def step (f : (x : Post R) → State R → (z : Table R) → Deep R z.Val) (x : Post R) (t : State R) : Deep R (x.Reply × State R) :=
  (fun r => (r.1, r.2, after C t.2 t.1.1 x)) <$> deep (f x t) (full C C' x t.1)
variable (C C' I) in
def lean (m : Mode) := step C C' fun x t => if I t.1 t.2 then masked C' m (after C t.2 t.1.1 x) else split
theorem leaves_deep {α : Type} {P : α → Prop} {x : Wide R α} (h : Leaves P x) (f) (K : Cells' R) : ∀ r ∈ (lawWith (ro Fine.law) (deep f x) K).support, P r.1 := by
  intro r hr
  rw [deep, lawWith_via] at hr
  exact lawWith_leaves h K r hr
variable (C') in
def Logged (t : State R) : Prop := ∀ g ∈ t.1.2.log, Named' (R := R) C' g.1
theorem post (k : Keeps C C' I) {m} {x : Post R} {t : State R} (h : I t.1 t.2) (n : Logged C' t) (K : Cells' R) :
    ∀ r ∈ (lawWith (ro Fine.law) (deep (masked C' m (after C t.2 t.1.1 x)) (full C C' x t.1)) K).support,
      I r.1.2 (after C t.2 t.1.1 x) ∧ Logged C' (r.1.2, after C t.2 t.1.1 x) := fun r hr => by
  obtain ⟨a, b⟩ := leaves_deep (k.step x t.1 t.2 h) _ K r hr
  refine ⟨a, fun g m => ?_⟩
  rcases b with b | ⟨-, -, g', b, -, c⟩ <;> rw [b] at m
  exacts [n g m, (List.mem_cons.1 m).elim (· ▸ c) (n g)]

theorem touch_sim (k : Keeps C C' I) : MoulinCores.Sim (fun (s s' : State R × Cells' R) => s.1 = s'.1 ∧ I s.1.1 s.1.2 ∧ Logged C' s.1 ∧ Fresh C' s.1.2 s.2 s'.2)
    (under (ro Fine.law) (lean C C' I .read)) (under (ro Fine.law) (lean C C' I .touch)) := by
  rintro x ⟨t, K⟩ ⟨_, K'⟩ ⟨rfl, h, n, e⟩
  simp only [under, lean, step, if_pos h, lawWith_map, PMF.map_comp]
  refine Coupled.map ?_
  exact (coupled_and (alike_masked _ K K' (e.next (k.stays x t.1 t.2 h))) (post k h n K)).mono
    (fun r r' ⟨⟨a, b⟩, c, d⟩ => ⟨by simp [a], by simp [a], c, d, b⟩) le_rfl le_rfl
theorem free_step (F : Locks.Fine (R := R) C C' ε) (k : Keeps C C' I) (x : Post R) (s : State R × Cells' R)
    (h : I s.1.1 s.1.2 ∧ Logged C' s.1 ∧ Shut C' s.1.2 s.2) :
    (∀ r ∈ (under (ro Fine.law) (lean C C' I .free) x s).support, I r.2.1.1 r.2.1.2 ∧ Logged C' r.2.1 ∧ Shut C' r.2.1.2 r.2.2) ∧
    mean (under (ro Fine.law) (lean C C' I .free) x s) (fun r => risk C' r.2.1.2 r.2.1.1.2.log r.2.2) ≤
      risk C' s.1.2 s.1.1.2.log s.2 + (counted x).toNat * .ofReal ε := by
  obtain ⟨t, K⟩ := s
  obtain ⟨i, n, sh⟩ := h
  obtain ⟨sh', mv⟩ := sh.next (k.stays x t.1 t.2 i) (k.grows x t.1 t.2 i)
  simp only [under, lean, step, if_pos i, lawWith_map, PMF.map_comp, mean_map]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨(post k i n K y hy).1, (post k i n K y hy).2, sh'.free _ y hy⟩
  refine le_trans ?_ (add_le_add (risk_moved n mv) le_rfl)
  rw [risk, ← test_stays (deep (masked C' .free (after C t.2 t.1.1 x)) (full C C' x t.1)), ← mean_const
    (lawWith (ro Fine.law) (deep (masked C' .free (after C t.2 t.1.1 x)) (full C C' x t.1)) K) ((counted x).toNat * ENNReal.ofReal ε), ← mean_add]
  refine mean_mono _ fun r hr => ?_
  rcases (leaves_deep (k.step x t.1 t.2 i) _ K r hr).2 with l | ⟨c, e, g, l, o, m⟩
  · simp only [comp_apply, risk, l]; exact le_self_add
  · simp only [comp_apply, risk, l, c, Bool.toNat_true, Nat.cast_one, one_mul]
    refine (lazy_or _ _ _).trans ((add_le_add (guess_le F (sh'.free _ r hr) g (e.symm ▸ o) m) le_rfl).trans_eq (add_comm _ _))

theorem rare_of (kept : Kept') : Locks.Rare := fun p R C C' ε D n F calls => by
  obtain ⟨I, k⟩ := kept p R C C' ε F
  let L (h : (x : Post R) → State R → Deep R (x.Reply × State R)) (φ : State R → Offs R) :=
    mean (lawWith (under (ro Fine.law) h) D ((({}, {}), {}), fun _ => none)) fun r => risk C' (φ r.2.1) r.2.1.1.2.log r.2.2
  have e₀ : lazy Fine.law (deep split (losing C C' (around C C' ⟨true, true, true⟩ D))) (fun _ => none) True =
      L (step C C' fun _ _ => split) fun _ => {} := by
    have a : deep split (losing C C' (around C C' ⟨true, true, true⟩ D)) =
        (D.serve (fun x t => deep split (full C C' x t)) ({}, {}) >>= fun r => deep split (anyTrue C' r.2.2.log)) := by
      simp only [losing, around, serve_map, serve_serve_pair, deep, via_bind, via_map, bind_map_left, via_serve, full]
    have b (l : List (Guess R)) (K : Cells' R) : lazy Fine.law (deep split (anyTrue C' l)) K True = risk C' {} l K := by
      have := blur_of_fixed (ν := Fine.law) (fun g => fixed_someTrue (C' := C') g l) _ pure K
      simp only [bind_pure] at this
      rw [this, risk]
    have c := lawWith_abs (h := under (ro Fine.law) (step C C' fun _ _ => split)) (h' := under (ro Fine.law) fun x t => deep split (full C C' x t))
      (fun s : State R × Cells' R => (s.1.1, s.2)) (fun x s => by simp only [under, step, lawWith_map, PMF.map_comp]; rfl) D ((({}, {}), {}), fun _ => none)
    rw [a, Blur.lazy_seq, ← mean_ind_true, mean_bind, mean_lawWith_serve, ← c, mean_map]
    simp only [mean_ind_true, b, L]
  have e₁ : L (step C C' fun _ _ => split) (fun _ => {}) = L (lean C C' I .read) fun _ => {} :=
    blur_test (ν := Fine.law) (k := step C C' fun _ _ => split) (k' := lean C C' I .read) (fun x t => by
      unfold lean step; beta_reduce; split_ifs with h
      exacts [(blur_masked (k.blind x t.1 t.2 h)).left _, Blur.refl _]) D _ _ fun r => someTrue C' {} r.2.1.2.log
  have e₂ : L (lean C C' I .read) (fun _ => {}) ≤ L (lean C C' I .touch) (·.2) := by
    have := (touch_sim k).run D (s := ((({}, {}), {}), fun _ => none)) (t := ((({}, {}), {}), fun _ => none))
      ⟨rfl, k.start, nofun, ⟨fun _ _ => rfl, fun _ _ => .inr (.inl ⟨rfl, rfl⟩)⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
      (fun r => risk C' {} r.2.1.1.2.log r.2.2) (fun r => risk C' r.2.1.2 r.2.1.1.2.log r.2.2) (fun _ => PMF.coe_le_one _ _) fun r r' c => by
        rw [← c.2.1]; exact risk_moved c.2.2.2.1 c.2.2.2.2.1
    rwa [one_mul, add_zero] at this
  have e₃ : L (lean C C' I .touch) (·.2) = L (lean C C' I .free) (·.2) :=
    blur_test (ν := Fine.law) (k := lean C C' I .touch) (k' := lean C C' I .free) (fun x t => by
      unfold lean step; beta_reduce; split_ifs with h
      exacts [(blur_free _ _).left _, Blur.refl _]) D _ _ fun r => someTrue C' r.2.2 r.2.1.2.log
  refine (odds_split _).trans ((e₀.trans e₁).le.trans (e₂.trans (e₃.le.trans ?_)))
  have := mean_lawWith_le_calls (h := under (ro Fine.law) (lean C C' I .free)) (Ψ := fun t => risk C' t.1.2 t.1.1.2.log t.2)
    (Inv := fun _ s => I s.1.1 s.1.2 ∧ Logged C' s.1 ∧ Shut C' s.1.2 s.2) (c := fun _ => false) (fun x t _ _ i => (free_step F k x t i).1)
    (fun x t _ _ i => (free_step F k x t i).2) calls (Prog.Calls.none D 0).law (s := ((({}, {}), {}), fun _ => none))
    ⟨k.start, nofun, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  refine this.trans_eq ?_
  rw [show risk C' ({} : Offs R) [] (fun _ => none) = 0 by simp [risk, someTrue, lazy_pure], zero_add]
theorem rare : Locks.Rare := rare_of kept

end MoulinTables.Two.Wire.Locks.Rare
