import AllLive.Proof.Deal.CpaRun
import AllLive.Proof.Sessions.Once
/-! # The proof of Fakes -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key)
variable {G : Setting} {α : Type}

theorem via_empty {W : Empty → Type} (p : Prog Empty W α) (r : (e : Empty) → Prog Empty W (W e)) : p.via r = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask e k ih => exact e.elim
theorem map_is_true (q : PMF Bool) : (q.map (· = true)) True = q true := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
/-- The run of the distinguisher on a key and a challenge. -/
theorem toCpa_run (A : Adversary G) (j : G.Party) (x : G.κ.EK × G.κ.CT × Key) : fixed (fun _ => ()) ((toCpa j).run A x) true =
    avg (unif (G.Party → Dig)) fun seeds => lazy apartLaw (runOf A (update (eks seeds) j x.1)
      fun ek => deal own (hybrid j x.2 ek) ek) (fun _ => none) true := by
  rw [Layer.run, fixed_aside, raise_bind]
  refine (bind_true ..).trans (congrArg _ (funext fun seeds => ?_))
  congr 2
  · funext z; cases z <;> rfl
  · refine (raise_bind ..).trans ?_
    rw [raise_serve]
    refine (congrArg₂ (· >>= ·) (serve_embed (update (eks seeds) j x.1, x.2, ·) (h := hostOf (update (eks seeds) j x.1) _)
      (fun y s => ?_) _ _) (funext fun r => raise_lower _)).trans (bind_map_left ..)
    rcases y with z | y
    · rfl
    · exact (raise_map ..).trans (congrArg _ (raise_lower _))
variable (j : G.Party) (real : Bool)
/-- The chance that the distinguisher accepts, with the shared key or with a uniform one. -/
def cpaSide (A : Adversary G) : ℝ := (avg (unif Dig) fun s => avg (unif Key) fun v => avg (unif Key) fun u =>
  fixed (fun _ => ()) ((toCpa j).run A ((G.κ.gen s).1, challenge real (G.κ.gen s).1 v u)) true).toReal
theorem advCpa_eq (A : Adversary G) : advCpa A j = cpaSide j true A - cpaSide j false A := by
  have e (x) (f) : fixed (fun _ => ()) (Prog.via f ((· = true) <$> ((toCpa j).run A x).via
      (fun e => e.elim) : Prog (Empty ⊕ G.κ.CT) (Two Nothing fun _ => Option Key) Prop) : Prog Empty Nothing Prop) True =
      fixed (fun _ => ()) ((toCpa j).run A x) true := by
    rw [Common.via_map, via_via, via_empty, fixed_map, map_is_true]
  unfold advCpa Kem.cpa Common.Kem.cca cpaSide Env.Pr Env.closed
  simp only [Env.law_fixed]
  refine congrArg₂ (· - ·) (congrArg ENNReal.toReal ?_) (congrArg ENNReal.toReal ?_) <;> exact (PMF.bind_apply ..).trans (congrArg (avg _) (funext fun s => (PMF.bind_apply ..).trans (congrArg (avg _)
    (funext fun v => (PMF.bind_apply ..).trans (congrArg (avg _) (funext fun u => e _ _))))))
theorem side_eq (hj : j ∉ G.C) (A : Adversary G) : cpaSide j real A =
    (aparted (capsAt j fun e => G.κ.enc e <$> own (.coins j) >>= keyed real) fun _ => loadDealt).chance A := by
  rw [← ENNReal.toReal_ofReal (chance_nonneg (aparted _ _) A), faked_chance, cpaSide]
  refine congrArg ENNReal.toReal ?_
  have u (seeds : G.Party → Dig) (s) : update (eks seeds) j (G.κ.gen s).1 = eks (G := G) (update seeds j s) := by
    funext i; by_cases h : i = j
    · subst h; simp [eks]
    · simp [eks, update_of_ne h]
  have r : unif (G.Party → Dig) = (unif Dig).bind fun s => (unif (G.Party → Dig)).map (update · j s) := by
    convert redrawn_unif (U := fun _ : G.Party => Dig) j
  conv_rhs => rw [r, avg_bind]
  refine congrArg _ (funext fun s => ?_)
  simp only [toCpa_run, u, Hop.avg_map, comp_def, Common.avg_eq_mean]
  simp only [mean_comm (unif Key) (unif (G.Party → Dig))]
  rw [mean_map]
  refine congrArg _ (funext fun seeds => ?_)
  rw [lazy_plant apartLaw (.inr (.coins j)) _ _ rfl, bind_true]
  refine congrArg _ (funext fun v => ?_)
  rw [run_plant, (run_early j real hj A _ v).lazy_eq]
  rw [lazy_after_sample, bind_true]
  rw [← show eks (G := G) (update seeds j s) j = (G.κ.gen s).1 by simp only [eks, update_self], Common.avg_eq_mean]
/-- The honest parties below `n`. -/
def honestBelow (G : Setting) (n : ℕ) : Finset G.Party := {i | i ∉ G.C ∧ i.val < n}
theorem faked_side (hj : j ∉ G.C) (A : Adversary G) :
    (faked (honestBelow G (if real then j else j + 1))).chance A = cpaSide j real A := by
  rw [side_eq j real hj, faked]
  congr 2
  funext ek i
  by_cases h : i = j
  · subst h; cases real <;> simp [capsAt, honestBelow, hj, keyed, encapsulate]
  · have : i ∈ honestBelow G (if real then j else j + 1) ↔ i ∉ G.C ∧ i < j := by
      have := Fin.val_ne_of_ne h
      simp only [honestBelow, mem_filter, mem_univ, true_and, Fin.lt_def]
      refine and_congr_right fun _ => ?_
      cases real
      · rw [if_neg Bool.false_ne_true]; omega
      · rw [if_pos rfl]
    simp only [capsAt, if_neg h, this]
theorem fakes : Fakes := fun G A _ _ => by
  have main (n : ℕ) : (faked ∅).chance A = (faked (honestBelow G n)).chance A + ∑ j ∈ honestBelow G n, advCpa A j := by
    induction n with
    | zero => simp [honestBelow]
    | succ n ih =>
      by_cases h : ∃ j : G.Party, j.val = n ∧ j ∉ G.C
      · obtain ⟨j, rfl, hj⟩ := h
        have e : honestBelow G (j + 1) = insert j (honestBelow G j) := by
          ext i; simp only [honestBelow, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨a, b⟩; exact (Nat.lt_succ_iff_lt_or_eq.1 b).elim (fun c => .inr ⟨a, c⟩) .inl
          · rintro (a | ⟨a, b⟩)
            · exact ⟨Fin.ext a ▸ hj, by omega⟩
            · exact ⟨a, by omega⟩
        have a := faked_side j true hj A; have b := faked_side j false hj A
        simp only [if_true, Bool.false_eq_true, if_false] at a b
        rw [ih, a, b, e, sum_insert (by simp [honestBelow]), advCpa_eq]; ring
      · have e : honestBelow G (n + 1) = honestBelow G n := by
          ext i; simp only [honestBelow, mem_filter, mem_univ, true_and]
          exact and_congr_right fun a => ⟨fun b => lt_of_le_of_ne (by omega) fun c => h ⟨i, c, a⟩, fun b => by omega⟩
        rw [e, ih]
  have e : honestBelow G G.r.N = G.Cᶜ := by ext i; simp [honestBelow]
  exact (e ▸ main G.r.N).le
end AllLive.Proof
