import LargeTables.Proof.Join.Blank.Forms
import LargeTables.Proof.Join.Blank.Pass.Frame
import LargeTables.Proof.Join.Runs.Natural

/-! # Turns that leave all outputs in place -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over

section
variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {s : Pair} {μ b : Sums} {u v u' v' : F.Home × F.setting.Func}
theorem Alike.still (a : Alike C' s μ b u v) (homes : Homes u'.1 v'.1) (funcs : Funcs C' u'.2 v'.2) (m : u'.2.made = u.2.made) (m' : v'.2.made = v.2.made)
    (old : ∀ o g, Passed u'.2 o g → Passed u.2 o g)
    (masks : ∀ rid B B' x j y y', u'.2.records rid = some B → v'.2.records rid = some B' → B.x = .inl (.first, x) → B.priv j = some y → B'.priv j = some y' →
      Masked C' s j μ b y y') : Alike C' s μ b u' v' := by
  have e (g j) : u'.2.outs j g = u.2.outs j g := by simp only [Func.outs, m]
  have e' (g j) : v'.2.outs j g = v.2.outs j g := by simp only [Func.outs, m']
  refine ⟨homes, funcs, masks, fun g h => ⟨(a.firsts g (old _ _ h)).1.same (e g) (e' g), (a.firsts g (old _ _ h)).2.same (e g) (e' g)⟩,
    fun g o g₂ h => (a.seconds g o g₂ (old _ _ h)).same (e g) (e' g) (e g₂) (e' g₂), fun o g n h hn => ?_⟩
  rw [namedFor_same (e g), namedFor_same (e' g)]; exact a.items o g n (old _ _ h) hn
/-- Records and outputs stay. -/
theorem Alike.kept (a : Alike C' s μ b u v) (homes : Homes u'.1 v'.1) (funcs : Funcs C' u'.2 v'.2) (m : u'.2.made = u.2.made) (m' : v'.2.made = v.2.made)
    (r : u'.2.records = u.2.records) (r' : v'.2.records = v.2.records) : Alike C' s μ b u' v' :=
  a.still homes funcs m m' (fun o g h => by simpa only [Passed, r] using h) (by rw [r, r']; exact a.masks)
theorem Alike.home (a : Alike C' s μ b u v) {h h' : F.Home} (homes : Homes h h') : Alike C' s μ b (h, u.2) (h', v.2) := a.kept homes a.funcs rfl rfl rfl rfl
/-- Stored wires agree on C'. -/
def Stores (C' : Finset p.Party) (t t' : F.setting.Store) : Prop :=
  ∀ ρ l, (t ρ l).map (fun y j => if j ∈ C' then y j else 0) = (t' ρ l).map fun y j => if j ∈ C' then y j else 0
theorem Stores.put {t t' : F.setting.Store} (h : Stores C' t t') (hc : #C' = p.f) (e : Entry) (m m' : F.σ → F.short.P) (y) :
    Stores C' (t.put .short e (F.short.fill univ C' m y)) (t'.put .short e (F.short.fill univ C' m' y)) := by
  have fit (m) : (F.setting.kind .short).Fits univ (F.setting.f + #(F.setting.storedAt .short e) - 1) (F.short.fill univ C' m y) := by
    obtain ⟨_, -, H⟩ := Ring.has_fill (k := F.short.toRing) univ C' m y univ
    rw [hc] at H; exact H.fits
  have n : t .short e = none ↔ t' .short e = none := by
    have := h .short e; cases h₁ : t .short e <;> cases h₂ : t' .short e <;> simp_all
  unfold Store.put
  by_cases z : t .short e = none
  · rw [if_pos ⟨z, fit m⟩, if_pos ⟨n.1 z, fit m'⟩]
    intro ρ l
    by_cases hρ : ρ = .short
    · subst hρ
      by_cases hl : l = e
      · subst hl
        simp only [update_self, Option.map_some, Option.some.injEq]
        funext j; split_ifs with hj
        · rw [Ring.fill_mem _ _ _ hj, Ring.fill_mem _ _ _ hj]
        · rfl
      · rw [update_self, update_self]; simp only [update_apply, if_neg hl]; exact h _ l
    · simpa only [update_of_ne hρ] using h ρ l
  · rw [if_neg fun a => z a.1, if_neg fun a => z (n.2 a.1)]; exact h
theorem Stores.foldl (hc : #C' = p.f) (m m' : Entry → F.σ → F.short.P) (y : Entry → p.Party → F.short.P) : ∀ (l : List Entry) {t t' : F.setting.Store}, Stores C' t t' →
    Stores C' (l.foldl (fun t e => t.put .short e (F.short.fill univ C' (m e) (y e))) t) (l.foldl (fun t e => t.put .short e (F.short.fill univ C' (m' e) (y e))) t')
  | [], _, _, h => h
  | e :: l, _, _, h => Stores.foldl hc m m' y l (h.put hc e _ _ _)
end

theorem lawWith_still {Q σ α : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) (s : σ) :
    lawWith (fun x s => PMF.pure (g x, s)) p s = (fixed g p).map (·, s) := by
  induction p with
  | ret a => simp only [lawWith, fixed, PMF.pure_map]
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, fixed, PMF.pure_bind, ih]

namespace Case
variable (c : Case) (M : Mode c.F)
/-- A move of the desk of the copy. -/
def moved (x : Wire.Move c.F.rings) (W : Wire.Desk c.F.rings) : PMF (x.Reply × Wire.Desk c.F.rings) :=
  fixed (fun | .inl z => c.g (.inl (.inl (.inl (.inr z)))) | .inr z => c.g (.inr z)) (W.move c.C c.N Wire.hashed (fun _ => pure 0) x)
theorem host_move (x : Wire.Move c.F.rings) (W : Wire.Desk c.F.rings) (f) :
    lawWith (c.host M) (W.move c.C c.N hashed (fun _ => pure 0) x) f = (c.moved x W).map (·, f) := by
  have a : W.move c.C c.N (hashed (Q := c.F.setting.Both) (A := Both.Ans _)) (fun _ => pure 0) x = (W.move c.C c.N Wire.hashed (fun _ => pure 0) x).via
      (fun | .inl z => hashed z | .inr z => Wire.look z) := by
    rw [Wire.via_move]
    · congr 1
    · intro z; rfl
  rw [a, lawWith_via, moved, ← lawWith_still]
  congr 1; funext z t; rcases z with z | z <;> exact lawWith_call ..
theorem play_move {x : Wire.Move c.F.rings} (hx : ∀ κ l i, x ≠ .late (.plus κ l i)) (s : c.St) :
    c.play M (.move x) s = (c.moved x s.1.desk).map fun r => (r.1, { s.1 with desk := r.2 }, s.2) := by
  have : Frame.turn c.C c.C' c.N c.F.runPorts M.dealt M.matrix M.own (M.last s) (fun _ => pure 0) (.move x) s.1 =
      (fun r => (r.1, { s.1 with desk := r.2 })) <$> s.1.desk.move c.C c.N hashed (fun _ => pure 0) x := by
    rcases x with _ | _ | _ | _ | x
    iterate 4 rfl
    cases x <;> first | rfl | exact (hx _ _ _ rfl).elim
  rw [play_eq, this, map_eq_pure_bind, lawWith_seq, host_move]; simp [PMF.map_bind, PMF.bind_map, PMF.map, lawWith_pure, comp_def]
/-- The state after the points of a dealt key are given. -/
def dealtAt (key : KeyOnly.Key) (y : c.p.Party → Wire.KeyPoints c.F.rings) (ring : Entry → c.p.Party → c.F.short.P) (s : c.St) : c.St :=
  ({ s.1 with
    stage := fun _ => .stored none
    desk := { s.1.desk with mine := fun j => { s.1.desk.mine j with key := Wire.keyPoints c.C' key.2 y j } } },
    { s.2 with store := (univ : Finset Entry).toList.foldl (fun t e =>
      t.put .short e (c.F.short.fill univ c.C' (fun _ => (coefficient key.2 e : ℤ)) (ring e))) s.2.store })
theorem host_stores (y : Entry → c.p.Party → c.F.short.P) : ∀ (l : List Entry) (f : c.F.setting.Func),
    lawWith (c.host M) (l.forM fun e => port (c.F.runPorts.store e (y e))) f = .pure ((), { f with store := l.foldl (fun t e => t.put .short e (y e)) f.store })
  | [], _ => rfl
  | e :: l, f => by
    rw [List.forM, lawWith_seq]; simp only [runPorts]
    rw [host_port, copy_user, user, fixed_pure, PMF.pure_bind]; exact host_stores y l _
theorem play_share (y ring) (s : c.St) : c.play M (.share y ring) s = .pure ((), match M.dealt with
    | some key => if s.1.desk.book.key ≠ none ∧ ∀ j kid, s.1.stage j ≠ .stored kid then c.dealtAt key y ring s else s
    | none => s) := by
  rw [play_eq]; simp only [Frame.turn]
  cases M.dealt with
  | none => exact PMF.pure_map ..
  | some key =>
    simp only; split_ifs
    · rw [lawWith_seq, host_stores, PMF.pure_bind]; exact PMF.pure_map ..
    · exact PMF.pure_map ..
theorem copy_adv {z : c.F.setting.Adv} (hz : ∀ i n e a y, z ≠ .pass i n e a y) (f) : c.copy M (.inr z) f = fixed c.prime (adversary c.C c.C' z f) := by
  cases z <;> first | exact c.fixed_prime _ | exact (hz _ _ _ _ _ rfl).elim
end Case

end LargeTables.Run.Blank
