import Graupel.Keygen.Quantum.Committees.Main
/-! # An adversary against one system, as one against two -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Committees.Witness
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire _root_.Quantum

section
variable {α : Type} {S S' : System α}
attribute [local irreducible] Strings.draw in
/-- A win of either reduction is a win in both systems side by side. -/
theorem sides_le (A : (S.both S').Adversary) :
    S.chance ((S.left S').run A) ≤ (S.both S').chance A ∧ S'.chance ((S.right S').run A) ≤ (S.both S').chance A := by
  let P := (S.both S').run A >>= fun r => System.inLeft S S' (S.last r.1 r.2.1) >>= fun p => System.inRight S S' (S'.last r.1 r.2.2) >>= fun p' => pure (p, p')
  have e : (S.both S').chance A = (Env.random (laws Links.Public.dist (S.both S').ν)).Pr ((fun t => t.1 ∨ t.2) <$> P) := by
    rw [System.chance, System.code_run]; simp only [P, _root_.map_bind, map_pure]
  have l : S.chance ((S.left S').run A) = (Env.random (laws Links.Public.dist (S.both S').ν)).Pr (Prod.fst <$> P) := by
    rw [System.chance_left]; simp only [P, _root_.map_bind, map_pure]
    exact (pr_lazy (lazy_right _ fun _ => lazy_after _ _)).symm
  have r : S'.chance ((S.right S').run A) = (Env.random (laws Links.Public.dist (S.both S').ν)).Pr (Prod.snd <$> P) := by
    rw [System.chance_right]; simp only [P, _root_.map_bind, map_pure]
    exact (pr_lazy (lazy_right _ fun _ T => (lazy_before _ _ T))).symm
  rw [e, l, r]
  exact ⟨Env.pr_mono_map _ P fun _ _ => .inl, Env.pr_mono_map _ P fun _ _ => .inr⟩
theorem chance_same {A A' : S.Adversary} (e : ∀ x, Same (A x) (A' x)) : S.chance A = S.chance A' := by
  rw [System.chance, System.chance, ← run_layerOf, ← run_layerOf]
  exact Prog.Same.pr (same_run (layerOf S.code) e ()) _
/-- An adversary against one system, as one against both. -/
def toLeft (B : S.Adversary) : (S.both S').Adversary := fun x => (B x).via fun
  | .inl z => .ask (.inl z) .ret | .inr y => .ask (.inr (.inl y)) .ret
def toRight (B : S'.Adversary) : (S.both S').Adversary := fun x => (B x).via fun
  | .inl z => .ask (.inl z) .ret | .inr y => .ask (.inr (.inr y)) .ret
theorem left_toLeft (B : S.Adversary) (x) : Same ((S.left S').run (toLeft B) x) (B x) := by
  have e (s : S'.S) : (toLeft (S' := S') B x).serve (S.left S').host (x, s) = (·, x, s) <$> up (B x) := by
    refine (serve_via _ _ (B x) _).trans (.trans ?_ (serve_still _ (B x) _))
    exact congrArg ((B x).serve · _) (funext₂ fun y u => by cases y <;> rfl)
  have f : (S.left S').run (toLeft B) x = sample (S'.init x) >>= fun _ => B x := by
    refine .trans ?_ (aside_up S'.ν _)
    refine congrArg (aside _) (congrArg (Prog.draw _) (funext fun s => ?_))
    show ((toLeft (S' := S') B x).serve (S.left S').host (x, s) >>= fun r => pure r.1) = _
    exact (congrArg (· >>= _) (e s)).trans ((bind_map_left ..).trans (bind_pure _))
  rw [f]; exact Prog.Same.sample_const _ _
theorem right_toRight (B : S'.Adversary) (x) : Same ((S.right S').run (toRight B) x) (B x) := by
  have e (s : S.S) : (toRight (S := S) B x).serve (S.right S').host (x, s) = (·, x, s) <$> up (B x) := by
    refine (serve_via _ _ (B x) _).trans (.trans ?_ (serve_still _ (B x) _))
    exact congrArg ((B x).serve · _) (funext₂ fun y u => by cases y <;> rfl)
  have f : (S.right S').run (toRight B) x = sample (S.init x) >>= fun _ => B x := by
    refine .trans ?_ (aside_up S.ν _)
    refine congrArg (aside _) (congrArg (Prog.draw _) (funext fun s => ?_))
    show ((toRight (S := S) B x).serve (S.right S').host (x, s) >>= fun r => pure r.1) = _
    exact (congrArg (· >>= _) (e s)).trans ((bind_map_left ..).trans (bind_pure _))
  rw [f]; exact Prog.Same.sample_const _ _
theorem le_left (B : S.Adversary) : S.chance B ≤ (S.both S').chance (toLeft B) := (chance_same (left_toLeft B)).symm.trans_le (sides_le _).1
theorem le_right (B : S'.Adversary) : S'.chance B ≤ (S.both S').chance (toRight B) := (chance_same (right_toRight B)).symm.trans_le (sides_le _).2
/-- The adversary first plays B' in the second system, and then B in the first. -/
def inTurn (B : S.Adversary) (B' : S'.Adversary) : (S.both S').Adversary := fun x => toRight B' x >>= fun _ => toLeft B x
theorem serve_left (B : S.Adversary) (x s t) : (toLeft (S' := S') B x).serve ((S.both S').host x) (s, t) =
    (fun r => (r.1, r.2, t)) <$> (B x).serve (fun y s => System.inLeft S S' (S.host x y s)) s := by
  refine (serve_via _ _ (B x) _).trans (serve_abs (·, t) ?_ (B x) s).symm
  rintro (z | y) s
  exacts [rfl, (bind_ret _).symm]
theorem serve_right (B : S'.Adversary) (x s t) : (toRight (S := S) B x).serve ((S.both S').host x) (s, t) =
    (fun r => (r.1, s, r.2)) <$> (B x).serve (fun y t => System.inRight S S' (S'.host x y t)) t := by
  refine (serve_via _ _ (B x) _).trans (serve_abs (s, ·) ?_ (B x) t).symm
  rintro (z | y) s
  exacts [rfl, (bind_ret _).symm]
attribute [local irreducible] Strings.draw in
theorem le_inTurn (B : S.Adversary) (B' : S'.Adversary) : S.chance B ≤ (S.both S').chance (inTurn B B') := by
  refine le_trans (le_of_eq ?_) (sides_le _).1
  rw [← chance_same (left_toLeft (S' := S') B), System.chance_left, System.chance_left]
  simp only [System.run, LawfulMonad.bind_assoc]
  refine pr_lazy (lazy_right _ fun x => lazy_right _ fun ⟨s, t⟩ T => ?_)
  rw [inTurn, serve_seq, serve_right, serve_left]
  simp only [bind_map_left, LawfulMonad.bind_assoc]
  refine (lazy_before ((B' x).serve (fun y t => System.inRight S S' (S'.host x y t)) t) _ T).symm.trans (congrArg (lazy _ · T) (bind_congr fun r => ?_))
  exact (bind_pure _).trans ((congrArg (· >>= fun u : α × S.S × S'.S => System.inLeft S S' (S.last u.1 u.2.1)) (serve_left B x s r.2)).trans (bind_map_left ..)).symm
end
/-- An adversary of Claim, as one against the system. -/
def unseat (c : Committee) (B : letI := c.add; Game.Adversary c.J c.loads c.F c.Q c.κ c.σ) : (system c).Adversary := fun x =>
  (B ((), x.at _)).via fun y => .ask (.inr y) .ret
attribute [local irreducible] each matrix in
theorem chance_unseat (c : Committee) (l : c.N ≤ 128) (B : letI := c.add; Game.Adversary c.J c.loads c.F c.Q c.κ c.σ) : letI := c.add
    (system c).chance (unseat c B) = Game.forgery c.L c.n c.party c.G c.Φ B := by
  let _ := c.add; let _ := c.fin; let _ := c.ne
  rw [chance_system l]
  obtain ⟨⟨e, -⟩, -⟩ := Quantum.Main.played _ _ _ _ c.J c.loads _ c.F c.Q c.L c.n _ c.κ c.σ c.party c.G c.Φ
  have same (y) : Same (seat c (unseat c B) y) (B y) := by
    rw [seat]
    erw [seated_apply _ y.2]
    refine Prog.Same.trans (Prog.Same.right _ fun m => Prog.Same.of_eq (p' := B y) ?_) (Prog.Same.sample_const _ _)
    rw [unseat, filled_at l, via_via]
    exact via_self _
  have u (A) : Game.forgery c.L c.n c.party c.G c.Φ A = (Env.random (Game.Oracles.law c.J)).Pr ((Solvers.game c.loads c.F c.Q c.L c.n c.party c.G c.Φ).run A ()) := by
    rw [e]; rfl
  rw [u, u]
  exact Prog.Same.pr (same_run _ same ()) _
end Graupel.Keygen.Quantum.Committees.Witness
