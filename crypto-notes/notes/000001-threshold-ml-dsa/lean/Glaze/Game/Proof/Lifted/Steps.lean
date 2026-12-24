import Glaze.Game.Statement.Lifted
import Glaze.Game.Proof.Untested.Pool
import Glaze.Game.Proof.Untested.Copies
import Glaze.Game.Proof.Honest.WholeOracles
/-! # The controls over the argument: the steps of the honest member and the moves of the network -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Lift
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (κ : Duties) (P : Probe Γ) (G : Table₄ Γ)

/-- A pool of one block. -/
abbrev job (id : B32) : Job Γ := ⟨P.S, id, 1, P.M⟩
/-- The rules of the steps over the check. -/
abbrev kept : Duties := { κ with proofs := True }
/-- The state of the honest member, and the coins. -/
abbrev Site₃ (Γ : Setting) := (State₂ Γ × Kept) × Ideal Γ
/-- The moves of the network, with no log and no caps. -/
def solo₃ : (x : Move (κ.scheme₃ Γ)) → Site₃ Γ → PMF (x.Reply × Site₃ Γ)
  | .oracle y, w => .pure (G y, w)
  | .step i run x, w => (lawWith (desk₃ G (· ∈ P.C) i) ((κ.scheme₃ Γ).step i run x () w.1) w.2).map fun r => (some r.1.1, r.1.2, r.2)
  | .corrupt _, w => .pure (none, w)
  | .ideal c x, w => (ideal₂ (· ∈ P.C) c x.1 w.2).map fun r => (some r.1, w.1, r.2)
/-- The answers to the calls of a step over the board. -/
def host (os : Openings Γ) (i : Party Γ.ρ) : Low Γ (Own × Ideal Γ) := under (desk₃ G (· ∈ P.C) i) (κ.argue i os)
instance (os i) : Tabled G.two (host κ P G os i) := ⟨fun y z => Tabled.hash (L := low₃ G (· ∈ P.C) os i) y z⟩
abbrev run₃ (m : Probe.Net₃ κ Γ α) (w : Site₃ Γ) : PMF (Option α × Site₃ Γ) := lawWith (solo₃ κ P G) m.run w
variable {κ P G}
theorem operate_kept (k i) : (kept κ).operate (Γ := Γ) k i = operate k i := by
  funext x s; cases x <;> first | rfl | exact if_pos trivial
theorem run_seq₃ (m : Probe.Net₃ κ Γ α) (f : α → Probe.Net₃ κ Γ β) (w : Site₃ Γ) :
    run₃ κ P G (m >>= f) w = (run₃ κ P G m w).bind fun r => r.1.elim (.pure (none, r.2)) fun a => run₃ κ P G (f a) r.2 := by
  rw [run₃, run_bind, lawWith_seq]
  exact congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> rfl)
theorem run_move₃ (x : Move (κ.scheme₃ Γ)) (read : x.Reply → Option α) (w : Site₃ Γ) :
    run₃ κ P G (Probe.move₃ x read) w = (solo₃ κ P G x w).map fun r => (read r.1, r.2) := by
  change lawWith _ (read <$> call x) w = _
  rw [lawWith_map, lawWith_call]
theorem run_oracle₃ (y) (w : Site₃ Γ) : run₃ κ P G (Probe.move₃ (κ := κ) (Γ := Γ) (.oracle y) some) w = .pure (some (G y), w) := by
  rw [run_move₃, solo₃, PMF.pure_map]
theorem run_pool (z : Ora₂ Γ) (w : Site₃ Γ) : run₃ κ P G (Probe.ofPool κ z) w = .pure (some (G.two.G z), w) := run_oracle₃ ..
theorem run_session (z : Ora Γ) (w : Site₃ Γ) : run₃ κ P G (Probe.ofSession κ z) w = .pure (some (G.two.low.G z), w) := run_oracle₃ ..
theorem run_proof (p : Code₃ Γ α) (w : Site₃ Γ) : run₃ κ P G (Probe.ofProof κ p) w = (fixed G.three p).map fun a => (some a, w) := by
  change lawWith _ (some <$> _) w = _
  rw [lawWith_map]
  induction p with
  | ret a => exact (PMF.pure_map ..).trans (PMF.pure_map (fun a => (some a, w)) a).symm
  | draw l k ih => exact (PMF.map_bind ..).trans ((congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm)
  | ask x k ih => exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (ih _)
theorem run_det₃ {m : Probe.Net₃ κ Γ α} {f : α → Probe.Net₃ κ Γ β} {w w' a} (e : run₃ κ P G m w = .pure (some a, w')) :
    run₃ κ P G (m >>= f) w = run₃ κ P G (f a) w' := by rw [run_seq₃, e, PMF.pure_bind]; rfl
/-- A step of the honest member. -/
theorem run_step₃ (x : In₂ Γ) (full : ∀ id S, x ≠ .pool1 id S 0) (read : Said₂ Γ → Option α) (os) (w : Site₃ Γ) :
    run₃ κ P G (P.step₃ x read os) w = (Run.move (host κ P G os) κ.step₂ (.inr x) P.i w.1.1 ((w.1.2, none), w.2)).map
      fun r => (read r.1.1, (r.1.2, r.2.1.1), r.2.2) := by
  have : ¬ Empty₃ (Γ := Γ) (.inr (x, os)) := by
    cases x with
    | pool1 id S B => cases B; exacts [(full _ _ rfl).elim, Bool.false_ne_true]
    | _ => exact Bool.false_ne_true
  rw [Probe.step₃, run_move₃, solo₃]
  dsimp only
  rw [if_neg this, lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem inner_eq (i run sent) (x : Command (types Γ) ⊕ In Γ) (h : ∀ id b k o, x ≠ .inr (.prove id b k o)) (h' : ∀ id b k o, x ≠ .inr (.reveal id b k o)) (s) :
    κ.inner i run sent x s = inner i run sent x s := by
  simp only [Duties.inner, inner, operate_kept]
  rcases x with _ | x; · rfl
  cases x <;> first | rfl | exact (h _ _ _ _ rfl).elim | exact (h' _ _ _ _ rfl).elim
/-- Outside Reveal and Prove the steps are those of the scheme. -/
theorem move_eq {Z : Type} (L : Party Γ.ρ → Low Γ Z) (x : In₂ Γ) (h : ∀ id b k o, x ≠ .prove id b k o) (h' : ∀ id b k o, x ≠ .reveal id b k o) (i s z) :
    Run.move L κ.step₂ (.inr x) i s z = Run.move L step₂ (.inr x) i s z := by
  refine congrArg (lawWith (L i) · z) ?_
  cases x <;> first | exact (h _ _ _ _ rfl).elim | exact (h' _ _ _ _ rfl).elim | skip
  all_goals simp only [Duties.step₂, step₂, outer, via_map, via_call, via_bind, via_via]
  case pool7 => exact congrArg (bind _) (funext fun a => by rw [inner_eq] <;> nofun)
  all_goals rw [inner_eq] <;> nofun
theorem move_kstep {Z : Type} {L : Party Γ.ρ → Low Γ Z} {x x' i s z sent} {F : Said Γ → Said₂ Γ}
    (e : κ.step₂ i 0 (.inr x) s = (fun r => (F r.1, r.2)) <$> κ.inner i 0 sent (.inr x') s) : Run.move L κ.step₂ (.inr x) i s z =
    (kstep (kept κ) (mid (L i) i s.1.2.2.pair sent) i x' s.1 (s.2, z)).map fun r => ((F r.1, r.2.1, r.2.2.1), r.2.2.2) := by
  rw [Run.move, e, lawWith_map, Duties.inner, lawWith_map, lawWith_serve', kstep, ← under_trust]
  simp only [lawWith_map, lawWith_serve', PMF.map_comp]
  rfl
/-- A step of a block, as a step over the check. -/
theorem run_block {x x' sent} {F : Said Γ → Said₂ Γ} {w : Site₃ Γ} (full : ∀ id S, x ≠ .pool1 id S 0) (read : Said₂ Γ → Option α) (os)
    (e : κ.step₂ P.i 0 (.inr x) w.1.1 = (fun r => (F r.1, r.2)) <$> κ.inner P.i 0 sent (.inr x') w.1.1) : run₃ κ P G (P.step₃ x read os) w =
    (kstep (kept κ) (mid (host κ P G os P.i) P.i w.1.1.1.2.2.pair sent) P.i x' w.1.1.1 (w.1.1.2, (w.1.2, none), w.2)).map
      fun r => (read (F r.1), ((r.2.1, r.2.2.1), r.2.2.2.1.1), r.2.2.2.2) := by
  rw [run_step₃ x full, move_kstep e, PMF.map_comp]; rfl
theorem allKept₃ : AllKept₃ := fun Γ => by
  have e : (Duties.scheme₃ ⟨True, True, True⟩ Γ).step = (scheme₃ Γ).step := by
    have a : Duties.argue (Γ := Γ) ⟨True, True, True⟩ = argue := by
      funext i os y s; rcases y with _ | y; · rfl
      cases y <;> first | rfl | exact if_pos trivial
    have b : Duties.step₂ (Γ := Γ) ⟨True, True, True⟩ = step₂ := by
      funext i run x s
      simp only [Duties.step₂, step₂, Duties.inner, inner, Copies.control_eq, Copies.operate_eq]
      exact congrArg (Prog.via · _) (funext fun | .inl _ => rfl | .inr _ => rfl)
    simp only [a, b]
  let model (st) (Qa Qs Qr) : Model { scheme₃ Γ with step := st } := { Model.static fun c => c.T - 1 with
    allows w := (model₃ Γ Qa Qs Qr).allows ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩ }
  have own : model (scheme₃ Γ).step = model₃ Γ := by
    funext Qa Qs Qr
    refine congrArg (fun a => ({ Model.static fun c => c.T - 1 with allows := a } : Model (scheme₃ Γ))) (funext fun w => ?_)
    exact congrArg (fun l => (model₃ Γ Qa Qs Qr).allows ⟨w.pub, l⟩) ((List.map_congr_left fun a _ => by cases a <;> rfl).trans (List.map_id _))
  have all (st) (e : st = (scheme₃ Γ).step) : ({ scheme₃ Γ with step := st } : Scheme ..) = scheme₃ Γ ∧
      (∀ Qa Qs Qr, HEq (model st Qa Qs Qr) (model₃ Γ Qa Qs Qr)) ∧
      HEq (fun C (n : Numbers) Qr A => (model st n.Qa n.Qs Qr).adv (world₃ Γ).env C ((model st n.Qa n.Qs Qr).unapproved 0) A) (advantage₃ (Γ := Γ)) ∧
      HEq (fun (n : Numbers) (A : Adversary { scheme₃ Γ with step := st } (Forgery (types Γ))) =>
        ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM) (Counted₃ (Γ := Γ)) := by
    subst e
    rw [own]
    exact ⟨rfl, fun _ _ _ => .rfl, .rfl, .rfl⟩
  have same : Duties.model₃ ⟨True, True, True⟩ Γ = model (Duties.scheme₃ ⟨True, True, True⟩ Γ).step := by
    funext Qa Qs Qr
    refine congrArg (fun a => ({ Model.static fun c => c.T - 1 with allows := a } : Model (Duties.scheme₃ ⟨True, True, True⟩ Γ))) (funext fun w => ?_)
    exact congrArg (fun l => (model₃ Γ Qa Qs Qr).allows ⟨w.pub, l⟩) (List.map_congr_left fun a _ => by cases a <;> rfl)
  unfold Duties.advantage₃
  dsimp only
  rw [same]
  exact all _ e

end Glaze.Game.Untested.Proof.Lift
