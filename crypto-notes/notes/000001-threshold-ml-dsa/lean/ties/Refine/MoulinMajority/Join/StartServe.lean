import Refine.MoulinMajority.Join.Base
import Shared.Games.Base.Mean
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {α β : Type}

def onOra (p : Box.X α) : Prg α := ExceptT.lift (p.via fun z => call (Query.ora z))

theorem onOra_pure (a : α) : onOra (pure a : Box.X α) = pure a := by
  simp [onOra, ExceptT.lift_pure]
theorem onOra_bind (p : Box.X α) (f : α → Box.X β) : onOra (p >>= f) = onOra p >>= fun a => onOra (f a) := by
  simp [onOra, ExceptT.lift_bind]
theorem onOra_map (p : Box.X α) (f : α → β) : onOra (f <$> p) = f <$> onOra p := by
  rw [map_eq_pure_bind, onOra_bind, map_eq_pure_bind]; simp only [onOra_pure]
theorem onOra_call (z : Ora) : onOra (call z : Box.X z.Ans) = query (.ora z) := rfl
theorem onOra_each (n : ℕ) (f : Fin n → Box.X α) : onOra (each n f) = each n fun i => onOra (f i) := by
  induction n with
  | zero => exact onOra_pure _
  | succ n ih => simp only [each, onOra_bind, onOra_pure, ih]

theorem exec_onOra (X : Tables) (p : Box.X α) (l : Line) :
    exec X (onOra p).run l = (.ok (.ok (Tables.valueOf X.ora p)), l) := by
  show exec X (Except.ok <$> p.via fun z => call (Query.ora z)) l = _
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact ih _

theorem digest_onOra (k : PK) (m : Bytes) :
    digest (fun y => query (.ora (.h y))) k m = onOra (digest MoulinMajority.hash k m) := by
  simp only [digest, onOra_bind, onOra_pure, MoulinMajority.hash]; rfl

theorem steer_onOra (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    pickOffset r (fun y => query (.ora (.h y))) A mu wt = onOra (pickOffset r MoulinMajority.hash A mu wt) := by
  simp only [pickOffset, onOra_bind, onOra_pure, onOra_each, onOra_map, MoulinMajority.hash]; rfl

theorem ev_map (ans : (z : Ora) → z.Ans) (f : α → β) (p : Box.X α) :
    Tables.valueOf ans (f <$> p) = f (Tables.valueOf ans p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact ih _

theorem exec_lift_onOra (X : Tables) (p : Box.X α) (H : Here G) (l : Line) :
    exec X ((lift (onOra p) : Run G α).run H).run l = (.ok (.ok (Tables.valueOf X.ora p, H)), l) := by
  have : ((lift (onOra p) : Run G α).run H) = onOra ((·, H) <$> p) := by
    simp only [lift, StateT.run_lift, onOra_map]; rfl
  rw [this, exec_onOra, ev_map]

theorem serve_exec (X : Tables) (d : Duty G) (keep : OutputShares) (s : State G) (a : OnlineRun G) (x : Ask)
    (hx : ∀ key sh, x ≠ .store key sh) (H : Here G) (l : Line) :
    exec X ((serve keep x).run H).run l = (.ok (.ok ((Tables.valueOf X.ora (s.serve a x)).1, H)), l) := by
  cases x with
  | matrix rho =>
    have e : (serve keep (.matrix rho) : Run G _) = lift (onOra (call (Ora.a rho))) := rfl
    rw [e, exec_lift_onOra]; simp only [State.serve, ev_map]
  | weights sid ω =>
    have e : (serve keep (.weights sid ω) : Run G _) = lift (onOra (call (Ora.tie sid ω))) := rfl
    rw [e, exec_lift_onOra]; simp only [State.serve, ev_map]
  | spend key A m =>
    have e : (serve keep (.spend key A m) : Run G _) = lift (onOra (digest MoulinMajority.hash (key.pk A) m)) := by
      simp only [serve, digest_onOra]
    rw [e, exec_lift_onOra]; simp only [State.serve, ev_map]
  | offsets r A mu wt =>
    have e : (serve keep (.offsets r A mu wt) : Run G _) = lift (onOra ((fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
        each 32 fun τ => (wt τ).elim (pure none) (pickOffset r MoulinMajority.hash A mu))) := by
      simp only [serve, onOra_map, onOra_each]
      congr; funext τ; cases wt τ <;> simp [Option.elim, onOra_pure, steer_onOra]
    rw [e, exec_lift_onOra]; simp only [State.serve, ev_map]
  | store key sh => exact absurd rfl (hx key sh)
  | report key => rfl
end Refine.Moulin
