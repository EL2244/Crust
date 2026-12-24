import Refine.MoulinMajorityFull.Proof.JoinPointsWireReply
open MoulinMajority
open Moulin.Proof.Box
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β γ : Type}

def oraPts (X : Tables) : Prog Ora Ora.Ans α → List Point
  | .ret _ => []
  | .draw p k => oraPts X (k p.support_nonempty.some)
  | .ask q k => .inl q :: oraPts X (k (X.ora q))

theorem oraPts_bind (X : Tables) (p : Prog Ora Ora.Ans α) (f : α → Prog Ora Ora.Ans β) :
    oraPts X (p >>= f) = oraPts X p ++ oraPts X (f (Tables.ev X.ora p)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask q k ih => show .inl q :: oraPts X (k (X.ora q) >>= f) = _; rw [ih]; rfl
theorem oraPts_map (X : Tables) (p : Prog Ora Ora.Ans α) (f : α → β) : oraPts X (f <$> p) = oraPts X p := by
  rw [map_eq_pure_bind, oraPts_bind]; exact List.append_nil _

theorem runCT_ora (X : Tables) (ch : Pick) {p : Prog Ora Ora.Ans α} (hp : NoDraw p) (f : Feed) :
    runCT ch (fun (q : Ora) (_ : Unit) (f : Feed) => ((X.ora q, (), f), [(.inl q : Point)])) p () f =
      ((Tables.ev X.ora p, (), f), oraPts X p) := by
  induction hp with
  | ret a => rfl
  | ask q k _ ih => show ((runCT ch _ (k (X.ora q)) () f).1, [.inl q] ++ (runCT ch _ (k (X.ora q)) () f).2) = _; rw [ih]; rfl

def lateHeadPts (X : Tables) (a : OnlineRun G) : PostCommit G γ → State G → List Point
  | .ask x k, s => let y := Tables.ev X.ora (s.serve a x); oraPts X (s.serve a x) ++ lateHeadPts X a (k y.1) y.2
  | _, _ => []

theorem settle_pts (X : Tables) (e : ℕ) (a : OnlineRun G) (F : PostCommit G (Option ReadyBatch)) (s : State G) (ha : s.runs[e]? = some a) :
    oraPts X (State.settle realHooks e F s) = lateHeadPts X a F s := by
  induction F generalizing s with
  | done b => rfl
  | fail => rfl
  | send m k _ => simp only [State.settle, ha, Option.elim]; rfl
  | ask x k ih =>
    simp only [State.settle, ha, Option.elim, lateHeadPts]
    rw [oraPts_bind]
    congr 1
    exact ih _ _ (by show (Tables.ev X.ora (s.serve a x)).2.runs[e]? = some a; rw [serve_runs]; exact ha)
def toQ : Prog Ora Ora.Ans α → Prog Query Query.Ans α
  | .ret a => .ret a
  | .draw p k => .draw p fun x => toQ (k x)
  | .ask z k => .ask (.ora z) fun y => toQ (k y)

theorem toQ_bind (p : Prog Ora Ora.Ans α) (f : α → Prog Ora Ora.Ans β) : toQ (p >>= f) = toQ p >>= fun a => toQ (f a) := by
  induction p with
  | ret a => rfl
  | draw q k ih => show Prog.draw q (fun x => toQ (k x >>= f)) = _; simp only [ih]; rfl
  | ask q k ih => show Prog.ask (.ora q) (fun y => toQ (k y >>= f)) = _; simp only [ih]; rfl
theorem toQ_pure (a : α) : toQ (pure a : Prog Ora Ora.Ans α) = pure a := rfl
theorem toQ_map (p : Prog Ora Ora.Ans α) (f : α → β) : toQ (f <$> p) = f <$> toQ p := by
  rw [map_eq_pure_bind, toQ_bind, map_eq_pure_bind]; rfl
theorem toQ_each (n : ℕ) (f : Fin n → Prog Ora Ora.Ans α) : toQ (each n f) = each n fun j => toQ (f j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, toQ_bind, ih, toQ_pure]

theorem pointsAsked_toQ (X : Tables) (p : Prog Ora Ora.Ans α) (l : Line) : pointsAsked X (toQ p) l = oraPts X p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask q k ih => show .inl q :: pointsAsked X (toQ (k (X.ora q))) l = _; rw [ih]; rfl
theorem exceptT_lift_each {ε : Type} (n : ℕ) (f : Fin n → Prog Query Query.Ans α) :
    (ExceptT.lift (each n f) : ExceptT ε (Prog Query Query.Ans) (Fin n → α)) = each n fun j => ExceptT.lift (f j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, ExceptT.lift_bind, ih, ExceptT.lift_pure]

theorem steer_toQ (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    pickOffset (M := Prg) r (fun y => query (.ora (.h y))) A mu wt = ExceptT.lift (toQ (pickOffset r MoulinMajority.hash A mu wt)) := by
  simp only [pickOffset, toQ_bind, toQ_map, toQ_each, toQ_pure, ExceptT.lift_bind, ExceptT.lift_pure, exceptT_lift_each]
  rfl
theorem pointsAsked_map' (X : Tables) (p : Prog Query Query.Ans α) (f : α → β) (l : Line) :
    pointsAsked X (f <$> p) l = pointsAsked X p l := by
  rw [map_eq_pure_bind, pointsAsked_bind]
  rcases exec X p l with ⟨_ | _, l'⟩ <;> exact List.append_nil _

theorem serve_picks_pts (X : Tables) (d : Duty G) (keep : OutputShares) (r : Row) (A : Mat) (mu : Bytes)
    (wt : ℕ → Option Digits) (H : Here G) (l : Line) (s : State G) (a : OnlineRun G) :
    pointsAsked X (Run.prog (serve d keep (.offsets r A mu wt)) H) l = oraPts X (s.serve a (.offsets r A mu wt)) := by
  simp only [serve, State.serve]
  rw [run_lift, ExceptT.run_map, pointsAsked_map', oraPts_map]
  have e : (each 32 fun τ => (wt τ).elim (pure none) (pickOffset (M := Prg) r (fun y => query (.ora (.h y))) A mu) : Prg _) =
      ExceptT.lift (toQ (each 32 fun τ => (wt τ).elim (pure none) (pickOffset r MoulinMajority.hash A mu))) := by
    rw [toQ_each, exceptT_lift_each]
    congr 1
    funext τ
    cases wt τ with
    | none => rfl
    | some w => simp only [Option.elim, steer_toQ]
  rw [ExceptT.run_map, e, ExceptT.run_lift, pointsAsked_map', pointsAsked_map', pointsAsked_toQ]
section LateStep
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem late_step_pts (l : Link G) (r : Broadcast G) (p : Private G) (e : ℕ) (he : l.runBelow = .inr e) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (a : OnlineRun G) (ha : b.1.2.runs[e]? = some a)
    (F : PostCommit G (Option ReadyBatch)) (hF : a.heard r p = some (.inr F)) :
    ptsW k X ch (MoulinMajority.down (.step l r p)) w b f =
      lateHeadPts X { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } F
        { b.1.2 with runs := b.1.2.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } := by
  rw [ptsW_down]
  show (runCT ch (vaultAnsT k X ch) (Vault.answer false (.step l r p)) b f).2 = _
  rw [vault_step_eq, he]
  show (coreAtT X ch (.next e r p) b.1 f).2 ++ [] = _
  rw [List.append_nil]
  obtain ⟨⟨w0, s0⟩, rest⟩ := b
  simp only at ha ⊢
  have hx : (StepCall.next e r p : StepCall G).answer (w0, s0) = (fun r => (r.1, w0, r.2)) <$>
      State.settle realHooks e F { s0 with runs := s0.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } := by
    simp only [StepCall.answer, ha, hF]
    rfl
  have hnd : NoDraw ((StepCall.next e r p : StepCall G).answer (w0, s0)) := by
    rw [hx]; exact (settle_noDraw e F _).map _
  have hlt : e < s0.runs.length := by
    rcases (List.getElem?_eq_some_iff.1 ha) with ⟨h, -⟩; exact h
  unfold coreAtT
  dsimp only
  rw [runCT_ora X ch hnd, hx, oraPts_map, settle_pts X e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } F _ (by simp [hlt])]
end LateStep
end Refine.MoulinMajorityFull
