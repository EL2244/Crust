import Refine.MoulinHelped.Join.RulesEnds
import Refine.MoulinHelped.Join.SettleCore
import Refine.MoulinHelped.Join.StartServe
open Moulin.Proof.Box MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β γ : Type}

theorem next_onOra (X : Tables) (p : Box.X α) (l : Line) : next X (onOra p).run l = .done (.ok (Tables.valueOf X.ora p)) l := by
  show next X (Except.ok <$> p.via fun z => call (Query.ora z)) l = _
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact ih _

theorem ends_lift_onOra (X : Tables) (p : Box.X α) (H : Here G) (l : Line) :
    EndsR X (lift (onOra p) : Run G α) H l (.ok (Tables.valueOf X.ora p, H)) l := by
  have e : ((lift (onOra p) : Run G α).run H) = onOra ((·, H) <$> p) := by
    simp only [lift, StateT.run_lift, onOra_map]; rfl
  refine ⟨exec_lift_onOra X p H l, ?_⟩
  show next X ((lift (onOra p) : Run G α).run H).run l = _
  rw [e, next_onOra, ev_map]

theorem serve_ends (X : Tables) (keep : OutputShares) (s : State G) (a : OnlineRun G) (x : Ask)
    (hx : ∀ key sh, x ≠ .store key sh) (H : Here G) (l : Line) :
    EndsR X (serve keep x) H l (.ok ((Tables.valueOf X.ora (s.serve a x)).1, H)) l := by
  cases x with
  | matrix rho =>
    have e : (serve keep (.matrix rho) : Run G _) = lift (onOra (call (Ora.a rho))) := rfl
    rw [e]; convert ends_lift_onOra X _ H l using 3; simp only [State.serve, ev_map]
  | weights sid ω =>
    have e : (serve keep (.weights sid ω) : Run G _) = lift (onOra (call (Ora.tie sid ω))) := rfl
    rw [e]; convert ends_lift_onOra X _ H l using 3; simp only [State.serve, ev_map]
  | spend key A m =>
    have e : (serve keep (.spend key A m) : Run G _) = lift (onOra (digest MoulinHelped.hash (key.pk A) m)) := by
      simp only [serve, digest_onOra]
    rw [e]; convert ends_lift_onOra X _ H l using 3; simp only [State.serve, ev_map]
  | offsets r A mu wt =>
    have e : (serve keep (.offsets r A mu wt) : Run G _) = lift (onOra ((fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
        each 32 fun τ => (wt τ).elim (pure none) (pickOffset r MoulinHelped.hash A mu))) := by
      simp only [serve, onOra_map, onOra_each]
      congr; funext τ; cases wt τ <;> simp [Option.elim, onOra_pure, steer_onOra]
    rw [e]; convert ends_lift_onOra X _ H l using 3; simp only [State.serve, ev_map]
  | store key sh => exact absurd rfl (hx key sh)
  | report key => exact endsR_pure (X := X) () H l

variable (X : Tables) in
/-- The store of a session writes the share for the caller, and changes nothing else. -/
theorem serve_store_next (keep : OutputShares) (key : KeyInfo) (sh : OutputShares → MoulinMajority.Vals) (H : Here G) (l : Line) :
    next X (Run.prog (serve keep (.store key sh)) H) l = .done (.ok ((), H)) { l with stored := some ⟨H.l.digest, key.rho, key.t, sh keep,
      fun p => if h : ∃ j ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point j = p then H.keys h.choose else List.replicate 64 0⟩ } := rfl

/-- A session's late steps serve their calls as the game's core does, up to their head; a store only writes the share
into the caller's line. -/
theorem late_local_head (X : Tables) (K : Kem) (keep : OutputShares) (rest : Last γ → Run G β)
    (a : OnlineRun G) (F : PostCommit G γ) (s : State G) (H : Here G) (l : Line) :
    ∃ l', next X (Run.prog (late K keep (serve keep) F >>= rest) H) l =
        next X (Run.prog (late K keep (serve keep) (lateHead X a F s).1 >>= rest) H) l' ∧
        l'.host = l.host ∧ l'.left = l.left := by
  induction F generalizing s l with
  | done b => exact ⟨l, rfl, rfl, rfl⟩
  | fail => exact ⟨l, rfl, rfl, rfl⟩
  | send m k _ => exact ⟨l, rfl, rfl, rfl⟩
  | ask x k ih =>
    have e : Run.prog (late K keep (serve keep) (.ask x k) >>= rest) H =
        Run.prog (serve keep x >>= fun y => late K keep (serve keep) (k y) >>= rest) H := by
      show Run.prog ((serve keep x >>= fun y => late K keep (serve keep) (k y)) >>= rest) H = _
      rw [LawfulMonad.bind_assoc (m := StateT (Here G) Prg)]
    rw [e, next_run_bind]
    by_cases hx : ∀ key sh, x ≠ .store key sh
    · rw [(serve_ends X keep s a x hx H l).2]
      exact ih _ _ l
    · push Not at hx
      obtain ⟨key, sh, rfl⟩ := hx
      rw [serve_store_next]
      obtain ⟨l'', h1, h2, h3⟩ := ih () (Tables.valueOf X.ora (s.serve a (.store key sh))).2 _
      exact ⟨l'', h1, h2, h3⟩
end Refine.Helped
