import Refine.MoulinMajorityFull.Proof.JoinSettleCore
import Refine.MoulinMajorityFull.Proof.LocalRulesEnds
import Refine.MoulinMajorityFull.Proof.StartServe
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β γ : Type}

theorem next_onOra (X : Tables) (p : Box.X α) (l : Line) : next X (onOra p).run l = .done (.ok (Tables.ev X.ora p)) l := by
  show next X (Except.ok <$> p.via fun z => call (Query.ora z)) l = _
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact ih _

theorem ends_lift_onOra (X : Tables) (p : Box.X α) (H : Here G) (l : Line) :
    EndsR X (lift (onOra p) : Run G α) H l (.ok (Tables.ev X.ora p, H)) l := by
  have e : ((lift (onOra p) : Run G α).run H) = onOra ((·, H) <$> p) := by
    simp only [lift, StateT.run_lift, onOra_map]; rfl
  refine ⟨exec_lift_onOra X p H l, ?_⟩
  show next X ((lift (onOra p) : Run G α).run H).run l = _
  rw [e, next_onOra, ev_map]

theorem serve_ends (X : Tables) (d : Duty G) (keep : OutputShares) (s : State G) (a : OnlineRun G) (x : Ask)
    (hx : ∀ key sh, x ≠ .store key sh) (H : Here G) (l : Line) :
    EndsR X (serve d keep x) H l (.ok ((Tables.ev X.ora (s.serve a x)).1, H)) l := by
  cases x with
  | matrix rho =>
    have e : (serve d keep (.matrix rho) : Run G _) = lift (onOra (call (Ora.a rho))) := rfl
    rw [e]; convert ends_lift_onOra X _ H l using 3; simp only [State.serve, ev_map]
  | weights rid ω =>
    have e : (serve d keep (.weights rid ω) : Run G _) = lift (onOra (call (Ora.tie rid ω))) := rfl
    rw [e]; convert ends_lift_onOra X _ H l using 3; simp only [State.serve, ev_map]
  | spend key A m =>
    have e : (serve d keep (.spend key A m) : Run G _) = lift (onOra (digest MoulinMajority.hash (key.pk A) m)) := by
      simp only [serve, digest_onOra]
    rw [e]; convert ends_lift_onOra X _ H l using 3; simp only [State.serve, ev_map]
  | offsets r A mu wt =>
    have e : (serve d keep (.offsets r A mu wt) : Run G _) = lift (onOra ((fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
        each 32 fun τ => (wt τ).elim (pure none) (pickOffset r MoulinMajority.hash A mu))) := by
      simp only [serve, onOra_map, onOra_each]
      congr; funext τ; cases wt τ <;> simp [Option.elim, onOra_pure, steer_onOra]
    rw [e]; convert ends_lift_onOra X _ H l using 3; simp only [State.serve, ev_map]
  | store key sh => exact absurd rfl (hx key sh)
  | report key => exact endsR_pure (X := X) () H l

def HostKeeps (l l' : Line) : Prop :=
  l'.host.map (fun h => (h.seed, h.hedge, h.calls, h.tape, h.lasts, h.sound)) =
    l.host.map (fun h => (h.seed, h.hedge, h.calls, h.tape, h.lasts, h.sound))
theorem HostKeeps.refl (l : Line) : HostKeeps l l := rfl
theorem HostKeeps.trans {l l' l'' : Line} (h : HostKeeps l l') (h' : HostKeeps l' l'') : HostKeeps l l'' := Eq.trans h' h

def StoreOk (X : Tables) (d : Duty G) : Prop := ∀ key sh (H : Here G) (l : Line), l.past = [] → l.stopped = false →
  (∃ rep l', next X (Run.prog (store d key sh) H) l = .done (.ok ((), { H with report := rep })) l' ∧ l'.past = [] ∧
    l'.stopped = false ∧ HostKeeps l l') ∨
  (∃ l', next X (Run.prog (store d key sh) H) l = .done (.error .disk) l') ∨
  (∃ l', next X (Run.prog (store d key sh) H) l = .stop l')

theorem late_local_head (X : Tables) (K : Kem) (d : Duty G) (keep : OutputShares) (hS : StoreOk X d) (rest : Last γ → Run G β)
    (a : OnlineRun G) (F : PostCommit G γ) (s : State G) (H : Here G) (l : Line) (hp : l.past = []) (hs : l.stopped = false) :
    (∃ rep l', next X (Run.prog (late K keep (serve d keep) F >>= rest) H) l =
        next X (Run.prog (late K keep (serve d keep) (lateHead X a F s).1 >>= rest) { H with report := rep }) l' ∧
        l'.past = [] ∧ l'.stopped = false ∧ HostKeeps l l') ∨
    (∃ l', next X (Run.prog (late K keep (serve d keep) F >>= rest) H) l = .done (.error .disk) l') ∨
    (∃ l', next X (Run.prog (late K keep (serve d keep) F >>= rest) H) l = .stop l') := by
  induction F generalizing s H l with
  | done b => exact .inl ⟨H.report, l, rfl, hp, hs, .refl l⟩
  | fail => exact .inl ⟨H.report, l, rfl, hp, hs, .refl l⟩
  | send m k _ => exact .inl ⟨H.report, l, rfl, hp, hs, .refl l⟩
  | ask x k ih =>
    have e : Run.prog (late K keep (serve d keep) (.ask x k) >>= rest) H =
        Run.prog (serve d keep x >>= fun y => late K keep (serve d keep) (k y) >>= rest) H := by
      show Run.prog ((serve d keep x >>= fun y => late K keep (serve d keep) (k y)) >>= rest) H = _
      rw [LawfulMonad.bind_assoc (m := StateT (Here G) Prg)]
    rw [e, next_run_bind]
    by_cases hx : ∀ key sh, x ≠ .store key sh
    · rw [(serve_ends X d keep s a x hx H l).2]
      exact ih _ _ H l hp hs
    · push Not at hx
      obtain ⟨key, sh, rfl⟩ := hx
      rcases hS key (sh keep) H l hp hs with ⟨rep, l', hn, hp', hs', hk⟩ | ⟨l', hn⟩ | ⟨l', hn⟩
      · rw [show serve d keep (.store key sh) = store d key (sh keep) from rfl, hn]
        rcases ih () (Tables.ev X.ora (s.serve a (.store key sh))).2 { H with report := rep } l' hp' hs' with
          ⟨rep', l'', h1, h2, h3, h4⟩ | h | h
        · exact .inl ⟨rep', l'', h1, h2, h3, hk.trans h4⟩
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rw [show serve d keep (.store key sh) = store d key (sh keep) from rfl, hn]; exact .inr (.inl ⟨l', rfl⟩)
      · rw [show serve d keep (.store key sh) = store d key (sh keep) from rfl, hn]; exact .inr (.inr ⟨l', rfl⟩)
end Refine.MoulinMajorityFull
