import Refine.MoulinMajority.Join.LinkedStores
import Refine.MoulinMajority.Join.MsgLength
import Refine.MoulinMajority.Join.Online
import Refine.MoulinMajority.Join.StartSeam
open MoulinMajority
/-! # The ends of the four kinds of session -/
noncomputable section
namespace Refine.Moulin.Seamed
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ : Type} (K : Kem) (d : Duty G)

theorem pure_inj {α : Type} {a b : α} (h : (pure a : Prog Query Query.Ans α) = pure b) : a = b := by cases h; rfl
def unitEnd : Last (Option ReadyBatch) → Run G (Last Unit)
  | .done _ => pure (.done ())
  | .last m => pure (.last m)
def poolEnd (keep : OutputShares) : Last (Option ReadyBatch) → Run G (Last (OutputShares × ReadyBatch))
  | .done (some p) => pure (.done (keep, p))
  | .done none => pure (.last [])
  | .last m => pure (.last m)
theorem unit_ends {t : MoulinMajority.Task G} (ht : newHome t ≠ none) (keep : OutputShares) : EndsBy (fun _ => none) t keep PartySteps.done (unitEnd (G := G)) := by
  refine ⟨⟨fun b => .inl ⟨b, rfl⟩, fun e H => ?_⟩, fun e H v H' he => ?_, fun b y H e => absurd e ht⟩
  · cases e <;> exact ⟨_, _, rfl, rfl⟩
  · cases e <;> cases pure_inj he
    exact ⟨rfl, _, rfl, nofun⟩
theorem pool_ends (t : MoulinMajority.Task G) (keep : OutputShares) : EndsBy some t keep PartySteps.done (poolEnd (G := G) keep) := by
  refine ⟨⟨fun b => .inl ⟨b, rfl⟩, fun e H => ?_⟩, fun e H v H' he => ?_, fun b y H _ e => ?_⟩
  · rcases e with (_ | _) | _ <;> exact ⟨_, _, rfl, rfl⟩
  · rcases e with (_ | p) | _ <;> cases pure_inj he
    exact ⟨rfl, _, rfl, fun _ _ u => by cases u; exact ⟨rfl, rfl⟩⟩
  · cases e; exact ⟨_, rfl, nofun⟩
theorem online_ends (t : MoulinMajority.Task G) (keep : OutputShares) : EndsBy (fun _ => none) t keep onlineFin (pure : Last Bool → Run G (Last Bool)) := by
  refine ⟨⟨fun b => ?_, fun e H => ?_⟩, fun e H v H' he => ?_, fun b y H _ e => ?_⟩
  · cases b
    exacts [.inr rfl, .inl ⟨_, rfl⟩]
  · cases e <;> exact ⟨_, _, rfl, rfl⟩
  · cases pure_inj he; exact ⟨rfl, _, rfl, nofun⟩
  · cases b <;> cases e

theorem quiet_of {rest : Last (PrepResult G) → Run G (Last δ)} (share : Vals) (F : OutputShares → PrepResult G → Here G → PostCommit G δ)
    (hF : ∀ keep κ H, ∃ s k, F keep κ H = .send s k)
    (done : ∀ κ, rest (.done κ) = do let keep ← pass κ share; let H ← get; late K keep (serve keep) (F keep κ H))
    (last : ∀ m, rest (.last m) = pure (.last m)) : RestQuiet rest := by
  refine ⟨fun X e H l => ?_, last⟩
  rcases e with κ | m
  swap
  · rw [last]; rfl
  generalize hk : enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share = keep
  obtain ⟨s, k, e⟩ := hF keep κ H.passed
  have := Filing.send_line (X := X) (K := K) (keep := keep) (fin := fun _ => .fail) (rest := pure) (out := shown)
    ⟨fun _ => .inr rfl, fun e H => by cases e <;> exact ⟨_, _, rfl, rfl⟩⟩ s k H.passed l
  rw [done]
  simp only [Run.prog, StateT.run_bind, pass_run, pure_bind, StateT.run_get, hk, _root_.bind_pure] at this ⊢
  rwa [e]
theorem passed_reply (H : Here G) (S key z) (h : H.l.task = .batch S key z) : ∃ S' z', H.passed.l.task = .batch S' key z' := by
  unfold Here.passed; split
  · exact ⟨S, z, h⟩
  · dsimp only; rw [h]; rcases z with ⟨_, _ | _, _⟩ <;> exact ⟨_, _, rfl⟩
theorem key_seam (ρ : ℕ) : Seam K (fun _ => none) (.keygen ρ : MoulinMajority.Task G) 0 (keyRest K) := by
  refine ⟨quiet_of K 0 (fun _ _ H => keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0) (fun _ _ _ => ⟨_, _, rfl⟩) (fun _ => rfl) fun _ => rfl,
    fun _ => unitEnd, fun κ H hH => ?_, unit_ends nofun⟩
  have hk : H.l.task.slots = 0 := by rw [hH]; rfl
  simp only [keyRest, StateT.run_bind, pass_run, Here.passed_of hk, pure_bind, StateT.run_get, entered, hH]
  simp only [late_map, StateT.run_bind, LawfulMonad.bind_assoc]
  conv_lhs => rw [← _root_.bind_pure (StateT.run _ _)]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [unitEnd]
theorem reshare_seam (S key ρ) : Seam K (fun _ => none) (.reshare S key ρ) d.share (reshareRest K d key ρ) := by
  refine ⟨quiet_of K d.share (fun _ _ H => resharing H.l.task H.l.party key ρ 0) (fun _ _ _ => ⟨_, _, rfl⟩) (fun _ => rfl) fun _ => rfl,
    fun _ => unitEnd, fun κ H hH => ?_, unit_ends nofun⟩
  have hk : H.l.task.slots = 0 := by rw [hH]; rfl
  simp only [reshareRest, StateT.run_bind, pass_run, Here.passed_of hk, pure_bind, StateT.run_get, entered, hH]
  simp only [late_map, StateT.run_bind, LawfulMonad.bind_assoc]
  conv_lhs => rw [← _root_.bind_pure (StateT.run _ _)]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [unitEnd]
theorem batch_seam (S key z) : Seam K some (.batch S key z) d.share (batchRest K d key) := by
  refine ⟨quiet_of K d.share (fun keep κ H => (keep, ·) <$> openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed)
    (fun _ _ _ => ⟨_, _, rfl⟩) (fun _ => rfl) fun _ => rfl, poolEnd, fun κ H hH => ?_, pool_ends _⟩
  obtain ⟨S', z', e⟩ := passed_reply H S key z hH
  simp only [batchRest, StateT.run_bind, pass_run, pure_bind, StateT.run_get, entered, e]
  simp only [late_map, StateT.run_bind, LawfulMonad.bind_assoc]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [poolEnd]
end Refine.Moulin.Seamed
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ : Type} {K : Kem} {X : Tables}
/-- The steps past the commit point halt only where a step fails. -/
theorem late_mild {out : β → Option Bytes} {keep : OutputShares} {rest : Last γ → Run G β} (hr : ShowsLast out rest) (F : PostCommit G γ) (H : Here G) :
    ∀ L e L', next X (Run.prog (late K keep (serve keep) F >>= rest) H) L = .done (.error e) L' → ∃ w, e = .failed w := by
  induction F with
  | done b =>
    intro L e L' u
    obtain ⟨v, H', w, -⟩ := hr (.done b) H
    rw [show Run.prog (late K keep (serve keep) (.done b) >>= rest) H = ((rest (.done b)).run H).run from rfl, w] at u
    cases u
  | fail => intro L e L' u; cases u; exact ⟨_, rfl⟩
  | ask x k ih =>
    intro L
    have e : ∃ a L', next X (Run.prog (serve keep x) H) L = .done (.ok (a, H)) L' := by
      by_cases hx : ∀ key sh, x ≠ .store key sh
      · exact ⟨_, _, (serve_ends X keep ⟨[], [], [], [], [], 0⟩ ⟨H.l.party, ⟨H.l.task, []⟩, (0, keep), [], none, none⟩ x hx H L).2⟩
      · push Not at hx; obtain ⟨key, sh, rfl⟩ := hx; exact ⟨_, _, rfl⟩
    obtain ⟨a, L', e⟩ := e
    rw [show late K keep (serve keep) (.ask x k) = serve keep x >>= fun y => late K keep (serve keep) (k y) from rfl,
      LawfulMonad.bind_assoc, next_run_bind, e]
    exact ih a L'
  | send s k _ =>
    intro L e L' u
    obtain ⟨m, hm⟩ := Filing.gives_message (X := X) (H.staged s.step) (s.body keep)
    rw [late_send_next X K keep _ s k rest H L rfl m (hm L).1] at u
    split at u
    · obtain ⟨v, H', w, -⟩ := hr (.last m) _
      rw [Run.prog, w] at u; cases u
    · cases u
theorem seam_mild {rest : Last (PrepResult G) → Run G (Last δ)} (q : RestQuiet rest) {t share tail} (x : EndsK K t share rest tail)
    (y : ∀ keep, EndsL shown PartySteps.done (tail keep)) (F : PreCommit G (PrepResult G)) {H : Here G} (ht : H.l.task = t) (L : Line) :
    (H.l.attempts = 0 → Long H.l → Long H.passed.l → Plainly shown (next X (Run.prog (early K F >>= rest) H) L)) ∧
      ∀ e L', next X (Run.prog (early K F >>= rest) H) L = .done (.error e) L' → ∃ w, e = .failed w := by
  refine ⟨fun u v w => early_plainly F u v (fun κ _ L => ?_) (fun m H' L hm => ?_) L, fun e L' u => ?_⟩
  · rw [rest_done_next K X x κ H ht L]
    exact late_plainly (y _).2 _ (by unfold Here.passed; split <;> exact u) w L
  · rw [q.2]; exact hm
  cases F with
  | done κ =>
    rw [show Run.prog (early K (.done κ) >>= rest) H = Run.prog (rest (.done κ)) H from rfl, rest_done_next K X x κ H ht L] at u
    exact late_mild (y _).2 _ _ _ _ _ u
  | fail => cases u; exact ⟨_, rfl⟩
  | ask z => exact z.elim
  | send s k =>
    obtain ⟨m, hm⟩ := Filing.gives_message (X := X) (H.staged s.step) (s.body H.own)
    rw [early_send_next X K s k rest H L rfl m (hm L).1] at u
    split at u
    · rw [q.2] at u; cases u
    · cases u
/-- A step before the commit point ends with a last message at most. -/
theorem seam_last {ready : δ → Option (OutputShares × ReadyBatch)} {rest : Last (PrepResult G) → Run G (Last δ)} (q : RestQuiet rest) {t t' share tail}
    (x : EndsK K t share rest tail) (y : ∀ keep, EndsBy ready t' keep PartySteps.done (tail keep)) (F : PreCommit G (PrepResult G)) {H : Here G}
    (ht : H.l.task = t) (L : Line) (u H' L') : next X (Run.prog (early K F >>= rest) H) L ≠ .done (.ok (.done u, H')) L' := by
  intro e
  cases F with
  | done κ =>
    rw [show Run.prog (early K (.done κ) >>= rest) H = Run.prog (rest (.done κ)) H from rfl, rest_done_next K X x κ H ht L] at e
    obtain ⟨s, k, w⟩ : ∃ s k, entered H.passed κ = .send s k := by unfold entered; split <;> exact ⟨_, _, rfl⟩
    generalize enterKeep _ _ _ _ _ = keep at e
    obtain ⟨m, hm⟩ := Filing.gives_message (X := X) (H.passed.staged s.step) (s.body keep)
    rw [w, late_send_next X K keep _ s k _ _ L rfl m (hm L).1] at e
    split at e
    · obtain ⟨v, H₁, z, -⟩ := (y keep).1.2 (.last m) _
      rw [Run.prog, z] at e; cases e
      obtain ⟨-, _, i, -⟩ := (y keep).2.1 _ _ _ _ z
      cases i
    · cases e
  | fail => cases e
  | ask z => exact z.elim
  | send s k =>
    obtain ⟨m, hm⟩ := Filing.gives_message (X := X) (H.staged s.step) (s.body H.own)
    rw [early_send_next X K s k rest H L rfl m (hm L).1] at e
    split at e
    · rw [q.2] at e; cases e
    · cases e
end Refine.Moulin
