import Refine.MoulinHelped.Join.LinkedStores
import Refine.MoulinHelped.Join.Online
import Refine.MoulinHelped.Join.StartSeam
open MoulinMajority MoulinHelped
/-! # The ends of the four kinds of session -/
noncomputable section
namespace Refine.Helped.Seamed
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ : Type} (K : Kem) (d : Duty G)

theorem yields_pure (X : Tables) (v : β) (H : Here G) : Yields X (pure v) H v H := fun _ => rfl
theorem _root_.Refine.Helped.Yields.eq {X : Tables} {x : Run G β} {H v v' H₁ H₂} (h : Yields X x H v H₁) (h' : Yields X x H v' H₂) : v = v' ∧ H₁ = H₂ := by
  have := (h ⟨⟨0, 0, 0⟩, none, none⟩).symm.trans (h' _); cases this; exact ⟨rfl, rfl⟩
/-- The points take the pad on the new context, and then the term of the deposit. -/
def repay {α : Type} (keep : OutputShares) (p : ReadyBatch) (g : Here G → OutputShares → Run G α) : Run G α := do
  let H ← get; let t := H.l.task; let j := H.l.party
  let y ← lift (hashAt "mask" [H.l.sid, MoulinHelped.pack [(false, 2816)] (ofP fun n => slot p.maskedKey (n / 256) (n % 256))])
  let x ← lift (H.padsOn t.parties y); let x₀ ← lift (H.padsOn t.parties H.l.sid)
  let keep := Function.update keep .pad (keep .pad + (x - x₀))
  g H (Function.update keep .part (depositShare t j p keep))
theorem repay_next {α : Type} (X : Tables) (keep : OutputShares) (p : ReadyBatch) (g : Here G → OutputShares → Run G α) (H : Here G) (L : Line) :
    next X (Run.prog (repay keep p g) H) L = next X (Run.prog (g H (readied X H keep (some p))) H) L := by
  have ends {α : Type} {q : Prg α} {a : α} (h : Gives X q (.ok a)) : EndsP X q L (.ok a) L := ⟨by rw [exec, h L], h L⟩
  unfold repay
  rw [next_run_bind_ok X (endsR_get H L), next_run_bind_ok X (endsR_lift (ends fun _ => Ev.hash' ..)),
    next_run_bind_ok X (endsR_lift (ends (H.padsOn_gives X _ _))), next_run_bind_ok X (endsR_lift (ends (H.padsOn_gives X _ _)))]
  rfl
def unitEnd (keep : OutputShares) : Last (Option ReadyBatch) → Run G (Last Unit)
  | .done none => pure (.done ())
  | .done (some p) => repay keep p fun H keep => pure (.last (if H.l.party ∈ H.l.task.signers then [] else
      MoulinHelped.pack [(false, 512 + 2788 * H.l.task.attempts), (true, (8 + 8 * #H.l.task.signers) * H.l.task.attempts)] (keep .part)))
  | .last m => pure (.last m)
theorem unit_yields (X : Tables) (keep : OutputShares) (p : ReadyBatch) (H : Here G) :
    Yields X (unitEnd keep (.done (some p))) H (.last (told X H keep (.done (some p)))) H := fun L => by
  show next X (Run.prog (unitEnd keep _) H) L = _
  simp only [unitEnd, told]
  rw [repay_next]; rfl
/-- The end of a batch: the points take the term of the deposit, and a helper tells it. -/
def poolEnd (keep : OutputShares) : Last (Option ReadyBatch) → Run G (Last (OutputShares × ReadyBatch × Bytes))
  | .done (some p) => repay keep p fun H keep =>
    (if H.l.party ∈ H.l.task.signers then pure [] else lift (H.message { sum := keep .part })) >>= fun m => pure (.done (keep, p, m))
  | .done none => pure (.last [])
  | .last m => pure (.last m)
theorem pool_yields (X : Tables) (keep : OutputShares) (p : ReadyBatch) (H : Here G) : ∃ m, Yields X (poolEnd keep (.done (some p))) H
    (.done (readied X H keep (some p), p, m)) H ∧ (Landed H → m = told X H keep (.done (some p))) ∧ (Long H.l → m.length ≠ 1) := by
  by_cases hj : H.l.party ∈ H.l.task.signers
  · refine ⟨[], fun L => ?_, fun _ => (if_pos hj).symm, fun _ => by simp⟩
    show next X (Run.prog (poolEnd keep _) H) L = _
    simp only [poolEnd]
    rw [repay_next]
    simp only [if_pos hj]; rfl
  obtain ⟨m, hm⟩ := Filing.gives_message (X := X) H { sum := readied X H keep (some p) .part }
  have one {m'} (h : ∀ L, EndsP X (H.message { sum := readied X H keep (some p) .part }) L (.ok m') L) : m = m' := by
    have := (hm ⟨⟨0, 0, 0⟩, none, none⟩).2.symm.trans (h _).2; cases this; rfl
  refine ⟨m, fun L => ?_, fun l => ?_, fun l => ?_⟩
  · show next X (Run.prog (poolEnd keep _) H) L = _
    simp only [poolEnd]
    rw [repay_next]
    simp only [if_neg hj]
    rw [next_run_bind, (endsR_lift (X := X) (hm L)).2]; rfl
  · rw [told, if_neg hj]; exact one fun L => by rw [l.message hj]; exact endsP_pure _ _
  · obtain ⟨m', a, b⟩ := message_length X H { sum := readied X H keep (some p) .part } l
    rwa [one a]
theorem unit_ends {t : MoulinHelped.Task G} (ht : newHome t ≠ none) (keep : OutputShares) : EndsBy (fun _ => none) t keep PartySteps.done (unitEnd (G := G) keep) := by
  refine ⟨⟨⟨fun b => .inl ⟨b, rfl⟩, fun X e H => ?_⟩, fun X e H L _ h => ?_⟩, fun X e H v H' he => ?_, fun X b y H e => absurd e ht⟩
  · rcases e with (_ | p) | _
    exacts [⟨_, H, fun _ => rfl, fun _ => rfl⟩, ⟨_, H, unit_yields X keep p H, fun _ => rfl⟩, ⟨_, H, fun _ => rfl, fun _ => rfl⟩]
  · rcases e with (_ | p) | _
    · show ([] : Bytes).length ≠ 1; simp
    · rw [Run.prog, unit_yields X keep p H]
      show (told X H keep (.done (some p))).length ≠ 1
      unfold told; dsimp only; split
      exacts [by simp, pack_ne_one _ _]
    · exact h _ rfl
  · rcases e with (_ | _) | _
    · obtain ⟨-, rfl⟩ := he.eq (yields_pure X _ H); exact ⟨rfl, _, rfl, nofun⟩
    · exact nomatch (he.eq (unit_yields X keep _ H)).1
    · exact nomatch (he.eq (yields_pure X _ H)).1
theorem pool_ends (t : MoulinHelped.Task G) (keep : OutputShares) : EndsBy some t keep PartySteps.done (poolEnd (G := G) keep) := by
  refine ⟨⟨⟨fun b => .inl ⟨b, rfl⟩, fun X e H => ?_⟩, fun X e H L l h => ?_⟩, fun X e H v H' he => ?_, fun X b y H _ e => ?_⟩
  · rcases e with (_ | p) | _
    · exact ⟨_, _, yields_pure X _ H, fun _ => rfl⟩
    · obtain ⟨m, a, b, -⟩ := pool_yields X keep p H
      exact ⟨_, _, a, fun h => b (h _ p rfl rfl)⟩
    · exact ⟨_, _, yields_pure X _ H, fun _ => rfl⟩
  · rcases e with (_ | p) | _
    · show ([] : Bytes).length ≠ 1; simp
    · obtain ⟨m, a, -, b⟩ := pool_yields X keep p H
      rw [Run.prog, a]; exact b l
    · exact h _ rfl
  · rcases e with (_ | p) | _
    · exact nomatch (he.eq (yields_pure X _ H)).1
    · obtain ⟨m, a, -⟩ := pool_yields X keep p H
      obtain ⟨⟨⟩, rfl⟩ := he.eq a
      exact ⟨rfl, _, rfl, fun _ _ _ u => by cases u; exact ⟨rfl, rfl⟩⟩
    · exact nomatch (he.eq (yields_pure X _ H)).1
  · cases e
    obtain ⟨m, a, -⟩ := pool_yields X keep y H
    exact ⟨_, a, nofun⟩
theorem online_ends (t : MoulinHelped.Task G) (keep : OutputShares) : EndsBy (fun _ => none) t keep onlineFin (pure : Last Bool → Run G (Last Bool)) := by
  refine ⟨⟨⟨fun b => ?_, fun X e H => ⟨_, _, yields_pure X _ H, fun _ => ?_⟩⟩, fun X e H L _ h => ?_⟩, fun X e H v H' he => ?_, fun X b y H _ e => ?_⟩
  · cases b
    exacts [.inr rfl, .inl ⟨_, rfl⟩]
  · rcases e with (_ | _) | _ <;> rfl
  · cases e
    exacts [show ([] : Bytes).length ≠ 1 by simp, h _ rfl]
  · obtain ⟨rfl, rfl⟩ := he.eq (yields_pure X _ H); exact ⟨rfl, _, rfl, nofun⟩
  · cases b <;> cases e

theorem quiet_of {rest : Last (PrepResult G) → Run G (Last δ)} (share : Vals) (F : OutputShares → PrepResult G → Here G → PostCommit G γ) (tail : OutputShares → Last γ → Run G (Last δ))
    (hF : ∀ keep κ H, ∃ s k, F keep κ H = .send s k) (ht : ∀ keep m, tail keep (.last m) = pure (.last m))
    (done : ∀ κ H, (rest (.done κ)).run H = (do let keep ← pass κ share; let H ← get; late K keep (serve keep) (F keep κ H) >>= tail keep).run H)
    (last : ∀ m, rest (.last m) = pure (.last m)) : RestQuiet rest := by
  refine ⟨fun X e H l => ?_, last⟩
  rcases e with κ | m
  swap
  · rw [last]; rfl
  generalize hk : enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share = keep
  obtain ⟨s, k, e⟩ := hF keep κ H.crossed
  have := Filing.send_line (X := X) (K := K) (keep := keep) (rest := tail keep) (fun m H => ⟨_, H, by rw [ht]; exact fun _ => rfl⟩) s k H.crossed l
  rw [Run.prog, done]
  simp only [Run.prog, StateT.run_bind, pass_run, pure_bind, StateT.run_get, hk] at this ⊢
  rwa [e]
theorem passed_reply (H : Here G) (S key z) (h : H.l.task = .batch S key z) : ∃ S' z', H.crossed.l.task = .batch S' key z' := by
  unfold Here.crossed; split
  · exact ⟨S, z, h⟩
  · dsimp only; rw [h]; rcases z with ⟨_, _ | _, _, _⟩ <;> exact ⟨_, _, rfl⟩
theorem key_seam (ρ : ℕ) : Seam K (fun _ => none) (.keygen ρ : MoulinHelped.Task G) 0 (keyRest K) := by
  refine ⟨quiet_of K 0 (fun _ _ H => keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0) (fun _ => pure) (fun _ _ _ => ⟨_, _, rfl⟩) (fun _ _ => rfl)
    (fun _ _ => by simp only [keyRest, _root_.bind_pure]) fun _ => rfl,
    unitEnd, fun κ H hH => ?_, unit_ends nofun⟩
  have hk : H.l.task.slots = 0 := by rw [hH]; rfl
  simp only [keyRest, StateT.run_bind, pass_run, Here.crossed_of hk, pure_bind, StateT.run_get, entered, hH]
  simp only [late_map, StateT.run_bind, LawfulMonad.bind_assoc]
  conv_lhs => rw [← _root_.bind_pure (StateT.run _ _)]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [unitEnd]
theorem reshare_seam (S key ρ) : Seam K (fun _ => none) (.reshare S key ρ) d.share (reshareRest K d key ρ) := by
  refine ⟨quiet_of K d.share (fun _ _ H => resharing H.l.task H.l.party key ρ 0) (fun _ => pure) (fun _ _ _ => ⟨_, _, rfl⟩) (fun _ _ => rfl)
    (fun _ _ => by simp only [reshareRest, _root_.bind_pure]) fun _ => rfl,
    unitEnd, fun κ H hH => ?_, unit_ends nofun⟩
  have hk : H.l.task.slots = 0 := by rw [hH]; rfl
  simp only [reshareRest, StateT.run_bind, pass_run, Here.crossed_of hk, pure_bind, StateT.run_get, entered, hH]
  simp only [late_map, StateT.run_bind, LawfulMonad.bind_assoc]
  conv_lhs => rw [← _root_.bind_pure (StateT.run _ _)]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [unitEnd]
theorem batch_seam (S key z) : Seam K some (.batch S key z) d.share (batchRest K d key) := by
  refine ⟨quiet_of K d.share (fun keep κ H => openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed)
    (fun keep e => poolEnd keep (match e with | .last m => .last m | .done p => .done (some p))) (fun _ _ _ => ⟨_, _, rfl⟩) (fun _ _ => rfl)
    (fun κ _ => congrArg (StateT.run · _) (congrArg (pass κ d.share >>= ·) (funext fun keep => congrArg (get >>= ·) (funext fun H =>
      congrArg (_ >>= ·) (funext fun e => by cases e <;> simp only [poolEnd, repay, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]))))) fun _ => rfl, poolEnd, fun κ H hH => ?_, pool_ends _⟩
  obtain ⟨S', z', e⟩ := passed_reply H S key z hH
  simp only [batchRest, StateT.run_bind, pass_run, pure_bind, StateT.run_get, entered, e]
  simp only [late_map, StateT.run_bind, LawfulMonad.bind_assoc]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp only [poolEnd, repay, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, StateT.run_bind, StateT.run_pure]
end Refine.Helped.Seamed
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ : Type} {K : Kem} {X : Tables}
/-- The steps past the commit point halt only where a step fails. -/
theorem late_mild {keep : OutputShares} {rest : Last γ → Run G β} (hr : ∀ e H, ∃ v H', Yields X (rest e) H v H') (F : PostCommit G γ) (H : Here G) :
    ∀ L e L', next X (Run.prog (late K keep (serve keep) F >>= rest) H) L = .done (.error e) L' → ∃ w, e = .failed w := by
  induction F with
  | done b =>
    intro L e L' u
    obtain ⟨v, H', w⟩ := hr (.done b) H
    rw [show Run.prog (late K keep (serve keep) (.done b) >>= rest) H = ((rest (.done b)).run H).run from rfl, w] at u
    cases u
  | fail => intro L e L' u; cases u; exact ⟨_, rfl⟩
  | ask x k ih =>
    intro L
    have e : ∃ a L', next X (Run.prog (serve keep x) H) L = .done (.ok (a, H)) L' := by
      by_cases hx : ∀ key sh, x ≠ .store key sh
      · exact ⟨_, _, (serve_ends X keep ⟨[], [], [], [], [], 0, {}⟩ ⟨H.l.party, ⟨H.l.task, []⟩, (0, keep), [], none, none⟩ x hx H L).2⟩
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
    · obtain ⟨v, H', w⟩ := hr (.last m) _
      rw [Run.prog, w] at u; cases u
    · cases u
theorem EndsL.yields {out : β → Option Bytes} {keep fin} {rest : Last γ → Run G β} (h : EndsL out keep fin rest) (e H) :
    ∃ v H', Yields X (rest e) H v H' := let ⟨v, H', a, _⟩ := h.2 X e H; ⟨v, H', a⟩
theorem ite_done {α : Type} {P : Prop} [Decidable P] {x : Next α} {m k L v L'} (h : (if P then x else .wait m k L) = .done v L') : x = .done v L' := by
  split at h; exacts [h, nomatch h]
theorem seam_mild {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {rest : Last (PrepResult G) → Run G (Last δ)} (q : RestQuiet rest) {t share tail} (x : EndsK K t share rest tail)
    (y : ∀ keep, EndsL (shown ready) keep PartySteps.done (tail keep) ∧ ∀ X, ShowsLast X (shown ready) (tail keep)) (F : PreCommit G (PrepResult G)) {H : Here G} (ht : H.l.task = t) (L : Line) :
    (H.l.attempts = 0 → Long H.l → Long H.crossed.l → Plainly (shown ready) (next X (Run.prog (early K F >>= rest) H) L)) ∧
      ∀ e L', next X (Run.prog (early K F >>= rest) H) L = .done (.error e) L' → ∃ w, e = .failed w := by
  refine ⟨fun u v w => early_plainly F u v (fun κ _ L => ?_) (fun m H' L hm => ?_) L, fun e L' u => ?_⟩
  · rw [rest_done_next K X x κ H ht L]
    exact late_plainly ((y _).2 X) _ (by unfold Here.crossed; split <;> exact u) w L
  · rw [q.2]; exact hm
  cases F with
  | done κ =>
    rw [show Run.prog (early K (.done κ) >>= rest) H = Run.prog (rest (.done κ)) H from rfl, rest_done_next K X x κ H ht L] at u
    exact late_mild (y _).1.yields _ _ _ _ _ u
  | fail => cases u; exact ⟨_, rfl⟩
  | ask z => exact z.elim
  | send s k =>
    obtain ⟨m, hm⟩ := Filing.gives_message (X := X) (H.staged s.step) (s.body H.own)
    rw [early_send_next X K s k rest H L rfl m (hm L).1] at u
    have := ite_done u
    rw [q.2] at this; cases this
/-- A step before the commit point ends with a last message at most. -/
theorem seam_last {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {rest : Last (PrepResult G) → Run G (Last δ)} (q : RestQuiet rest) {t t' share tail}
    (x : EndsK K t share rest tail) (y : ∀ keep, EndsBy ready t' keep PartySteps.done (tail keep)) (F : PreCommit G (PrepResult G)) {H : Here G}
    (ht : H.l.task = t) (L : Line) (u H' L') : next X (Run.prog (early K F >>= rest) H) L ≠ .done (.ok (.done u, H')) L' := by
  intro e
  cases F with
  | done κ =>
    rw [show Run.prog (early K (.done κ) >>= rest) H = Run.prog (rest (.done κ)) H from rfl, rest_done_next K X x κ H ht L] at e
    obtain ⟨s, k, w⟩ : ∃ s k, entered H.crossed κ = .send s k := by unfold entered; split <;> exact ⟨_, _, rfl⟩
    generalize enterKeep _ _ _ _ _ = keep at e
    obtain ⟨m, hm⟩ := Filing.gives_message (X := X) (H.crossed.staged s.step) (s.body keep)
    rw [w, late_send_next X K keep _ s k _ _ L rfl m (hm L).1] at e
    split at e
    · obtain ⟨v, H₁, z, -⟩ := (y keep).1.1.2 X (.last m) _
      rw [Run.prog, z] at e; cases e
      obtain ⟨-, _, i, -⟩ := (y keep).2.1 _ _ _ _ _ z
      cases i
    · cases e
  | fail => cases e
  | ask z => exact z.elim
  | send s k =>
    obtain ⟨m, hm⟩ := Filing.gives_message (X := X) (H.staged s.step) (s.body H.own)
    rw [early_send_next X K s k rest H L rfl m (hm L).1] at e
    have := ite_done e
    rw [q.2] at this; cases this
end Refine.Helped
