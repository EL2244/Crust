import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStep
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStepAt
import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.JoinShort
import Refine.MoulinMajorityFull.Proof.JoinStopLate
import Refine.MoulinMajorityFull.Proof.LocalChain
import Refine.MoulinMajorityFull.Proof.LocalRulesNext
import Refine.MoulinMajorityFull.Proof.Task
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (fin : α → St G → Dn G β)
  (last : Approvals.LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem q_show_advance {X : Tables} (y : Handle) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true) {o fl : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, fl, ch)) :
    SignerQ.call pq X (.disclose y) box q =
      (fun (z : Except EndQ Bytes × PartyQ (DutyQ B W) B ApprovalsQ) =>
        ((match z.1 with | Except.ok w => Shown.sent (msgOf w) | Except.error _ => Shown.sent none), { q.entered box with party := z.2 })) <$>
        (do
          let z : Except EndQ StepQ × PartyQ (DutyQ B W) B ApprovalsQ ←
            ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none }).advance
            (pq.run X) y.2 o ch fl (some none)
          match z.1 with
          | Except.error e => pure (Except.error e, z.2)
          | Except.ok (.last w) => pure (Except.ok w, z.2)
          | Except.ok _ => .fail .panic) := by
  unfold SignerQ.call
  rw [if_neg (not_not.2 hc)]
  show SignerQ.showRun _ _ y = _
  unfold SignerQ.showRun SignerQ.own
  rw [if_pos hn]
  unfold PartyQ.showEnd PartyQ.sound
  have hs1 : (q.party.host.enter box).sound = true := hs
  simp only [hs1, if_true]
  have hw1 : (q.entered box).party.waiting y.2 = some (o, fl, ch) := hw
  rw [hw1]
  rfl

theorem end_step {D O E γ : Type} (X : Tables) (run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line))
    (kind : Aeneas.Std.core.result.Result O E → Halt → Prop) (P : Prg (γ × Here G))
    (R : Aeneas.Std.core.result.Result O E → Line → γ × Here G → Prop)
    (hkind : ∀ t e, kind t e → ∃ y, t = .Err y) (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (c : Chain D) (p : Paused G γ) (hc : ChainAt X P c p) (h : Host)
    (hm0 : Meets X id kind (run c.duty (Line.start (c.tape ++ [.got none]) (some h))) P (Line.start (c.tape ++ [.got none]) (some h)) R)
    (hold : ∀ z ∈ pointsAsked X P.run (Line.start c.tape none), Risky z → ¬ Bad X z)
    (hnew : ∀ z ∈ pointsAsked X (p.prog none) (Line.start [] (some h)), ¬ Risky z)
    {e : Halt} {l' : Line} (hE : next X (p.prog none) (Line.start [] (some h)) = .done (.error e) l') :
    ∃ y, c.step run h (some none) = .ok (.ended y, { c with tape := c.tape ++ .got none :: l'.made, left := l'.left },
      l'.host.getD h) ∧ kind (.Err y) e := by
  obtain ⟨m, l₀, hw⟩ := hc
  have hl0 : l₀.left = none := by
    have := upto_waits_left X P.run (Line.start c.tape none); rw [hw] at this; exact this
  have hgood : ∀ z ∈ pointsAsked X P.run (Line.start (c.tape ++ [.got none]) (some h)), Risky z → ¬ Bad X z := by
    rw [chain_points X P.run c.tape m p.prog l₀ hw none h, hl0]
    intro z hz hr
    rcases List.mem_append.1 hz with hz | hz
    · exact hold z hz hr
    · exact absurd hr (hnew z hz)
  have hs := chain_step_at X run kind P R hkind hR c m p.prog l₀ hw none h hm0 hgood
  have hn := resume_next X p.prog none h l₀.left
  rw [hl0] at hs hn
  rw [show ({ Line.start [] (some h) with left := none } : Line) = Line.start [] (some h) from rfl, hE] at hn
  rw [hn] at hs
  exact hs

theorem q_show_ended {X : Tables} (y : Handle) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true) {o fl : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, fl, ch)) {yq : EndQ} {c' : Chain (DutyQ B W)} {h' : Host}
    (hstep : ch.step (pq.run X) (q.party.host.enter box) (some none) = .ok (.ended yq, c', h'))
    (hfit : PartyQ.Fits (Stood.ended yq : Stood (DoneQ B) EndQ) c') (hsrc : yq ≠ .source) (hs' : h'.sound = true)
    (hq4 : ∀ w, PartyQ.leftOf c' = some w → yq = .shown) :
    SignerQ.call pq X (.disclose y) box q = .ok ((match PartyQ.leftOf c' with | some w => .sent (msgOf w) | none => .sent none),
      { q.entered box with party := ({ (q.entered box).party with
        waiting := Function.update (q.entered box).party.waiting y.2 none, host := h' } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o }) := by
  rw [q_show_advance pq y box q hc hn hs hw]
  have hs1 : ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none } :
      PartyQ (DutyQ B W) B ApprovalsQ).host.sound = true := hs
  rw [advance_of_step (pq.run X) _ y.2 o fl ch (some none) hs1 hstep hfit]
  have hafter : ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none } :
      PartyQ (DutyQ B W) B ApprovalsQ).afterStep (.ended yq) h' = { (q.entered box).party with
        waiting := Function.update (q.entered box).party.waiting y.2 none, host := h' } := by
    unfold PartyQ.afterStep
    cases yq <;> first | rfl | exact absurd rfl hsrc
  rw [hafter]
  unfold PartyQ.sound
  simp only [hs', if_true]
  unfold PartyQ.settle PartyQ.dropIfEnded
  cases hl : PartyQ.leftOf c' with
  | none =>
    cases yq <;> simp only [hl] <;>
      first | rfl | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | simp [Functor.map, Aeneas.Std.bind_ok, pure]
  | some w =>
    have := hq4 w hl
    subst this
    simp only [hl]
    first | rfl | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | simp [Functor.map, Aeneas.Std.bind_ok, pure]

theorem dropSteps_update {D B' J : Type} (m : PartyQ D B' J) {r o f : ℕ} {ch : Chain D} (hw : m.waiting r = some (o, f, ch))
    (h : Host) :
    ({ m with waiting := Function.update m.waiting r none, host := h } : PartyQ D B' J).dropSteps o =
      { m.dropSteps o with host := h } := by
  unfold PartyQ.dropSteps
  simp only [PartyQ.mk.injEq, and_true, true_and]
  funext c
  by_cases e : c = r
  · subst e; rw [Function.update_self, hw]; simp
  · rw [Function.update_of_ne e]

theorem end_of_mirror (k : Kit G) {X : Tables} (hX : Fits k X) {run : RunQ (DutyQ B W) B} {γ : Type}
    {P : Prg (γ × Here G)} {kind : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Halt → Prop}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    (hkind : ∀ t e, kind t e → ∃ y, t = .Err y) (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hshown : ∀ y, kind (.Err y) .disclosed → y = .shown) (hsrc : ∀ y e, kind (.Err y) e → y = .source → e = .source)
    {ch : Chain (DutyQ B W)}
    (hrun : ∀ past h, ShortPast (Line.start past (some h)) → Meets X id kind (run ch.duty (Line.start past (some h))) P
      (Line.start past (some h)) R) (hsp : ShortPast (Line.start ch.tape none))
    {p : Paused G γ} (hc : ChainAt X P ch p) (hns : NoSpent P.run) (hsw : ShortWords P.run)
    (hold : ∀ z ∈ pointsAsked X P.run (Line.start ch.tape none), Risky z → ¬ Bad X z) {os : OnState G} {cL : ℕ}
    (hmir : (∃ rest, MirrorE k.K os cL p rest) ∨ ∃ (δ : Type) (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans)
      (fin : δ → PostCommit G (Option ReadyBatch)) (rest : Last δ → Run G γ), MirrorL k.K os cL p keep serve fin rest)
    (pick : Pick) (f : Feed) (hq : Host) :
    ∃ yq c' h', ch.step run hq (some none) = .ok (.ended yq, c', h') ∧
      PartyQ.Fits (Stood.ended yq : Stood (DoneQ B) EndQ) c' ∧ yq ≠ .source ∧ h' = hq ∧
      (∀ w, PartyQ.leftOf c' = some w → yq = .shown) ∧
      (wireAt k X pick (.abort cL) os.1.1 (os.1.2.2, os.2) f).1 = PartyQ.leftOf c' := by
  have hout : ∃ (e : Halt) (l' : Line), next X (p.prog none) (Line.start [] (some hq)) = .done (.error e) l' ∧
      l'.host = some hq ∧ l'.made = [] ∧ (e = .disclosed ∨ e = .fail) ∧ (e = .fail → l'.left = none) ∧
      (wireAt k X pick (.abort cL) os.1.1 (os.1.2.2, os.2) f).1 = (match l'.left with | some (some m) => some m | _ => none) ∧
      (∀ z ∈ pointsAsked X (p.prog none) (Line.start [] (some hq)), ¬ Risky z) := by
    rcases hmir with ⟨rest, hM⟩ | ⟨δ, keep, serve, fin, rest, hM⟩
    · obtain ⟨l, e0, a, kf, lock, hl, -, -, -, -, -, -, hP, -⟩ := id hM
      have hs := stop_early' k X pick hX hM hq none f
      have hn := stop_next k X hP (Line.start [] (some hq)) rfl
      have hnew : ∀ z ∈ pointsAsked X (p.prog none) (Line.start [] (some hq)), ¬ Risky z := fun z hz hr =>
        List.not_mem_nil (stop_points (X := X) k.K hP (Line.start [] (some hq)) [] z hz hr)
      by_cases hsh : p.H.ShowsAt lock
      · rw [if_pos hsh] at hn
        refine ⟨.disclosed, _, hn, rfl, rfl, Or.inl rfl, (fun e => by cases e), ?_, hnew⟩
        rw [show (⟨[], some hq, [], none, none, false⟩ : Line) = Line.start [] (some hq) from rfl, hn] at hs
        obtain ⟨m, hm1, hm2⟩ := hs
        rw [hm2]; simp only [Option.some.injEq] at hm1 ⊢; exact hm1.symm
      · rw [if_neg hsh] at hn
        refine ⟨.fail, _, hn, rfl, rfl, Or.inr rfl, fun _ => rfl, ?_, hnew⟩
        rw [show (⟨[], some hq, [], none, none, false⟩ : Line) = Line.start [] (some hq) from rfl, hn] at hs
        exact hs
    · obtain ⟨h1, h2⟩ := stop_late' k X pick hM hq none f
      exact ⟨.fail, _, h1, rfl, rfl, Or.inr rfl, fun _ => rfl, h2, fun z hz hr =>
        List.not_mem_nil (stop_late_points k X hM (Line.start [] (some hq)) [] z hz hr)⟩
  obtain ⟨e, l', hE, hhost, hmade, he, hfail, hwire, hnew⟩ := hout
  have hsp' : ShortPast (Line.start (ch.tape ++ [.got none]) (some hq)) := by
    intro c0 p0 n0 hmem
    rcases List.mem_append.1 hmem with hmem | hmem
    · exact hsp c0 p0 n0 hmem
    · simp at hmem
  have hm0 := hrun (ch.tape ++ [.got none]) hq hsp'
  obtain ⟨yq, hstep, hk⟩ := end_step X run kind P R hkind hR ch p hc hq hm0 hold hnew hE
  have hgood : ∀ z ∈ pointsAsked X P.run (Line.start (ch.tape ++ [.got none]) (some hq)), Risky z → ¬ Bad X z := by
    obtain ⟨m, l₀, hw⟩ := hc
    have hl0 : l₀.left = none := by
      have := upto_waits_left X P.run (Line.start ch.tape none); rw [hw] at this; exact this
    rw [chain_points X P.run ch.tape m p.prog l₀ hw none hq, hl0]
    intro z hz hr
    rcases List.mem_append.1 hz with hz | hz
    · exact hold z hz hr
    · exact absurd hr (hnew z hz)
  have hfit := reply_fits hsw hns hc hm0 hgood hstep
  refine ⟨yq, _, _, hstep, hfit, fun hy => ?_, by rw [hhost]; rfl, fun w hw => ?_, ?_⟩
  · have := hsrc yq e hk hy
    rcases he with rfl | rfl <;> cases this
  · rcases he with rfl | rfl
    · exact hshown yq hk
    · simp only [PartyQ.leftOf, hfail rfl] at hw; cases hw
  · rw [hwire]; simp only [PartyQ.leftOf]; rcases l'.left with _ | _ | m <;> rfl

end Refine.MoulinMajorityFull
