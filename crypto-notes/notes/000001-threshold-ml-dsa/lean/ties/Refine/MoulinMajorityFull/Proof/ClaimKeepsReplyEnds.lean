import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRespond
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStep
open _root_.Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (fin : α → St G → Dn G β)
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem filed_none_of_done {β : Type} {X : Tables} {d : Duty G} {s s' : OnState G} {c : ℕ} {p : Paused G β} {common : Bytes}
    {h : Host} {b : β × Here G} {l' : Line} (hF : Filed X d s s' c p common h (.done (.ok b) l')) (hh : l'.host = some h) :
    s'.1.2.2.2.stored = s.1.2.2.2.stored ∧ s'.1.1.stored = s.1.1.stored := by
  rcases hF with ⟨e1, e2, -⟩ | ⟨key, share, l, H, -, -, -, -, -, -, -, hw⟩
  · exact ⟨e1, e2⟩
  · exfalso
    dsimp only at hw
    split_ifs at hw with hr
    · obtain ⟨L, hL⟩ := hw; cases hL
    · obtain ⟨L, hL, hLh⟩ := hw
      simp only [Next.line] at hL
      obtain rfl : l' = L := Option.some_inj.mp (Option.mem_def.mp hL)
      rw [hh] at hLh
      have hfe := congrArg (fun x => Option.map Host.files x) hLh
      simp only [Option.map_some, Option.some.injEq] at hfe
      have hl : h.lacks (fix 64 (storedAt X d key share H).rh) = true := by
        cases e : h.lacks (fix 64 (storedAt X d key share H).rh)
        · exact absurd (Or.inl e) hr
        · rfl
      have hnone : h.files (fix 64 (storedAt X d key share H).rh) = none := by
        unfold Host.lacks at hl; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hl; exact hl.1
      have := congrFun hfe (fix 64 (storedAt X d key share H).rh)
      simp only [Function.update_self] at this
      rw [hnone] at this; cases this

theorem keyed_same (r : RunOf G) (cm pr : Bytes) : (r.keyed cm pr).owner = r.owner ∧ (r.keyed cm pr).c = r.c ∧
    (r.keyed cm pr).parts = r.parts ∧ (r.keyed cm pr).kind = r.kind ∧ (r.keyed cm pr).party = r.party := by
  unfold RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem heard_same (X : Tables) (rn : RunOf G) (cm pr : Bytes) : (rn.heard X cm pr).owner = rn.owner ∧
    (rn.heard X cm pr).c = rn.c ∧ (rn.heard X cm pr).parts = rn.parts ∧ (rn.heard X cm pr).kind = rn.kind ∧
    (rn.heard X cm pr).party = rn.party := by
  unfold RunOf.heard
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact keyed_same _ _ _

theorem respond_fixed_ns {X : Tables} {c : ℕ} {cm pr : Bytes} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point}
    {y : Option Bytes} (hrp : RespondPost k last X c cm pr d b l y d' b' l')
    (hns : ∀ τ, d.traces[c]? = some τ → ¬ τ.Stores) :
    (d'.pk = d.pk ∧ d'.committees = d.committees ∧ d'.grants = d.grants ∧ d'.approved = d.approved ∧ d'.disk = d.disk ∧
      d'.spent = d.spent ∧ d'.opened = d.opened ∧ d'.vouched = d.vouched) ∧
    d'.traces.length = d.traces.length ∧ ∀ c', c' ≠ c → d'.traces[c']? = d.traces[c']? := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, hm⟩ := hrp
  have fin : d'.disk = d.disk → (d'.traces = d.traces ∨ ∃ τ, d'.traces = d.traces.set c τ) → _ := fun hdk htr =>
    (⟨⟨e1, e2, e3, e4, hdk, e5, e6, e7⟩, by rcases htr with h | ⟨τ, h⟩ <;> simp [h],
      fun c' hc' => by rcases htr with h | ⟨τ, h⟩ <;> simp [h, List.getElem?_set_ne (Ne.symm hc')]⟩ :
      (d'.pk = d.pk ∧ d'.committees = d.committees ∧ d'.grants = d.grants ∧ d'.approved = d.approved ∧ d'.disk = d.disk ∧
        d'.spent = d.spent ∧ d'.opened = d.opened ∧ d'.vouched = d.vouched) ∧
      d'.traces.length = d.traces.length ∧ ∀ c', c' ≠ c → d'.traces[c']? = d.traces[c']?)
  cases hτ : d.traces[c]? with
  | none => rw [hτ] at hm; exact fin hm.2.2.1 (Or.inl hm.2.1)
  | some τ =>
    have hnst := hns τ hτ
    rw [hτ] at hm
    simp only at hm
    split_ifs at hm with h1 h2
    all_goals first
      | exact fin hm.2.2.1 (Or.inl hm.2.1)
      | exact fin hm.2.2.1 (Or.inr ⟨_, hm.2.1⟩)
      | (obtain ⟨htr, q0, y0, l2, -, hc⟩ := hm
         cases y0 with
         | none => exact fin hc.2.1 (Or.inr ⟨_, htr⟩)
         | some m =>
           obtain ⟨hy0, -, hdk⟩ := hc
           rw [if_neg (fun h => hnst h.1)] at hdk
           exact fin hdk (Or.inr ⟨_, htr⟩))

def stepSettled (q : SignerQ B W) (box : Box) (y : Handle) (o n : ℕ) (c' : Chain (DutyQ B W)) (stood : Stood (DoneQ B) EndQ)
    (h' : Host) : Except EndQ StepQ × PartyQ (DutyQ B W) B ApprovalsQ :=
  (({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none }).afterStep
    stood h').settle y.2 o (n + 1) c' stood

theorem marking_ended (q : SignerQ B W) (box : Box) (y : Handle) (o n : ℕ) (c' : Chain (DutyQ B W)) (e : EndQ) (h' h₀ : Host) :
    SignerQ.marking h₀ (stepSettled q box y o n c' (.ended e) h').1 = (stepSettled q box y o n c' (.ended e) h').1 := by
  unfold stepSettled PartyQ.settle
  dsimp only
  split <;> first | rfl | contradiction

theorem q_call_settled (X : Tables) (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true) {o : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, n, ch)) (hmax : n < Aeneas.Std.Usize.max)
    {stood : Stood (DoneQ B) EndQ} {c' : Chain (DutyQ B W)} {h' : Host}
    (hstep : ch.step (pq.run X) (q.party.host.enter box) (some (cm, pr, n)) = .ok (stood, c', h'))
    (hfit : PartyQ.Fits stood c')
    (hsound : (({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none }).afterStep
      stood h').host.sound = true) :
    SignerQ.call pq X (.step y cm pr n) box q =
      .ok (SignerQ.stepShown (SignerQ.marking (stepSettled q box y o n c' stood h').2.host (stepSettled q box y o n c' stood h').1),
        { q.entered box with party := (stepSettled q box y o n c' stood h').2 }) := by
  rw [q_step_advance pq X y cm pr n box q hc hn hs hw hmax]
  have hs1 : ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none }).host.sound = true := hs
  rw [advance_of_step (pq.run X) ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none })
    y.2 o (n + 1) ch _ hs1 hstep hfit]
  simp only [PartyQ.sound, hsound, if_true]
  first | rfl | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; done)

theorem procTied_dropRun {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {os : OnState G}
    {h : Party G} {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) (n0 : ℕ) {o f : ℕ}
    {ch : Chain (DutyQ B W)} (hw : q.party.waiting n0 = some (o, f, ch)) :
    ProcTied pq K X s d os h { p with runs := drop' p.runs n0 }
      { q with party := { q.party with waiting := Function.update q.party.waiting n0 none } } := by
  refine { hpt with
    mem := PartyTie.moved' hpt.mem s ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl hpt.mem.keygens ⟨rfl, rfl, rfl⟩
    runs := ?_, closed := ?_, cleared := ?_, nodup := ?_, fresh := ?_, traced := ?_, owners := ?_, rounds := ?_ }
  · intro c o' f' ch' hc
    by_cases e : c = n0
    · subst e; simp at hc
    · simp only [Function.update_of_ne e] at hc
      obtain ⟨rr, hrr, e1, e2, e3, e4⟩ := hpt.runs c o' f' ch' hc
      refine ⟨rr, ?_, e1, e2, e3, e4⟩
      simp only [drop', List.mem_filter, decide_eq_true_eq]
      exact ⟨hrr, by rw [e1]; exact e⟩
  · intro e he hwe
    simp only [drop', List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, hne⟩ := he
    have hwe' : q.party.waiting e.1 = none := by
      simpa only [Function.update_of_ne hne] using hwe
    obtain ⟨hl, hc, hr⟩ := hpt.closed e he hwe'
    refine ⟨hl, fun c o' f' ch' hc' => ?_, hr⟩
    by_cases e2 : c = n0
    · subst e2; simp at hc'
    · simp only [Function.update_of_ne e2] at hc'; exact hc c o' f' ch' hc'
  · intro hs
    obtain ⟨hw0, hr⟩ := hpt.cleared hs
    refine ⟨fun c => ?_, hr⟩
    by_cases e : c = n0
    · subst e; simp
    · simp only [Function.update_of_ne e]; exact hw0 c
  · exact hpt.nodup.sublist (List.Sublist.map _ List.filter_sublist)
  · intro e he
    simp only [drop', List.mem_filter] at he
    exact hpt.fresh e he.1
  · intro e he hwe
    simp only [drop', List.mem_filter, decide_eq_true_eq] at he
    refine hpt.traced e he.1 ?_
    simpa only [Function.update_of_ne he.2] using hwe
  · intro e he
    simp only [drop', List.mem_filter] at he
    exact hpt.owners e he.1
  · intro e he
    simp only [drop', List.mem_filter] at he
    exact hpt.rounds e he.1

theorem approvedTied_dropRun {X : Tables} {hist : List Point} {d : Hosts G} {h : Party G} {p : Proc G} {q : SignerQ B W}
    (ha : ApprovedTied X hist d h p q) (n0 : ℕ) :
    ApprovedTied X hist d h { p with runs := drop' p.runs n0 }
      { q with party := { q.party with waiting := Function.update q.party.waiting n0 none } } := by
  refine { ha with
    phases := fun r a hw hs => ?_
    phasesHeld := fun r a hw hs e he h1 h2 => ?_
    runsOnline := fun e he h1 h2 => ?_ }
  · have hne : r ≠ n0 := by rintro rfl; simp at hs
    simp only [Function.update_of_ne hne] at hs
    obtain ⟨e, he, e1, e2, e3⟩ := ha.phases r a hw hs
    refine ⟨e, ?_, e1, e2, e3⟩
    simp only [drop', List.mem_filter, decide_eq_true_eq]
    exact ⟨he, by rw [e1]; exact hne⟩
  · have hne : r ≠ n0 := by rintro rfl; simp at hs
    simp only [Function.update_of_ne hne] at hs
    simp only [drop', List.mem_filter] at he
    exact ha.phasesHeld r a hw hs e he.1 h1 h2
  · simp only [drop', List.mem_filter, decide_eq_true_eq] at he
    simp only [Function.update_of_ne he.2] at h2 ⊢
    exact ha.runsOnline e he.1 h1 h2

end Refine.MoulinMajorityFull
