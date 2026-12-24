import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineStartProcs
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStep
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStore
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreDuty
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreKeyShare
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreLast
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStorePairs
import Refine.MoulinMajorityFull.Proof.JoinShort
import Refine.MoulinMajorityFull.Proof.KeyShareSaved
import Refine.MoulinMajorityFull.Proof.PartyBoundsAll
open Common Refine.MoulinMajorityFull.Send _root_.Rust Moulin.Proof MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem q_wait_call {X : Tables} (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hqc : q.calls < 2 ^ 39) (hn' : y.1 = q.number) (hs : q.party.host.sound = true) {o : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, n, ch)) (hmax : n < Aeneas.Std.Usize.max) {m : Option Bytes}
    {c' : Chain (DutyQ B W)} {h₁ : Host}
    (hstep : ch.step (pq.run X) (q.party.host.enter box) (some (cm, pr, n)) = .ok (.waiting m, c', h₁))
    (hfit : PartyQ.Fits (D := DutyQ B W) (B := B) (.waiting m) c') (hs1 : h₁.sound = true) :
    SignerQ.call pq X (.step y cm pr n) box q =
      .ok (.sent (leaving (m.getD [])), { q with party := { q.party with host := h₁, waiting := Function.update q.party.waiting y.2 (some (o, n + 1, c')) }, calls := q.calls + 1 }) := by
  rw [q_step_advance pq X y cm pr n box q hqc hn' hs hw hmax]
  have hs0 : ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none }).host.sound = true := hs
  rw [advance_of_step (pq.run X) _ y.2 o (n + 1) ch _ hs0 hstep hfit]
  have hs2 : (({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none }).afterStep
      (.waiting m) h₁).host.sound = true := hs1
  unfold PartyQ.sound
  simp only [hs2, if_true]
  simp only [Functor.map, Aeneas.Std.bind_ok]
  cases m with
  | none => simp [PartyQ.settle, PartyQ.dropIfEnded, PartyQ.afterStep, SignerQ.stepShown, SignerQ.marking, leaving, Function.update_idem]
  | some mm =>
    simp [PartyQ.settle, PartyQ.dropIfEnded, PartyQ.afterStep, SignerQ.stepShown, SignerQ.marking, leaving, msgOf, Function.update_idem]

theorem keyed_fields (r : RunOf G) (c p : Bytes) :
    (r.keyed c p).c = r.c ∧ (r.keyed c p).kind = r.kind ∧ (r.keyed c p).round = r.round ∧ (r.keyed c p).owner = r.owner ∧
    (r.keyed c p).party = r.party ∧ (r.keyed c p).parts = r.parts ∧ (r.keyed c p).committee = r.committee ∧
    (r.keyed c p).new = r.new := by
  unfold RunOf.keyed
  simp only
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kept_heard_fields (r : RunOf G) (X : Tables) (c p : Bytes) (t : MoulinMajority.Task G) (m : Bytes) :
    ((r.heard X c p).kept t m).c = r.c ∧ ((r.heard X c p).kept t m).kind = r.kind ∧
    ((r.heard X c p).kept t m).owner = r.owner ∧
    ((r.heard X c p).kept t m).party = r.party ∧ ((r.heard X c p).kept t m).parts = r.parts ∧
    ((r.heard X c p).kept t m).committee = r.committee ∧ ((r.heard X c p).kept t m).new = r.new := by
  have hh : (r.heard X c p).c = r.c ∧ (r.heard X c p).kind = r.kind ∧ (r.heard X c p).round = r.round ∧
      (r.heard X c p).owner = r.owner ∧ (r.heard X c p).party = r.party ∧ (r.heard X c p).parts = r.parts ∧
      (r.heard X c p).committee = r.committee ∧ (r.heard X c p).new = r.new := by
    unfold RunOf.heard
    split_ifs
    all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | exact keyed_fields _ c p
  obtain ⟨a1, a2, -, a4, a5, a6, a7, a8⟩ := hh
  unfold RunOf.kept
  split_ifs
  all_goals exact ⟨a1, a2, a4, a5, a6, a7, a8⟩

theorem kept_heard (r : RunOf G) (X : Tables) (c p : Bytes) (t : MoulinMajority.Task G) (m : Bytes) (hk : t.slots = 0) :
    ((r.heard X c p).kept t m).c = r.c ∧ ((r.heard X c p).kept t m).kind = r.kind ∧
    ((r.heard X c p).kept t m).round = r.round + 1 ∧ ((r.heard X c p).kept t m).owner = r.owner ∧
    ((r.heard X c p).kept t m).party = r.party ∧ ((r.heard X c p).kept t m).parts = r.parts ∧
    ((r.heard X c p).kept t m).committee = r.committee ∧ ((r.heard X c p).kept t m).new = r.new := by
  obtain ⟨a1, a2, a4, a5, a6, a7, a8⟩ := kept_heard_fields r X c p t m
  refine ⟨a1, a2, ?_, a4, a5, a6, a7, a8⟩
  have a3 : (r.heard X c p).round = r.round := by
    unfold RunOf.heard
    split_ifs
    all_goals first | rfl | exact (keyed_fields _ c p).2.2.1
  unfold RunOf.kept
  split_ifs with h1 h2
  all_goals first
    | exact absurd hk h2.1
    | simp [a3]

theorem kept_heard_slots (r : RunOf G) (X : Tables) (c p : Bytes) (t : MoulinMajority.Task G) (m : Bytes) :
    ((r.heard X c p).kept t m).slots = r.slots := by
  have hs : (r.heard X c p).slots = r.slots := by
    unfold RunOf.heard
    by_cases h5 : r.kind = 5
    · rw [if_pos h5]
    · rw [if_neg h5]
      unfold RunOf.keyed
      dsimp only
      split_ifs <;> rfl
  unfold RunOf.kept
  split_ifs <;> (try dsimp only) <;> exact hs

theorem kept_heard_wire (r : RunOf G) (X : Tables) (c p : Bytes) (t : MoulinMajority.Task G) (m : Bytes) (hk : t.slots = 0) :
    ((r.heard X c p).kept t m).wire = r.wire + 1 := by
  obtain ⟨-, hkd, hfl, -⟩ := kept_heard r X c p t m hk
  have hh : (r.heard X c p).passed = r.passed := by
    unfold RunOf.heard
    by_cases h5 : r.kind = 5
    · rw [if_pos h5]
    · rw [if_neg h5]
      unfold RunOf.keyed
      dsimp only
      split_ifs <;> rfl
  have hps : ((r.heard X c p).kept t m).passed = r.passed := by
    unfold RunOf.kept
    split_ifs with h1 h2 <;> first | exact hh | exact absurd hk h2.1
  unfold RunOf.wire
  rw [hkd, hfl, hps]
  split_ifs <;> omega

theorem kept_heard_w (r : RunOf G) (X : Tables) (c p : Bytes) (t : MoulinMajority.Task G) (m : Bytes) :
    ((r.heard X c p).kept t m).w = r.w := by
  have hs : (r.heard X c p).w = r.w := by
    unfold RunOf.heard
    by_cases h5 : r.kind = 5
    · rw [if_pos h5]
    · rw [if_neg h5]
      unfold RunOf.keyed
      dsimp only
      split_ifs <;> rfl
  unfold RunOf.kept
  split_ifs <;> (try dsimp only) <;> exact hs

theorem kept_heard_passed (r : RunOf G) (X : Tables) (c p : Bytes) (t : MoulinMajority.Task G) (m : Bytes) (hk : t.slots = 0) :
    ((r.heard X c p).kept t m).passed = r.passed := by
  have hh : (r.heard X c p).passed = r.passed := by
    unfold RunOf.heard
    by_cases h5 : r.kind = 5
    · rw [if_pos h5]
    · rw [if_neg h5]
      unfold RunOf.keyed
      dsimp only
      split_ifs <;> rfl
  unfold RunOf.kept
  split_ifs with h1 h2 <;> first | exact hh | exact absurd hk h2.1

theorem kept_heard_listedAll {r : RunOf G} {X : Tables} {c p : Bytes} {t : MoulinMajority.Task G} {m : Bytes} (hk : t.slots = 0)
    {l : List (ℕ × Bytes × Bytes)} {t' : MoulinMajority.Task G} (h : r.ListedAll l t') : ((r.heard X c p).kept t m).ListedAll l t' := by
  obtain ⟨-, hkd, -, -, hpa, -, -⟩ := kept_heard_fields r X c p t m
  exact h.congr hpa (kept_heard_slots r X c p t m) (kept_heard_w r X c p t m) (kept_heard_passed r X c p t m hk)
    (fun x => hkd ▸ x)

theorem kept_heard_home (r : RunOf G) (X : Tables) (c p : Bytes) (t : MoulinMajority.Task G) (m : Bytes) :
    ((r.heard X c p).kept t m).storedUnder = r.storedUnder := by
  obtain ⟨-, hk, -, -, -, hr, hn⟩ := kept_heard_fields r X c p t m
  unfold RunOf.storedUnder; rw [hk, hr, hn]

theorem onHost_madeW (l : Line) (is : Answer → Bool) (make : Host → Answer × Host) :
    ∀ a ∈ (l.onHost is make).2.made, a ∈ l.made ∨ ∃ h, a = (make h).1 := by
  intro a ha
  unfold Line.onHost at ha
  split_ifs at ha
  · exact Or.inl ha
  · rcases hp : l.past with _ | ⟨b, rest⟩
    · rw [hp] at ha
      rcases hh : l.host with _ | hst
      · rw [hh] at ha; exact Or.inl ha
      · rw [hh] at ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr ⟨hst, ha⟩
    · rw [hp] at ha
      simp only at ha
      split_ifs at ha <;> exact Or.inl ha

theorem next_noGot_gen {γ : Type} (X : Tables) (q : Common.Prog Query Query.Ans γ) : ∀ (l : Line),
    (∀ r, Answer.got r ∉ l.made) →
    match next X q l with | .wait _ _ l' => ∀ r, Answer.got r ∉ l'.made | _ => True := by
  induction q with
  | ret a => intro l _; simp [next]
  | draw p k ih => intro l hl; simp only [next]; exact ih _ l hl
  | ask qq k ih =>
    intro l hl
    cases qq with
    | trade m => simp only [next]; exact hl
    | fn f => simp only [next]; exact ih _ l hl
    | ora z => simp only [next]; exact ih _ l hl
    | leave m =>
      simp only [next]
      refine ih _ (l.leave m) ?_
      intro r hr; unfold Line.leave at hr; split_ifs at hr <;> exact hl r hr
    | fresh pu =>
      simp only [next]
      rcases hf : l.fresh pu with ⟨_ | ⟨_ | y | _ | _ | _ | _⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      intro r hr
      have := onHost_madeW l _ _ (Answer.got r) (by unfold Line.fresh at hf; rw [hf]; exact hr)
      rcases this with h1 | ⟨h, h1⟩
      · exact hl r h1
      · cases h1
    | lacks a =>
      simp only [next]
      rcases hf : l.lacks a with ⟨_ | ⟨_ | _ | b | _ | _ | _⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      intro r hr
      have := onHost_madeW l _ _ (Answer.got r) (by unfold Line.lacks at hf; rw [hf]; exact hr)
      rcases this with h1 | ⟨h, h1⟩
      · exact hl r h1
      · cases h1
    | create a x =>
      simp only [next]
      rcases hf : l.create a x with ⟨_ | ⟨_ | _ | _ | b | _ | _⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      intro r hr
      have := onHost_madeW l _ _ (Answer.got r) (by unfold Line.create at hf; rw [hf]; exact hr)
      rcases this with h1 | ⟨h, h1⟩
      · exact hl r h1
      · cases h1
    | filled e =>
      simp only [next]
      rcases hf : l.filled e with ⟨_ | ⟨_ | _ | _ | _ | b | _⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      intro r hr
      have := onHost_madeW l _ _ (Answer.got r) (by unfold Line.filled at hf; rw [hf]; exact hr)
      rcases this with h1 | ⟨h, h1⟩
      · exact hl r h1
      · cases h1
    | dec ct =>
      simp only [next]
      rcases hf : l.dec X ct with ⟨_ | ⟨_ | _ | _ | _ | _ | cc⟩, l''⟩ <;> simp only <;> try trivial
      refine ih _ l'' ?_
      intro r hr
      have := onHost_madeW l _ _ (Answer.got r) (by unfold Line.dec at hf; rw [hf]; exact hr)
      rcases this with h1 | ⟨h, h1⟩
      · exact hl r h1
      · cases h1
    | spent => simp [next]

theorem next_made_noGot {γ : Type} (X : Tables) (q : Common.Prog Query Query.Ans γ) (h : Host) {m : Option Bytes}
    {k' : Got → Common.Prog Query Query.Ans γ} {l' : Line} (he : next X q (stepLine h) = .wait m k' l') :
    ∀ r, Answer.got r ∉ l'.made := by
  have key := next_noGot_gen X q (stepLine h) (by intro r hr; simp at hr)
  rw [he] at key
  exact key

theorem chainTied_waits {X : Tables} {pq : QParts B W} {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop} {view : γ → Ending} {dL : Duty G}
    {tL : MoulinMajority.Task G} {rn : RunOf G} {ch : Chain (DutyQ B W)} {rs rs' : List (ℕ × Bytes × Bytes)} {cm pr : Bytes} {n : ℕ}
    {h1 : Host} {m : Option Bytes} {k' : Got → Common.Prog Query Query.Ans (Except Halt (γ × Here G))} {l' : Line}
    {g : Moved G}
    (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hmeet : ∀ past h, ShortPast (Line.start past (some h)) →
      Meets X id endKindQ (pq.run X ch.duty (Line.start past (some h))) P (Line.start past (some h)) R)
    (hrisky : ∀ z ∈ pointsAsked X P.run (Line.start ch.tape none), Risky z → ¬ Bad X z)
    (hns : NoSpent P.run) (hsw : ShortWords P.run)
    (hst : rn.kind = 1 ∨ rn.kind = 4 → rn.round ≤ storesAt rn.kind → StoresIn X rn.storedUnder (storesAt rn.kind - rn.round) pp.prog)
    (hls : rn.ListedAll rs tL) (hsub : ∀ x ∈ rs, x ∈ rs') (htape : ShortPast (Line.start ch.tape none))
    (hview : ViewOf pq X rn R view) (hwr : rn.Writes rs dL tL) (hC : ChainAt X P ch pp) (hfp : RoundPlan X view dL tL rn pp.prog) (hat : rn.At tL pp.H)
    (hs1 : h1.sound = true) (hF : Fine X rn.c pp cm pr n h1 g)
    (hA : Agree k (outOf view) tL.attempts h1 (fun s' p' => Joined k.K view dL s' rn.c p') (ReadyAt view rn.c) g
      (next X (pp.prog (some (cm, pr, n))) (stepLine h1)))
    (he : next X (pp.prog (some (cm, pr, n))) (stepLine h1) = .wait m k' l')
    (hgood : ∀ z ∈ pointsAsked X (pp.prog (some (cm, pr, n))) (stepLine h1), Risky z → ¬ Bad X z)
    (hshort : 8 * cm.length + 64 ≤ Aeneas.Std.Usize.max ∧ 8 * pr.length + 64 ≤ Aeneas.Std.Usize.max ∧
      n ≤ Aeneas.Std.Usize.max) (hk0 : tL.slots = 0) :
    ChainTied pq k.K X rs' (joined g.2.1) ((rn.heard X cm pr).kept tL (m.getD []))
      { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none } := by
  have hpass : ¬ (rn.kind = 2 ∧ rn.slots ≠ 0 ∧ ¬ rn.passed = true ∧ rn.round = packedPassAt) :=
    fun x => RunOf.listedAll_k hls x.1 (by simpa using x.2.2.1) x.2.1 hk0
  have hA1 := Agree.plan hfp hat hs1 hF (fun s' p' hj => Joined.link hj) hA hpass
  have hg1 : g.1 = some (m.getD []) := by have := hA; rw [he] at this; exact this.1
  have hA2 : Agree k (outOf view) tL.attempts h1
      (fun s' p' => (Joined k.K view dL s' rn.c p' ∧ RoundPlan X view dL tL ((rn.heard X cm pr).kept tL (g.1.getD [])) p'.prog ∧
        ((rn.heard X cm pr).kept tL (g.1.getD [])).At tL p'.H) ∧
        ((rn.kind = 1 ∨ rn.kind = 4) → rn.round + 1 ≤ storesAt rn.kind →
          StoresIn X rn.storedUnder (storesAt rn.kind - (rn.round + 1)) p'.prog))
      (ReadyAt view rn.c) g (next X (pp.prog (some (cm, pr, n))) (stepLine h1)) := by
    by_cases hc : (rn.kind = 1 ∨ rn.kind = 4) ∧ rn.round + 1 ≤ storesAt rn.kind
    · have hs0 : StoresIn X rn.storedUnder (storesAt rn.kind - (rn.round + 1) + 1) pp.prog := by
        have e : storesAt rn.kind - (rn.round + 1) + 1 = storesAt rn.kind - rn.round := by omega
        rw [e]; exact hst hc.1 (by omega)
      have := Agree.stores hA1 hs0
      exact this.lift (fun _ => rfl) (fun p' hm => ⟨hm.1, fun _ _ => hm.2⟩) (fun _ _ hd => hd)
    · exact hA1.lift (fun _ => rfl) (fun p' hm => ⟨hm, fun h1' h2' => absurd ⟨h1', h2'⟩ hc⟩) (fun _ _ hd => hd)
  rw [he] at hA2
  obtain ⟨-, p', hk', ⟨⟨hJ, hfp', hat'⟩, hst'⟩, -⟩ := hA2
  rw [hg1] at hfp' hat'
  simp only [Option.getD_some] at hfp' hat'
  obtain ⟨m₀, l₀, hw⟩ := hC
  have hl0 : l₀.left = none := by
    have := upto_waits_left X P.run (Line.start ch.tape none); rw [hw] at this; exact this
  have hn := resume_next X pp.prog (some (cm, pr, n)) h1 l₀.left
  rw [hl0, show ({ Line.start [] (some h1) with left := none } : Line) = stepLine h1 from rfl, he] at hn
  obtain ⟨l'', hw', -⟩ := chain_waits X P.run ch.tape m₀ pp.prog l₀ hw (some (cm, pr, n)) h1 m k' _ (by rw [hl0]; exact hn)
  have hpts := chain_points_next X P.run ch.tape m₀ pp.prog l₀ hw (some (cm, pr, n)) h1 m k' _ (by rw [hl0]; exact hn)
  rw [hl0] at hpts
  obtain ⟨hc', hkind', hfl', -, -, hpar', -, -⟩ := kept_heard rn X cm pr tL (m.getD []) hk0
  have hnh : ¬ Linking.Helper p'.H.l.task p'.H.l.party := by rw [hat'.1]; exact not_helper_k0 hk0
  refine ⟨γ, P, p', R, view, dL, tL, hR, hmeet, ⟨m, l'', by rw [← hk']; exact hw'⟩,
    JoinedAny.of_joined hnh (by rw [hc']; exact hJ), fun hh => absurd hh hnh, ?_, hns, hsw, RoundPlan.all hk0 hfp', hat',
    ?_, ?_, ?_, ?_, (hwr.kept X cm pr (m.getD [])).mono hsub⟩
  · intro z hz hrz
    simp only at hz
    rw [hpts] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hrisky z hz hrz
    · exact hgood z hz hrz
  · intro hk14 hle
    rw [hkind'] at hk14 hle ⊢
    rw [hfl'] at hle ⊢
    rw [kept_heard_home]
    exact hst' hk14 hle
  · exact (kept_heard_listedAll hk0 hls).mono hsub
  · intro c' p'' n' hmem
    change Answer.got (some (c', p'', n')) ∈ ch.tape ++ Answer.got (some (cm, pr, n)) :: l'.made at hmem
    rcases List.mem_append.1 hmem with h2 | h2
    · exact htape c' p'' n' h2
    · rcases List.mem_cons.1 h2 with h3 | h3
      · simp only [Answer.got.injEq, Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl, rfl⟩ := h3
        exact hshort
      · exact absurd h3 (next_made_noGot X _ h1 he _)
  · unfold ViewOf at hview ⊢; rw [hpar']; exact hview

theorem mem_assoc {κ ν : Type} [DecidableEq κ] {l : List (κ × ν)} {k : κ} {v : ν} {e : κ × ν} :
    e ∈ assoc l k v ↔ e = (k, v) ∨ (e ∈ l ∧ e.1 ≠ k) := by
  simp [assoc, List.mem_cons, List.mem_filter]

theorem nodup_assoc {κ ν : Type} [DecidableEq κ] {l : List (κ × ν)} (hn : (l.map Prod.fst).Nodup) (k : κ) (v : ν) :
    ((assoc l k v).map Prod.fst).Nodup := by
  unfold assoc
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, hn.sublist (List.Sublist.map _ List.filter_sublist)⟩
  obtain ⟨e, he, heq⟩ := List.mem_map.1 hm
  have := (List.mem_filter.1 he).2
  simp only [decide_eq_true_eq] at this
  exact this heq

theorem procTied_replied {pq : QParts B W} {K : Kem} {X : Tables} {s s' : St G} {d d' : Hosts G}
    {os os' : OnState G} {h : Party G} {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q)
    {n0 o f : ℕ} {rn : RunOf G} {ch : Chain (DutyQ B W)} (hmem : (n0, rn) ∈ p.runs)
    (hw : q.party.waiting n0 = some (o, f, ch))
    (hF : Framed (some rn.c) os os') (hN : NamesIn os) (hrecs : os'.1.2.2.2.stored = os.1.2.2.2.stored)
    (hone : ∀ e ∈ p.runs, e.1 ≠ n0 → rn.c ≠ e.2.c) (hlt : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length)
    {r' : RunOf G} {f' : ℕ} {c' : Chain (DutyQ B W)} {h₁ : Host}
    (hown : r'.owner = o) (hrc : r'.c = rn.c) (hCT : ChainTied pq K X s'.committees os' r' c') (hff : r'.wire = f')
    (hs' : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk)
    (hsound : q.party.host.sound = true) (hh1 : h₁.sound = true) (hseed : h₁.seed = q.party.host.seed)
    (hhedge : h₁.hedge = q.party.host.hedge) (hfiles : h₁.files = q.party.host.files)
    (hslinks : s'.links = s.links) (hflight : r'.round ≤ p.calls + 1) (hdg : d'.grants = d.grants) (hdtr : ∀ c, c ≠ rn.c → d'.traces[c]? = d.traces[c]?)
    (hτ : ∃ τ ∈ d'.traces[rn.c]?, TraceOf τ r') :
    ProcTied pq K X s' d' os' h { p with calls := p.calls + 1, runs := assoc p.runs n0 r' }
      { q with party := { q.party with host := h₁, waiting := Function.update q.party.waiting n0 (some (o, f', c')) }, calls := q.calls + 1 } := by
  have hwq : ∀ c, c ≠ n0 → (Function.update q.party.waiting n0 (some (o, f', c'))) c = q.party.waiting c :=
    fun c hc => Function.update_of_ne hc _ _
  have hmem' : ∀ e ∈ assoc p.runs n0 r', e = (n0, r') ∨ (e ∈ p.runs ∧ e.1 ≠ n0) := fun e he => mem_assoc.1 he
  refine ⟨?mem, ?grants, ?runs, hpt.number, hpt.started, ?closed, ?cleared, nodup_assoc hpt.nodup n0 r', ?fresh, ?qcalls,
    ?traced, ?keyed, ?seeded, ?startedLe, ?owners, ?flights, ?joinRep⟩
  case mem =>
    exact PartyTie.moved' hpt.mem s' hs' ⟨rfl, rfl⟩ ⟨by simp [hh1, hsound], rfl⟩ hseed hfiles hpt.mem.keygens ⟨rfl, rfl, rfl⟩
  case grants =>
    obtain ⟨m, hm, hg⟩ := hpt.grants
    exact ⟨m, by show m ≤ p.calls + 1; omega, hdg ▸ hg⟩
  case runs =>
    intro c0 o0 f0 ch0 hc0
    change Function.update q.party.waiting n0 (some (o, f', c')) c0 = _ at hc0
    by_cases e : c0 = n0
    · subst e
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc0
      obtain ⟨rfl, rfl, rfl⟩ := hc0
      exact ⟨(c0, r'), mem_assoc.2 (Or.inl rfl), rfl, hown, hff, hCT⟩
    · rw [hwq c0 e] at hc0
      obtain ⟨rr, hrr, e1, e2, e3, e4⟩ := hpt.runs c0 o0 f0 ch0 hc0
      have hne : some rn.c ≠ some rr.2.c := fun hh => hone rr hrr (by rw [e1]; exact e) (Option.some_inj.mp hh)
      refine ⟨rr, mem_assoc.2 (Or.inr ⟨hrr, by rw [e1]; exact e⟩), e1, e2, e3, ?_⟩
      rw [hs'.1]
      exact chainTied_framed hF hN hrecs hne e4
  case closed =>
    intro e he hwe
    change Function.update q.party.waiting n0 (some (o, f', c')) e.1 = _ at hwe
    rcases hmem' e he with rfl | ⟨he0, hne⟩
    · simp at hwe
    · rw [show (Function.update q.party.waiting n0 (some (o, f', c'))) e.1 = q.party.waiting e.1 from hwq _ hne] at hwe
      obtain ⟨hcl, hfar, hrd⟩ := hpt.closed e he0 hwe
      refine ⟨fun l hl => ?_, fun c1 o1 f1 ch1 hc1 => ?_, hrd⟩
      · have hl0 : os.1.1.links[e.2.c]? = some (os.1.1.links[e.2.c]'(hlt e he0)) := List.getElem?_eq_getElem _
        obtain ⟨hl1, -⟩ := hF.links e.2.c _ (fun hh => hone e he0 hne (Option.some_inj.mp hh)) hl0
        rw [hl1] at hl; obtain rfl := Option.some_inj.mp hl
        exact hcl _ hl0
      · change Function.update q.party.waiting n0 (some (o, f', c')) c1 = _ at hc1
        by_cases ec : c1 = n0
        · subst ec
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc1
          obtain ⟨rfl, -, -⟩ := hc1
          exact hfar c1 o f ch hw
        · rw [hwq c1 ec] at hc1; exact hfar c1 o1 f1 ch1 hc1
  case cleared => intro hs0; simp [hh1] at hs0
  case fresh =>
    intro e he
    rcases hmem' e he with rfl | ⟨he0, -⟩
    · exact hpt.fresh (n0, rn) hmem
    · exact hpt.fresh e he0
  case qcalls => show q.calls + 1 = p.calls + 1; rw [hpt.qcalls]
  case traced =>
    intro e he hwe
    change (Function.update q.party.waiting n0 (some (o, f', c')) e.1).isSome at hwe
    rcases hmem' e he with rfl | ⟨he0, hne⟩
    · simpa [hrc] using hτ
    · rw [show (Function.update q.party.waiting n0 (some (o, f', c'))) e.1 = q.party.waiting e.1 from hwq _ hne] at hwe
      obtain ⟨τ, hτ0, hTO⟩ := hpt.traced e he0 hwe
      refine ⟨τ, ?_, hTO⟩
      rw [hdtr e.2.c (fun hh => hone e he0 hne hh.symm)]; exact hτ0
  case keyed => rw [hdg]; exact hpt.keyed
  case startedLe => show p.started ≤ s'.links; rw [hslinks]; exact hpt.startedLe
  case owners =>
    intro e he
    rcases hmem' e he with rfl | ⟨he0, -⟩
    · obtain ⟨rr, hrr, e1, e2, -, -⟩ := hpt.runs n0 o f ch hw
      obtain rfl : rr = (n0, rn) := eq_of_fst_nodup hpt.nodup hrr hmem e1
      show r'.owner ≤ p.started
      rw [hown, ← e2]; exact hpt.owners (n0, rn) hmem
    · exact hpt.owners e he0
  case flights =>
    intro e he
    rcases mem_assoc.1 he with rfl | ⟨he0, -⟩
    · exact hflight
    · show e.2.round ≤ p.calls + 1; have := hpt.rounds e he0; omega
  case joinRep => rw [hdg]; exact hpt.joinRep
  case seeded =>
    refine ⟨?_, ?_⟩
    · show h₁.seed = os'.2.2.1 h
      rw [hF.seeds, hseed]; exact hpt.seeded.1
    · show h₁.hedge = p.hedge
      rw [hhedge]; exact hpt.seeded.2

theorem readyTied_replied {X : Tables} {pq : QParts B W} {d d' : Hosts G} {o : Option ℕ} {os os' : OnState G}
    (hF : Framed o os os') (hN : NamesIn os) {p p' : Proc G} {q q' : SignerQ B W} (h : ReadyTied X pq d os p q)
    (hpr : p'.ready = p.ready) (hqr : q'.party.ready = q.party.ready) (hdead : p'.dead = p.dead)
    (htr : ∀ b rd, p.ready.lookup b = some rd → d'.traces[rd.c]? = d.traces[rd.c]?)
    (hc : ∀ b rd, p.ready.lookup b = some rd → o ≠ some rd.c) : ReadyTied X pq d' os' p' q' := by
  refine ⟨fun b rb hb => ?_, fun b rd hd hb => ?_⟩
  · rw [hqr] at hb
    obtain ⟨rd, h1, h2, h3, ⟨H, keep, pool, h4, rest⟩, τ, hτ, h5⟩ := h.1 b rb hb
    refine ⟨rd, by rw [hpr]; exact h1, h2, h3, ⟨H, keep, pool, endedL_framed hF hN (hc b rd h1) h4, rest⟩, τ, ?_, h5⟩
    rw [htr b rd h1]; exact hτ
  · rw [hqr]; rw [hpr] at hb; rw [hdead] at hd; exact h.2 b rd hd hb

theorem approvedTied_replied {X : Tables} {hist hist' : List Point} {d d' : Hosts G} {h : Party G} {p : Proc G}
    {q : SignerQ B W} (ha : ApprovedTied X hist d h p q) (hh : ∀ z ∈ hist, z ∈ hist') (hda : d'.approved = d.approved)
    (hnod : (p.runs.map Prod.fst).Nodup) {n0 o f : ℕ} {ch : Chain (DutyQ B W)} {rn : RunOf G}
    (hw : q.party.waiting n0 = some (o, f, ch)) (hmem : (n0, rn) ∈ p.runs) {r' : RunOf G} {f' : ℕ}
    {c' : Chain (DutyQ B W)} {h₁ : Host} (hk : r'.kind = rn.kind) (h5 : rn.kind = 5 → r'.named = rn.named ∧ r'.msg = rn.msg) :
    ApprovedTied X hist' d' h { p with calls := p.calls + 1, runs := assoc p.runs n0 r' }
      { q with party := { q.party with host := h₁, waiting := Function.update q.party.waiting n0 (some (o, f', c')) }, calls := q.calls + 1 } := by
  have hwq : ∀ c, c ≠ n0 → (Function.update q.party.waiting n0 (some (o, f', c'))) c = q.party.waiting c :=
    fun c hc => Function.update_of_ne hc _ _
  have hold : ∀ e ∈ p.runs, e.1 = n0 → e = (n0, rn) := fun e he e1 => eq_of_fst_nodup hnod he hmem e1
  refine ⟨ha.names, ha.pairs, ha.held, ha.party, fun nm m => by rw [hda]; exact ha.duty nm m, fun x hx => hh _ (ha.seen x hx),
    ha.inj, fun r a hwv hws => ?_, ha.lens, by show p.approved.length ≤ p.calls + 1; have := ha.size; omega,
    fun r a hwv hws e he e1 e5 => ?_, fun e he e5 hws => ?_⟩
  · change (Function.update q.party.waiting n0 (some (o, f', c')) r).isSome at hws
    by_cases er : r = n0
    · subst er
      obtain ⟨e, he, e1, e2, e3⟩ := ha.phases r a hwv (by rw [hw]; rfl)
      obtain rfl := hold e he e1
      obtain ⟨hn1, hm1⟩ := h5 e2
      exact ⟨(r, r'), mem_assoc.2 (Or.inl rfl), rfl, by rw [hk]; exact e2, by rw [hn1, hm1]; exact e3⟩
    · rw [hwq r er] at hws
      obtain ⟨e, he, e1, e2, e3⟩ := ha.phases r a hwv hws
      exact ⟨e, mem_assoc.2 (Or.inr ⟨he, by rw [e1]; exact er⟩), e1, e2, e3⟩
  · change (Function.update q.party.waiting n0 (some (o, f', c')) r).isSome at hws
    rcases mem_assoc.1 he with rfl | ⟨he0, hne⟩
    · simp only at e1; subst e1
      have hk5 : rn.kind = 5 := by rw [← hk]; exact e5
      obtain ⟨hn1, hm1⟩ := h5 hk5
      show (r'.named, r'.msg) ∈ p.approved
      rw [hn1, hm1]
      exact ha.phasesHeld _ a hwv (by rw [hw]; rfl) (n0, rn) hmem rfl hk5
    · have er : r ≠ n0 := by rw [← e1]; exact hne
      rw [hwq r er] at hws
      exact ha.phasesHeld r a hwv hws e he0 e1 e5
  · change (Function.update q.party.waiting n0 (some (o, f', c')) e.1).isSome at hws
    rcases mem_assoc.1 he with rfl | ⟨he0, hne⟩
    · exact ha.runsOnline (n0, rn) hmem (by rw [← hk]; exact e5) (by rw [hw]; rfl)
    · rw [hwq e.1 hne] at hws
      exact ha.runsOnline e he0 e5 hws

theorem fitted_congr' {τ τ' : Trace G} (hs : τ.party = τ'.party) (hn : τ.n = τ'.n) (c p : Bytes) :
    τ.fitted c p = τ'.fitted c p := by
  unfold Trace.fitted; rw [hs, hn]

theorem kept_rho_T_dg (r : RunOf G) (t : MoulinMajority.Task G) (m : Bytes) :
    (r.kept t m).rho = r.rho ∧ (r.kept t m).t = r.t ∧ (r.kept t m).transcript = r.transcript := by
  unfold RunOf.kept; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem heard_dg (r : RunOf G) (X : Tables) (c p : Bytes) (k5 : r.kind ≠ 5) :
    (r.heard X c p).transcript = List.ofFn (X.hashOf "view" [if r.round = 1 then
      List.ofFn (X.hashOf "rid" (r.parts ++ pieces (.replicate (c.length / 64) 64) c)) else r.transcript, c]) := by
  unfold RunOf.heard RunOf.keyed
  rw [if_neg k5]
  dsimp only
  split_ifs <;> rfl

theorem keyed_origin' (r : RunOf G) (c p : Bytes) : (r.keyed c p).origin = r.origin := by
  unfold RunOf.keyed; split_ifs <;> rfl
theorem keyed_home' (r : RunOf G) (c p : Bytes) : (r.keyed c p).storedUnder = r.storedUnder := by
  unfold RunOf.keyed; split_ifs <;> simp only [RunOf.storedUnder]
theorem heard_home' (r : RunOf G) (X : Tables) (c p : Bytes) : (r.heard X c p).storedUnder = r.storedUnder := by
  unfold RunOf.heard; split_ifs
  · rfl
  all_goals simp only []; rw [keyed_home']; simp only [RunOf.storedUnder]
theorem kept_origin (r : RunOf G) (t : MoulinMajority.Task G) (m : Bytes) : (r.kept t m).origin = r.origin := by
  unfold RunOf.kept; split_ifs <;> rfl
theorem heard_origin (r : RunOf G) (X : Tables) (c p : Bytes) : (r.heard X c p).origin = r.origin := by
  unfold RunOf.heard; split_ifs
  · rfl
  all_goals simp only []; rw [keyed_origin']

theorem traceOf_kept_wire (X : Tables) {τ : Trace G} {r : RunOf G} (h : TraceOf τ r) (cm pr : Bytes) (t : MoulinMajority.Task G) (m : Bytes)
    (hw : ((r.heard X cm pr).kept t m).wire = r.wire + 1) (hone : r.wire = 1 ↔ r.round = 1) :
    TraceOf { τ with
      r := if τ.makes ∧ τ.n = 24 then { τ.r with rho := rhoOf fun l => (τ.fitted cm pr 0 l).1 }
        else if τ.makes ∧ τ.n = 26 then { τ.r with t := Moulin.Proof.reduced fun c =>
          (τ.fitted cm pr (c % (G.f (G.committee τ.party) + 1)) (c / (G.f (G.committee τ.party) + 1))).1 } else τ.r,
      n := τ.n + 1,
      digest := hashAtX X "view" [if τ.n = 0 then hashAtX X "rid" (τ.parts ++ pieces (.replicate (cm.length / 64) 64) cm)
            else τ.digest, cm] } ((r.heard X cm pr).kept t m) := by
  obtain ⟨hlv, hseat, h5, hnot5, h14, h2⟩ := h
  obtain ⟨-, hk', -, hseat', hparts', -, -⟩ := kept_heard_fields r X cm pr t m
  obtain ⟨hrho', hT', hdg'⟩ := kept_rho_T_dg (r.heard X cm pr) t m
  have hhome := kept_heard_home r X cm pr t m
  refine ⟨hlv, by rw [hseat']; exact hseat, fun hh => h5 (hk' ▸ hh), fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · have hk5 : r.kind ≠ 5 := by rw [← hk']; exact hh
    obtain ⟨hpa, hn1, hdg, hmk, hjn⟩ := hnot5 hk5
    refine ⟨by rw [hparts']; exact hpa, by show τ.n + 1 + 1 = _; rw [hw]; omega, ?_, by rw [hk']; exact hmk, by rw [hk']; exact hjn⟩
    rw [hdg', heard_dg r X cm pr hk5]
    simp only [hashAtX, Tables.hashOf]
    by_cases hz : τ.n = 0
    · rw [if_pos hz, if_pos (hone.1 (by omega)), hpa]
    · rw [if_neg hz, if_neg (fun e => by have := hone.2 e; omega), hdg]
  · have hh' : r.kind = 1 ∨ r.kind = 4 := by rw [← hk']; exact hh
    have hk5 : r.kind ≠ 5 := by rcases hh' with e | e <;> omega
    obtain ⟨hpa, hn1, hdg, hmk, hjn⟩ := hnot5 hk5
    rw [reply_wire_k14 hh'] at hn1
    obtain ⟨hnew, hrho, hT, hname⟩ := h14 hh'
    have hH := heard_heard (X := X) (c := cm) (p := pr) hk5
    obtain ⟨-, -, -, hHr, hHT⟩ := hH
    have hfit : τ.fitted cm pr = fittedOf r cm pr := by
      unfold fittedOf
      exact fitted_congr' (by rw [hseat]) (by show τ.n = r.round - 1; omega) cm pr
    have hor : ((r.heard X cm pr).kept t m).origin = r.origin := by
      rw [kept_origin, heard_origin]
    refine ⟨by rw [hhome]; exact hnew, ?_, ?_, ?_⟩
    · rw [hrho', hHr]
      by_cases e25 : r.kind = 1 ∧ r.round = 25
      · have : τ.makes ∧ τ.n = 24 := ⟨by rw [hmk]; simp [e25.1], by omega⟩
        simp only [if_pos this, if_pos e25, hfit]
      · have : ¬ (τ.makes ∧ τ.n = 24) := by
          rintro ⟨a, b⟩; apply e25; refine ⟨?_, by omega⟩; rw [hmk] at a; simpa using a
        simp only [if_neg this, if_neg e25]
        split_ifs <;> simp [hrho]
    · rw [hT', hHT]
      by_cases e27 : r.kind = 1 ∧ r.round = 27
      · have h24 : ¬ (τ.makes ∧ τ.n = 24) := by omega
        have : τ.makes ∧ τ.n = 26 := ⟨by rw [hmk]; simp [e27.1], by omega⟩
        simp only [if_neg h24, if_pos this, if_pos e27, hfit, hseat]
      · have : ¬ (τ.makes ∧ τ.n = 26) := by
          rintro ⟨a, b⟩; apply e27; refine ⟨?_, by omega⟩; rw [hmk] at a; simpa using a
        simp only [if_neg this, if_neg e27]
        split_ifs <;> simp [hT]
    · show (if τ.makes ∧ τ.n = 24 then _ else if τ.makes ∧ τ.n = 26 then _ else τ.r).name = _
      rw [hor]
      split_ifs <;> exact hname
  · have hk2 : r.kind = 2 := by rw [← hk']; exact hh
    have hk5 : r.kind ≠ 5 := by omega
    obtain ⟨-, -, -, hmk, -⟩ := hnot5 hk5
    have hmf : τ.makes = false := by rw [hmk]; simp [hk2]
    show (if τ.makes ∧ τ.n = 24 then _ else if τ.makes ∧ τ.n = 26 then _ else τ.r).name = _
    rw [if_neg (by simp [hmf]), if_neg (by simp [hmf]), hparts']
    exact h2 hk2

theorem traceOf_kept (X : Tables) {τ : Trace G} {r : RunOf G} (h : TraceOf τ r) (cm pr : Bytes) (t : MoulinMajority.Task G) (m : Bytes)
    (hk : t.slots = 0) (hone : r.wire = 1 ↔ r.round = 1) :
    TraceOf { τ with
      r := if τ.makes ∧ τ.n = 24 then { τ.r with rho := rhoOf fun l => (τ.fitted cm pr 0 l).1 }
        else if τ.makes ∧ τ.n = 26 then { τ.r with t := Moulin.Proof.reduced fun c =>
          (τ.fitted cm pr (c % (G.f (G.committee τ.party) + 1)) (c / (G.f (G.committee τ.party) + 1))).1 } else τ.r,
      n := τ.n + 1,
      digest := hashAtX X "view" [if τ.n = 0 then hashAtX X "rid" (τ.parts ++ pieces (.replicate (cm.length / 64) 64) cm)
            else τ.digest, cm] } ((r.heard X cm pr).kept t m) :=
  traceOf_kept_wire X h cm pr t m (kept_heard_wire r X cm pr t m hk) hone

theorem procTied_replied_store {pq : QParts B W} {K : Kem} {X : Tables} {s s' : St G} {d d' : Hosts G}
    {os os' : OnState G} {h : Party G} {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q)
    {n0 o f : ℕ} {rn : RunOf G} {ch : Chain (DutyQ B W)} (hmem : (n0, rn) ∈ p.runs)
    (hw : q.party.waiting n0 = some (o, f, ch))
    (hF : Framed (some rn.c) os os') (hN : NamesIn os) (hsh : ∀ tk j v, os.1.2.2.2.share tk j = some v → os'.1.2.2.2.share tk j = some v)
    (hone : ∀ e ∈ p.runs, e.1 ≠ n0 → rn.c ≠ e.2.c) (hlt : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length)
    {r' : RunOf G} {f' : ℕ} {c' : Chain (DutyQ B W)} {h₁ : Host}
    (hown : r'.owner = o) (hrc : r'.c = rn.c) (hCT : ChainTied pq K X s'.committees os' r' c') (hff : r'.wire = f')
    {e : KeptShare G} {r0 : Saved} (hs' : s'.committees = s.committees ∧ s'.stored = e :: s.stored ∧ s'.pk = s.pk)
    (hsound : q.party.host.sound = true) (hh1 : h₁.sound = true) (hseed : h₁.seed = q.party.host.seed)
    (hhedge : h₁.hedge = q.party.host.hedge) (hfiles : h₁.files = update q.party.host.files (digOf e.committee) (some (r0.bytes X)))
    (hhost : e.host = h) (hfit0 : r0.Fits) (hlack : q.party.host.files (digOf e.committee) = none) (hcalled : r0.called = e.called)
    (hlen : e.committee.length = 64) (hrec : diskKeyShare X (h₁.ek X) h₁.files e.committee e.called = some (r0.clear, r0.bytes X))
    (hval : r0.clear.party = G.point e.party ∧ r0.clear.rho = e.rho ∧ r0.clear.t = e.t)
    (hros : ∃ ρ, s.committeeBy e.committee = some (ρ, r0.clear.committee))
    (hslinks : s'.links = s.links) (hflight : r'.round ≤ p.calls + 1) (hdg : d'.grants = d.grants) (hdtr : ∀ c, c ≠ rn.c → d'.traces[c]? = d.traces[c]?)
    (hτ : ∃ τ ∈ d'.traces[rn.c]?, TraceOf τ r') :
    ProcTied pq K X s' d' os' h { p with calls := p.calls + 1, runs := assoc p.runs n0 r' }
      { q with party := { q.party with host := h₁, waiting := Function.update q.party.waiting n0 (some (o, f', c')) }, calls := q.calls + 1 } := by
  have hwq : ∀ c, c ≠ n0 → (Function.update q.party.waiting n0 (some (o, f', c'))) c = q.party.waiting c :=
    fun c hc => Function.update_of_ne hc _ _
  have hmem' : ∀ e ∈ assoc p.runs n0 r', e = (n0, r') ∨ (e ∈ p.runs ∧ e.1 ≠ n0) := fun e he => mem_assoc.1 he
  refine ⟨?mem, ?grants, ?runs, hpt.number, hpt.started, ?closed, ?cleared, nodup_assoc hpt.nodup n0 r', ?fresh, ?qcalls,
    ?traced, ?keyed, ?seeded, ?startedLe, ?owners, ?flights, ?joinRep⟩
  case mem =>
    exact partyTie_stored hpt.mem ⟨hs'.1, hs'.2.1, hs'.2.2⟩ hhost ⟨rfl, rfl⟩ ⟨by simp [hh1, hsound], rfl⟩ hseed hpt.mem.keygens
      ⟨rfl, rfl, rfl⟩ hfit0 hfiles hlack hcalled hlen hrec hval hros
  case grants =>
    obtain ⟨m, hm, hg⟩ := hpt.grants
    exact ⟨m, by show m ≤ p.calls + 1; omega, hdg ▸ hg⟩
  case runs =>
    intro c0 o0 f0 ch0 hc0
    change Function.update q.party.waiting n0 (some (o, f', c')) c0 = _ at hc0
    by_cases e : c0 = n0
    · subst e
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc0
      obtain ⟨rfl, rfl, rfl⟩ := hc0
      exact ⟨(c0, r'), mem_assoc.2 (Or.inl rfl), rfl, hown, hff, hCT⟩
    · rw [hwq c0 e] at hc0
      obtain ⟨rr, hrr, e1, e2, e3, e4⟩ := hpt.runs c0 o0 f0 ch0 hc0
      have hne : some rn.c ≠ some rr.2.c := fun hh => hone rr hrr (by rw [e1]; exact e) (Option.some_inj.mp hh)
      refine ⟨rr, mem_assoc.2 (Or.inr ⟨hrr, by rw [e1]; exact e⟩), e1, e2, e3, ?_⟩
      rw [hs'.1]
      exact rfs_chainTied_framed hF hN hsh hne e4
  case closed =>
    intro e he hwe
    change Function.update q.party.waiting n0 (some (o, f', c')) e.1 = _ at hwe
    rcases hmem' e he with rfl | ⟨he0, hne⟩
    · simp at hwe
    · rw [show (Function.update q.party.waiting n0 (some (o, f', c'))) e.1 = q.party.waiting e.1 from hwq _ hne] at hwe
      obtain ⟨hcl, hfar, hrd⟩ := hpt.closed e he0 hwe
      refine ⟨fun l hl => ?_, fun c1 o1 f1 ch1 hc1 => ?_, hrd⟩
      · have hl0 : os.1.1.links[e.2.c]? = some (os.1.1.links[e.2.c]'(hlt e he0)) := List.getElem?_eq_getElem _
        obtain ⟨hl1, -⟩ := hF.links e.2.c _ (fun hh => hone e he0 hne (Option.some_inj.mp hh)) hl0
        rw [hl1] at hl; obtain rfl := Option.some_inj.mp hl
        exact hcl _ hl0
      · change Function.update q.party.waiting n0 (some (o, f', c')) c1 = _ at hc1
        by_cases ec : c1 = n0
        · subst ec
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc1
          obtain ⟨rfl, -, -⟩ := hc1
          exact hfar c1 o f ch hw
        · rw [hwq c1 ec] at hc1; exact hfar c1 o1 f1 ch1 hc1
  case cleared => intro hs0; simp [hh1] at hs0
  case fresh =>
    intro e he
    rcases hmem' e he with rfl | ⟨he0, -⟩
    · exact hpt.fresh (n0, rn) hmem
    · exact hpt.fresh e he0
  case qcalls => show q.calls + 1 = p.calls + 1; rw [hpt.qcalls]
  case traced =>
    intro e he hwe
    change (Function.update q.party.waiting n0 (some (o, f', c')) e.1).isSome at hwe
    rcases hmem' e he with rfl | ⟨he0, hne⟩
    · simpa [hrc] using hτ
    · rw [show (Function.update q.party.waiting n0 (some (o, f', c'))) e.1 = q.party.waiting e.1 from hwq _ hne] at hwe
      obtain ⟨τ, hτ0, hTO⟩ := hpt.traced e he0 hwe
      refine ⟨τ, ?_, hTO⟩
      rw [hdtr e.2.c (fun hh => hone e he0 hne hh.symm)]; exact hτ0
  case keyed => rw [hdg]; exact hpt.keyed
  case startedLe => show p.started ≤ s'.links; rw [hslinks]; exact hpt.startedLe
  case owners =>
    intro e he
    rcases hmem' e he with rfl | ⟨he0, -⟩
    · obtain ⟨rr, hrr, e1, e2, -, -⟩ := hpt.runs n0 o f ch hw
      obtain rfl : rr = (n0, rn) := eq_of_fst_nodup hpt.nodup hrr hmem e1
      show r'.owner ≤ p.started
      rw [hown, ← e2]; exact hpt.owners (n0, rn) hmem
    · exact hpt.owners e he0
  case flights =>
    intro e he
    rcases mem_assoc.1 he with rfl | ⟨he0, -⟩
    · exact hflight
    · show e.2.round ≤ p.calls + 1; have := hpt.rounds e he0; omega
  case joinRep => rw [hdg]; exact hpt.joinRep
  case seeded =>
    refine ⟨?_, ?_⟩
    · show h₁.seed = os'.2.2.1 h
      rw [hF.seeds, hseed]; exact hpt.seeded.1
    · show h₁.hedge = p.hedge
      rw [hhedge]; exact hpt.seeded.2

theorem reply_wait_store (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    {m : Option Bytes} {k' : Got → Common.Prog Query Query.Ans (Except Halt (γ × Here G))} {l' : Line}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) = .wait m k' l')
    (hSt : (rn.heard (Tables.of k r d) cm pr).Stores) (hk0 : tL.slots = 0) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have hS := hfr.settles
  rw [he] at hS
  obtain ⟨h₁, hl1, hs1, hsd1, hfw1, ha1⟩ := hS
  have hQ := hfr.qstep
  rw [he] at hQ
  simp only [hl1, Option.getD_some] at hQ
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  have hn' : y.1 = q.number := ha.hlive.2.trans hpt.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
  have hmax : n < Aeneas.Std.Usize.max := hfr.hmax
  have hfit : PartyQ.Fits (D := DutyQ B W) (B := B) (.waiting m)
      { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none } :=
    reply_fits hfr.short hfr.noSpent hfr.at' hfr.meets1 hfr.good1 hQ
  have hcall := q_wait_call pq (X := Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hmax hQ hfit hs1
  unfold ReplyGoal
  rw [hcall]
  rw [if_pos hSt] at hfw1 ha1
  obtain ⟨e1, e2⟩ := Prod.mk.inj ha1
  obtain ⟨hnref, key0, share0, H0, hk0r, hk0T, hH0dg, hH0seat, hrh0, hh1eq⟩ := hfw1
  set rh := rn.heard (Tables.of k r d) cm pr with hrhdef
  have hfix : fix 64 rh.storedUnder = digOf rh.storedUnder := rfl
  have hf1 : h₁.files = update (w.disk h) (digOf rh.storedUnder) (some (storedAt (Tables.of k r d) dL key0 share0 H0).keyShare) := by
    rw [hh1eq, ← hfix]; rfl
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨rr, hrr, r1, r2, r3, -⟩ := hpt.runs y.2 o n ch hwq'
  obtain rfl : rr = (y.2, rn) := eq_of_fst_nodup hpt.nodup hrr hmem r1
  simp only at r2 r3
  have hk14 : rn.kind = 1 ∨ rn.kind = 4 := by
    have hk5 : rn.kind ≠ 5 := by
      intro h5; have := hSt.1; rw [show rh.kind = rn.kind from by simp [hrhdef, RunOf.heard, h5]] at this; omega
    obtain ⟨hk2, -⟩ := heard_heard (X := Tables.of k r d) (c := cm) (p := pr) hk5
    rw [← hk2]; exact hSt.1
  have hlen : rn.storedUnder.length = 64 := ha.ht.homes h p ha.hp (y.2, rn) hmem hk14
  have hhome : rh.storedUnder = rn.storedUnder := heard_home' rn _ cm pr
  have hlack : w.disk h (digOf rn.storedUnder) = none := by
    have hn0 := hnref
    unfold Host.Refuses at hn0
    simp only [not_or, Bool.not_eq_false] at hn0
    have hlk := hn0.1
    simp only [Host.lacks, Host.enter, Bool.and_eq_true, Option.isNone_iff_eq_none] at hlk
    rw [← hhome]; exact hlk.1
  have hFiled := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ha.ht.coreBare cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
  rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
    stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hFiled
  have hrhEq : ∀ key' share' (H' : Here G), (storedAt (Tables.of k r d) dL key' share' H').rh =
      (storedAt (Tables.of k r d) dL key0 share0 H0).rh :=
    have named (key' share') (H' : Here G) : (storedAt (Tables.of k r d) dL key' share' H').rh =
      List.ofFn ((Tables.of k r d).hashOf "cohort" [dL.committee]) := rfl
    fun _ _ _ => (named ..).trans (named ..).symm
  rcases hFiled with ⟨-, -, hfs⟩ | ⟨keyR, share, l, H, hl, hrecC, hrecW, hnh, hHs, hHk, hHdg, hw⟩
  · exfalso
    obtain ⟨h', hh', hfe⟩ := hfs l' (by simp [Next.line])
    rw [hl1] at hh'; obtain rfl := Option.some_inj.mp hh'
    have h0 := congrFun (hf1.symm.trans hfe) (digOf rh.storedUnder)
    simp only [update_self, Host.enter] at h0
    rw [hhome, hlack] at h0; cases h0
  simp only at hw
  rw [if_neg (by rw [hrhEq, hrh0]; exact hnref)] at hw
  obtain ⟨L, hL, hLh⟩ := hw
  simp only [Next.line, Option.mem_def, Option.some.injEq] at hL
  subst hL
  rw [hl1] at hLh
  have hrec1 : (storedAt (Tables.of k r d) dL keyR share H).keyShare = (storedAt (Tables.of k r d) dL key0 share0 H0).keyShare := by
    have h0 := congrFun (congrArg Host.files (Option.some_inj.mp hLh)) (fix 64 (storedAt (Tables.of k r d) dL key0 share0 H0).rh)
    rw [hh1eq] at h0
    simp only [update_self, hrhEq] at h0
    rw [hrh0] at h0
    simp only [update_self] at h0
    exact (Option.some_inj.mp h0).symm
  have hrdy := store_ready hG ha.ht ha.side.long hSt hfr.joined0 hfr.place hfr.writes hl hnh hHs hHk
  have hlaid : Laid G (G.committee H.l.party) dL.committee := hrdy.laid
  have hpoint : dL.point = G.point H.l.party := hrdy.point
  have hcalledLen : H.l.digest.length = 64 := by rw [hHdg]; exact List.length_ofFn
  have horigin : dL.origin = [] ∨ dL.origin.length = 64 := hrdy.origin
  have hkeys : ∀ i ∈ G.members (G.committee H.l.party), i ≠ H.l.party → (H.keys i).length = 64 := hrdy.keys
  obtain ⟨r0, hr0fit, hr0At, hr0called, hr0roster, hr0seat, hr0rho, hr0T, hr0origin, hr0share, hst0, hsv0⟩ :=
    exists_saved (X := Tables.of k r d) hG hk.2.1 keyR share (H := H) hlaid hpoint hcalledLen horigin hkeys
  have hbytes : (storedAt (Tables.of k r d) dL keyR share H).keyShare = r0.bytes (Tables.of k r d) := by rw [hst0]
  have hq1 : h₁.files = update (w.disk h) (digOf rn.storedUnder) (some (r0.bytes (Tables.of k r d))) := by
    rw [hf1, ← hrec1, hbytes, hhome]
  have hfitb : (r0.bytes (Tables.of k r d)).length < 2 ^ 64 := (Saved.bytes_length hr0fit).trans (by norm_num)
  have hWx : ∃ x ∈ t.st.committees, x.1 = G.committee rn.party ∧ x.2.1 = dL.committee ∧ x.2.2 = rn.storedUnder := hrdy.home
  have hWnew : newHome tL = some (G.committee rn.party) := hrdy.new
  have horigin0 : dL.origin = rn.origin := hrdy.originIs
  have hdr : (G.committee rh.party, rh.storedUnder) ∈ t.held.committees := by
    rw [hhome, (heard_kind (X := Tables.of k r d) (r := rn) cm pr).2.2]; exact hrdy.dutyCommittee
  have hRB := store_keyShare (key := key) ha hfr hSt hWx hWnew hk0r hk0T hH0dg hrecC hnh hHs hHdg hrec1 hr0fit hr0called
    hr0roster hr0seat hr0rho hr0T hr0share (h₁ := h₁) (hsd1.trans rfl) hq1
  have hcalled0 : r0.called = rh.transcript := hRB.called
  have hSF := store_partyFresh ha hns hSt hdr
  refine ⟨(take_store_fst w h _ _ _ hq1 hlack (ha.ht.fit h) hfitb).trans e1.symm, ?_⟩
  obtain ⟨τ, hτ, hTO⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
  have hτ' : t.held.traces[rn.c]? = some τ := hτ
  have hclt : rn.c < t.held.traces.length := by
    rcases Nat.lt_or_ge rn.c t.held.traces.length with hl' | hl'
    · exact hl'
    · rw [List.getElem?_eq_none hl'] at hτ'; cases hτ'
  set r' := (rn.heard (Tables.of k r d) cm pr).kept tL (m.getD []) with hr'
  obtain ⟨hc', hk', hfl', hown', hseat', hparts', -, -⟩ := kept_heard rn (Tables.of k r d) cm pr tL (m.getD []) hk0
  set e : KeptShare G := ⟨rh.party, rh.storedUnder, rh.transcript, h, rh.rho, rh.t, key⟩ with hedef
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, hm⟩ := hrp
  obtain ⟨hdisk, hlen', hother, hτ1⟩ := store_duty ha hfr (wait_sends hfr hk0 hs he hSt).1 (wait_sends hfr hk0 hs he hSt).2 hτ' hTO hSt
    hlack hrh0 hr0roster hcalled0 hRB.val.2.1 hRB.val.2.2 (hr0origin.trans horigin0)
  have hτn : ∃ τ' ∈ d'.traces[rn.c]?, TraceOf τ' r' := ⟨_, hτ1, traceOf_kept (Tables.of k r d) hTO cm pr tL (m.getD []) hk0 ((ha.side.packs h p ha.hp).1 (y.2, rn) (mem_of_lookup ha.hlk)).wire_one⟩
  have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ha.ht.apart
  have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ha.ht.runsIn
  obtain ⟨hA1, hN1, hF1⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr)
    ⟨List.ofFn u, 0⟩
  have hbelow : Beside.below (((({ t.st with stored := e :: t.st.stored } : St G).put h
      { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }), d', unfeed b') :
      Beside k N fin out last) = joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
        (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2)
        ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  have hcoreFresh : ∀ y0 ∈ t.state.stored, y0.1 = pp.H.l.party → y0.2.1 ≠ keyR :=
    fun y0 hy0 hy1 _ => hSF.2 y0 hy0 (hy1.trans hfr.place.2.1)
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame_store (zc := (pp.H.l.party, keyR, share))
    (yw := (pp.H.l.party, H.l.digest, keyR, l.keys)) ha.ht hbelow (by rw [hbelow]; exact hrecC) (by rw [hbelow]; exact hrecW)
    ⟨rfl, rfl⟩ hcoreFresh
  have hsh : ∀ tk j v, (t.below.hedged p.hedge (upTo 3 c)).1.2.2.2.share tk j = some v →
      (joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
        (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2)
        ⟨List.ofFn u, 0⟩).2.1).1.2.2.2.share tk j = some v := by
    intro tk j v hv; rw [← hbelow]; exact hshare tk j v hv
  obtain ⟨hlb, hl1', hl2'⟩ := ha.ht.linksOnce
  have hone : ∀ e ∈ p.runs, e.1 ≠ y.2 → rn.c ≠ e.2.c := by
    intro e he' hne hce
    have := (hl1' h p h p ha.hp ha.hp (y.2, rn) hmem e he' hce).2
    exact hne (by rw [← this])
  have hlt : ∀ e ∈ p.runs, e.2.c < (t.below.hedged p.hedge (upTo 3 c)).1.1.links.length := by
    intro e he'
    have h1 := (hlb h p ha.hp).1 e he'
    have hw := ha.ht.wire.links
    show e.2.c < t.wires.links.length
    rw [hw]; exact h1
  have hrdne : ∀ b rd, p.ready.lookup b = some rd → some rn.c ≠ some rd.c := fun b rd hb hce =>
    hl2' h p h p ha.hp ha.hp (y.2, rn) hmem b rd hb (Option.some_inj.mp hce)
  have hhedge : h₁.hedge = q.party.host.hedge := by
    have := next_hedge_gen (Tables.of k r d) (pp.prog (some (cm, pr, n))) q.party.host.hedge
      (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) (fun h0 hh0 => by
        simp only [stepLine, Option.some.injEq] at hh0; subst hh0; rfl)
    rw [he] at this
    exact this h₁ hl1
  have hgoodS : ∀ z ∈ pointsAsked (Tables.of k r d) (pp.prog (some (cm, pr, n)))
      (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)), Risky z → ¬ Bad (Tables.of k r d) z := by
    obtain ⟨m₀, l₀, hw⟩ := hfr.at'
    have hl0 : l₀.left = none := by
      have := upto_waits_left (Tables.of k r d) P.run (Line.start ch.tape none); rw [hw] at this; exact this
    have hp2 := chain_points (Tables.of k r d) P.run ch.tape m₀ pp.prog l₀ hw (some (cm, pr, n))
      (q.party.host.enter ⟨u, f, w.disk h, c⟩)
    rw [hl0] at hp2
    intro z hz hrz
    exact hfr.good1 z (by rw [hp2]; exact List.mem_append_right _ hz) hrz
  have hshort : 8 * cm.length + 64 ≤ Aeneas.Std.Usize.max ∧ 8 * pr.length + 64 ≤ Aeneas.Std.Usize.max ∧
      n ≤ Aeneas.Std.Usize.max := hfr.short1 cm pr n (by simp [Line.start])
  have hCT := chainTied_waits k (pq := pq) (rs' := ({ t.st with stored := e :: t.st.stored } : St G).committees) hfr.hR hfr.meets
    hfr.risky hfr.noSpent hfr.short hfr.stores hfr.listed
    (fun x hx => hx) hfr.tape hfr.viewOf hfr.writes hfr.at' (RoundPlanAll.k0 hk0 hfr.plan) hfr.place (h1 := q.party.host.enter ⟨u, f, w.disk h, c⟩) hs
    (fine_of_fineAll (hfr.place.1 ▸ hk0) hfr.fine)
    hfr.agree he hgoodS hshort hk0
  have hcalled : r0.called = e.called := hRB.called
  have hrecRead : diskKeyShare (Tables.of k r d) (h₁.ek (Tables.of k r d)) h₁.files e.committee e.called =
      some (r0.clear, r0.bytes (Tables.of k r d)) := hRB.recRead
  have hval : r0.clear.party = G.point e.party ∧ r0.clear.rho = e.rho ∧ r0.clear.t = e.t := hRB.val
  have hros : ∃ ρ, t.st.committeeBy e.committee = some (ρ, r0.clear.committee) := hRB.ros
  have hpt'' := procTied_replied_store (procTied_hedged hpt p.hedge (upTo 3 c)) hmem hwq' hF1 hN0 hsh
    hone hlt (hown'.trans r2) hc' hCT (by first | rw [kept_heard_wire rn (Tables.of k r d) cm pr tL (m.getD []) hk0, r3] | rw [hr', kept_heard_wire rn (Tables.of k r d) cm pr tL (m.getD []) hk0, r3])
    (s' := ({ t.st with stored := e :: t.st.stored } : St G).put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' })
    ⟨rfl, rfl, rfl⟩ hs hs1 (hsd1.trans rfl) hhedge
    (by show h₁.files = update q.party.host.files (digOf rh.storedUnder) _; rw [hfiles, hhome]; exact hq1) rfl hr0fit
    (by show q.party.host.files (digOf rh.storedUnder) = none; rw [hfiles, hhome]; exact hlack) hcalled
    (by show rh.storedUnder.length = 64; rw [hhome]; exact hlen) hrecRead hval hros rfl
    (by have h1 := hpt.rounds (y.2, rn) hmem; have h2 : r'.round = rn.round + 1 := hfl'; simp only at h1; omega)
    d3 hother hτn
  have hready'' := readyTied_replied hF1 hN0 (readyTied_hedged (ha.ht.ready h q p ha.hwq ha.hp) p.hedge (upTo 3 c))
    (p' := { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' })
    (q' := { q with party := { q.party with host := h₁, waiting := Function.update q.party.waiting y.2 (some (o, n + 1, { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none })) }, calls := q.calls + 1 })
    rfl rfl rfl (fun b rd hb => hother rd.c (fun hh => hrdne b rd hb (by rw [hh]))) hrdne
  have happ'' := approvedTied_replied (hist' := hist ++ pts) (ha.ht.approvals h q p ha.hwq ha.hp)
    (fun z hz => List.mem_append_left _ hz) d4
    hpt.nodup hwq' hmem (r' := r') (f' := n + 1)
    (c' := { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none })
    (h₁ := h₁) hk' (fun hk5 => by
      simp only [hr', RunOf.kept, RunOf.heard, if_pos hk5]
      split_ifs with hS5 <;> first | exact ⟨rfl, rfl⟩ | (exfalso; rcases hS5.1 with e | e <;> omega))
  have hgoodH : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
    intro z hz hb
    rcases List.mem_append.1 hz with hz | hz
    · exact ha.ht.good z hz hb
    · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  have hU := store_unmet (e := e) (r0 := r0.clear) (zc := (pp.H.l.party, keyR, share)) ha.ht ha.names hfw
    (fun c0 => hstop ⟨rfl, .inr (.inr c0)⟩) (store_partyHost ha) (store_fresh ha hns hSt) hdr hRB.committee.1 hdisk
    (hfr.place.2.1.trans (heard_stores hSt).2.1.symm)
  have hsf : StoreAdds k (Tables.of k r d) t w h e (r0.bytes (Tables.of k r d)) r0.clear (pp.H.l.party, keyR, share)
      (pp.H.l.party, H.l.digest, keyR, l.keys) (hist ++ pts) := {
    host := rfl
    partyHost := store_partyHost ha
    honest := store_honest ha
    key := store_key hfw ha.hfl hSt (by rw [e2]; rfl)
    fresh := store_fresh ha hns hSt
    lack := by show w.disk h (digOf rh.storedUnder) = none; rw [hhome]; exact hlack
    len := by show rh.storedUnder.length = 64; rw [hhome]; exact hlen
    fit := hfitb
    saved := hRB.saved
    bytesOf := ⟨Saved.clear_fits hr0fit, Saved.clear_bytes hr0fit⟩
    read := hRB.read
    pt := hval.1
    committeeBy := hros
    committee := hRB.committee
    rhoT := ⟨hval.2.1, hval.2.2⟩
    wireRec := hRB.wireRec
    coreRec := ⟨rfl, rfl, hRB.coreRec⟩
    pairs := fun i hi ne => hrdy.pairs r0 hr0fit hr0At i hi (hfr.place.2.1 ▸ ne)
    kh := ha.hwpass.1
    dutyCommittee := hdr
    reportSame := hU.1
    recSame := hU.2.1
    partyFresh := hSF.1
    coreFresh := fun y0 hy0 hy1 _ => hSF.2 y0 hy0 (hy1.trans hfr.place.2.1)
    keySeen := store_keySeen hfw ha.hfl hSt hist }
  have hruns' := store_made_reshared ha hfr hk14 hrecC hstate.2.2.1 (r0 := r0.clear) hr0roster (hr0origin.trans horigin0)
    ⟨hRB.val.2.1, hRB.val.2.2⟩
  rw [e2, show ((t.st.put h { p with calls := p.calls + 1 }).storing h rh key) =
    (({ t.st with stored := e :: t.st.stored } : St G).put h { p with calls := p.calls + 1 }) from rfl, put_put]
  exact tied_reply_store (ht' := rfl) (ht := ha.ht) (hh := fun z hz => List.mem_append_left _ hz) (hgood := hgoodH)
    (hq := ha.hwq) (hp := ha.hp) (hf := by show h₁.files = _; rw [hq1]; show _ = update (w.disk h) (digOf rh.storedUnder) _; rw [hhome]) (hro := by rfl)
    (hkg := ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩)
    (htk := takes_call _ q pq _ _ (ha.ht.takes h q ha.hwq) _ hcall)
    (hbd := by have hb := bounded_call pq _ _ _ q (ha.ht.bounded h q ha.hwq) _ hcall; exact hb) (hstarted := by rfl)
    (hab := by rfl) (hcalls := by rfl) (hnum := by rfl) (happr := fun x hx => hx)
    (hruns := fun e0 he' => by
      rcases mem_assoc.1 he' with rfl | ⟨he0, hne⟩
      · refine Or.inr ⟨hc', ?_, ?_, fun hk14' => ?_, fun e' he'' hce => ?_⟩
        · rw [hseat']; exact (ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem
        · rw [hseat']; exact (ha.ht.honestParties h p ha.hp).1 (y.2, rn) hmem
        · rw [kept_heard_home]; exact hlen
        · rcases mem_assoc.1 he'' with rfl | ⟨he1, hne1⟩
          · rfl
          · exact absurd hce.symm (hone e' he1 hne1)
      · exact Or.inl he0)
    (hrd := fun b rd hb => hb) (hlc := ⟨(y.2, rn), hmem, rfl⟩) (hmv := by rfl) (hbelow := hbelow)
    (hshare := hshare) (hstate := hstate) (hmet := hmet) (hwl := hwl) (hwrecs := hwrecs) (hbt := hbt)
    (hd := ⟨d1, d2, d3, d4, hdisk, d5, d6, d7⟩) (hlen := hlen') (hother := hother)
    (hpt := by rw [hbelow]; exact hpt'') (hready := by rw [hbelow]; exact hready'') (happ := happ'')
    (hz := fun y v hv => by cases hv) (hzr := Or.inl fun rb hb => by cases hb)
    (hnamed := fun e0 hem hce _ => by
      have hnm : H.l.digest = rh.transcript := hr0called.symm.trans hcalled0
      have hkr := kept_report (X := Tables.of k r d) tL (m.getD []) (r0 := r0.clear) hSt hRB.committee.1 hcalled0 hRB.val.2.1
        hRB.val.2.2 (hr0origin.trans horigin0)
      have hdiskm : (rn.party, r'.report) ∈ d'.disk := by
        rw [hdisk, ← hkr, (heard_stores hSt).2.1]; exact List.mem_cons_self
      rw [hbelow]
      exact store_named ha hwq' hfr he rfl hrecC hrecW hnm hdiskm hk0 e0 hem hce)
    (hwait := fun e0 he he0 hwt => by
      by_cases e1 : e0.1 = y.2
      · rw [e1, hwq']; rfl
      · simpa [Function.update_of_ne e1] using hwt)
    (hx := fun L e0 he' => by simp only [Ledger.step, he'])
    (hsf := hsf) (hstep := ⟨cm, pr, n, rfl⟩) (hy0 := by have h0 := store_started ha hwq'; exact h0)
    (hmade := hruns'.1) (hhanded := hruns'.2)

theorem reply_wait (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    {m : Option Bytes} {k' : Got → Common.Prog Query Query.Ans (Except Halt (γ × Here G))} {l' : Line}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) = .wait m k' l')
    (hk0 : tL.slots = 0) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  by_cases hSt0 : (rn.heard (Tables.of k r d) cm pr).Stores
  · exact reply_wait_store k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he hSt0 hk0
  have hS := hfr.settles
  rw [he] at hS
  obtain ⟨h₁, hl1, hs1, hsd1, hfw1, ha1⟩ := hS
  have hQ := hfr.qstep
  rw [he] at hQ
  simp only [hl1, Option.getD_some] at hQ
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  have hn' : y.1 = q.number := ha.hlive.2.trans hpt.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
  have hmax : n < Aeneas.Std.Usize.max := hfr.hmax
  have hfit : PartyQ.Fits (D := DutyQ B W) (B := B) (.waiting m)
      { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none } :=
    reply_fits hfr.short hfr.noSpent hfr.at' hfr.meets1 hfr.good1 hQ
  have hcall := q_wait_call pq (X := Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hmax hQ hfit hs1
  unfold ReplyGoal
  rw [hcall]
  by_cases hSt : (rn.heard (Tables.of k r d) cm pr).Stores
  · exact absurd hSt hSt0
  rw [if_neg hSt] at hfw1 ha1
  obtain ⟨e1, e2⟩ := Prod.mk.inj ha1
  have hf1 : h₁.files = w.disk h := hfw1
  refine ⟨(take_keep_fst w h _ _ _ hf1 (ha.ht.fit h)).trans e1.symm, ?_⟩
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨rr, hrr, r1, r2, r3, -⟩ := hpt.runs y.2 o n ch hwq'
  obtain rfl : rr = (y.2, rn) := eq_of_fst_nodup hpt.nodup hrr hmem r1
  simp only at r2 r3
  obtain ⟨τ, hτ, hTO⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
  have hτ' : t.held.traces[rn.c]? = some τ := hτ
  have hclt : rn.c < t.held.traces.length := by
    rcases Nat.lt_or_ge rn.c t.held.traces.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at hτ'; cases hτ'
  set r' := (rn.heard (Tables.of k r d) cm pr).kept tL (m.getD []) with hr'
  obtain ⟨hc', hk', hfl', hown', hseat', hparts', -, -⟩ := kept_heard rn (Tables.of k r d) cm pr tL (m.getD []) hk0
  have hg1 : (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some (m.getD []) := by
    have := hfr.agree; rw [he] at this; exact this.1
  have hnotSt : ¬ τ.Stores := by
    rintro ⟨hj, hnn⟩
    apply hSt
    obtain ⟨-, -, h5, hnot5, -, -⟩ := hTO
    by_cases hk5 : rn.kind = 5
    · rw [h5 hk5] at hj; exact absurd hj (by decide)
    obtain ⟨-, hn1, -, hmk, hjn⟩ := hnot5 hk5
    have hk14 : rn.kind = 1 ∨ rn.kind = 4 := hjn.1 hj
    change τ.makes = decide (rn.kind = 1) at hmk
    change τ.n + 1 = rn.wire at hn1
    rw [reply_wire_k14 hk14] at hn1
    have hh := heard_heard (X := Tables.of k r d) (c := cm) (p := pr) hk5
    obtain ⟨hk2, -, hf2, -, -⟩ := hh
    refine ⟨by rw [hk2]; exact hk14, ?_⟩
    rw [hk2, hf2, ← hn1, hnn]
    unfold storesAt
    rcases hk14 with e | e <;> simp [hmk, e]
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, hm⟩ := hrp
  simp only [hτ'] at hm
  rw [if_neg (by simp [hTO.1]), if_neg (fun hh => hnotSt hh.1)] at hm
  obtain ⟨htr, q0, y0, l2', hlow, hcase⟩ := hm
  have hdisk : d'.disk = t.held.disk := by
    rcases y0 with _ | mm
    · rw [hg1] at hcase; exact absurd hcase.1 (by simp)
    · obtain ⟨-, -, hdk⟩ := hcase
      rw [hdk, if_neg (fun hh => hnotSt hh.1)]
  have hlen : d'.traces.length = t.held.traces.length := by rw [htr, List.length_set]
  have hother : ∀ c', c' ≠ rn.c → d'.traces[c']? = t.held.traces[c']? := by
    intro c' hne; rw [htr, List.getElem?_set_ne (Ne.symm hne)]
  have hτn : ∃ τ' ∈ d'.traces[rn.c]?, TraceOf τ' r' := by
    refine ⟨_, ?_, traceOf_kept (Tables.of k r d) hTO cm pr tL (m.getD []) hk0 ((ha.side.packs h p ha.hp).1 (y.2, rn) (mem_of_lookup ha.hlk)).wire_one⟩
    rw [htr, List.getElem?_set_self hclt]; rfl
  have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ha.ht.apart
  have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ha.ht.runsIn
  obtain ⟨hA1, hN1, hF1⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr)
    ⟨List.ofFn u, 0⟩
  have hbelow : Beside.below (((t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }), d', unfeed b') :
      Beside k N fin out last) = joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
        (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2)
        ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  have hFiled := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ha.ht.coreBare cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
  rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
    stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hFiled
  have hnor : (Beside.below (((t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }), d', unfeed b') :
      Beside k N fin out last)).1.2.2.2.stored = t.below.1.2.2.2.stored ∧
      (Beside.below (((t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }), d', unfeed b') :
      Beside k N fin out last)).1.1.stored = t.below.1.1.stored := by
    rw [hbelow]
    rcases hFiled with ⟨hr1, hr2, -⟩ | ⟨key, share, l, H, -, -, -, -, -, -, -, hw⟩
    · exact ⟨hr1, hr2⟩
    · exfalso
      simp only at hw
      split_ifs at hw with hrf
      · obtain ⟨L, hL⟩ := hw; cases hL
      · obtain ⟨L, hL, hLh⟩ := hw
        simp only [Next.line, Option.mem_def, Option.some.injEq] at hL
        subst hL
        rw [hl1] at hLh
        obtain rfl := Option.some_inj.mp hLh
        have hfe := congrFun hf1.symm (fix 64 (storedAt (Tables.of k r d) dL key share H).rh)
        simp only [Function.update_self] at hfe
        unfold Host.Refuses at hrf
        simp only [not_or, Bool.not_eq_false] at hrf
        have hlk := hrf.1
        simp only [Host.lacks, Host.enter, Bool.and_eq_true, Option.isNone_iff_eq_none] at hlk
        rw [hlk.1] at hfe
        cases hfe
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame ha.ht hbelow hnor
  obtain ⟨hlb, hl1', hl2'⟩ := ha.ht.linksOnce
  have hone : ∀ e ∈ p.runs, e.1 ≠ y.2 → rn.c ≠ e.2.c := by
    intro e he' hne hce
    have := (hl1' h p h p ha.hp ha.hp (y.2, rn) hmem e he' hce).2
    exact hne (by rw [← this])
  have hlt : ∀ e ∈ p.runs, e.2.c < (t.below.hedged p.hedge (upTo 3 c)).1.1.links.length := by
    intro e he'
    have h1 := (hlb h p ha.hp).1 e he'
    have hw := ha.ht.wire.links
    show e.2.c < t.wires.links.length
    rw [hw]; exact h1
  have hrdne : ∀ b rd, p.ready.lookup b = some rd → some rn.c ≠ some rd.c := fun b rd hb hce =>
    hl2' h p h p ha.hp ha.hp (y.2, rn) hmem b rd hb (Option.some_inj.mp hce)
  have hhedge : h₁.hedge = q.party.host.hedge := by
    have := next_hedge_gen (Tables.of k r d) (pp.prog (some (cm, pr, n))) q.party.host.hedge
      (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) (fun h0 hh0 => by
        simp only [stepLine, Line.start, Option.some.injEq] at hh0; subst hh0; rfl)
    rw [he] at this
    exact this h₁ hl1
  have hgoodS : ∀ z ∈ pointsAsked (Tables.of k r d) (pp.prog (some (cm, pr, n)))
      (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)), Risky z → ¬ Bad (Tables.of k r d) z := by
    obtain ⟨m₀, l₀, hw⟩ := hfr.at'
    have hl0 : l₀.left = none := by
      have := upto_waits_left (Tables.of k r d) P.run (Line.start ch.tape none); rw [hw] at this; exact this
    have hp2 := chain_points (Tables.of k r d) P.run ch.tape m₀ pp.prog l₀ hw (some (cm, pr, n))
      (q.party.host.enter ⟨u, f, w.disk h, c⟩)
    rw [hl0] at hp2
    intro z hz hrz
    exact hfr.good1 z (by rw [hp2]; exact List.mem_append_right _ hz) hrz
  have hshort : 8 * cm.length + 64 ≤ Aeneas.Std.Usize.max ∧ 8 * pr.length + 64 ≤ Aeneas.Std.Usize.max ∧
      n ≤ Aeneas.Std.Usize.max := hfr.short1 cm pr n (by simp [Line.start])
  have hCT := chainTied_waits k (pq := pq) (rs' := t.st.committees) hfr.hR hfr.meets hfr.risky hfr.noSpent hfr.short hfr.stores hfr.listed
    (fun x hx => hx) hfr.tape hfr.viewOf hfr.writes hfr.at' (RoundPlanAll.k0 hk0 hfr.plan) hfr.place (h1 := q.party.host.enter ⟨u, f, w.disk h, c⟩) hs
    (fine_of_fineAll (hfr.place.1 ▸ hk0) hfr.fine)
    hfr.agree he hgoodS hshort hk0
  have hpt'' := procTied_replied (procTied_hedged hpt p.hedge (upTo 3 c)) hmem hwq' hF1 hN0 (by rw [← hbelow]; exact hnor.1)
    hone hlt (hown'.trans r2) hc' hCT (by first | rw [kept_heard_wire rn (Tables.of k r d) cm pr tL (m.getD []) hk0, r3] | rw [hr', kept_heard_wire rn (Tables.of k r d) cm pr tL (m.getD []) hk0, r3])
    (s' := t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }) ⟨rfl, rfl, rfl⟩ hs hs1
    (hsd1.trans rfl) hhedge (hf1.trans hfiles.symm) rfl (by have h1 := hpt.rounds (y.2, rn) hmem; have h2 : r'.round = rn.round + 1 := hfl'; simp only at h1; omega)
    d3 hother hτn
  have hready'' := readyTied_replied hF1 hN0 (readyTied_hedged (ha.ht.ready h q p ha.hwq ha.hp) p.hedge (upTo 3 c))
    (p' := { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' })
    (q' := { q with party := { q.party with host := h₁, waiting := Function.update q.party.waiting y.2 (some (o, n + 1, { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none })) }, calls := q.calls + 1 })
    rfl rfl rfl (fun b rd hb => hother rd.c (fun hh => hrdne b rd hb (by rw [hh]))) hrdne
  have happ'' := approvedTied_replied (hist' := hist ++ pts) (ha.ht.approvals h q p ha.hwq ha.hp)
    (fun z hz => List.mem_append_left _ hz) d4
    hpt.nodup hwq' hmem (r' := r') (f' := n + 1)
    (c' := { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none })
    (h₁ := h₁) hk' (fun hk5 => by
      simp only [hr', RunOf.kept, RunOf.heard, if_pos hk5]
      split_ifs with hS5 <;> first | exact ⟨rfl, rfl⟩ | (exfalso; rcases hS5.1 with e | e <;> omega))
  have hgoodH : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
    intro z hz hb
    rcases List.mem_append.1 hz with hz | hz
    · exact ha.ht.good z hz hb
    · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  rw [e2, put_put]
  exact tied_reply (ht' := rfl) (ht := ha.ht) (hh := fun z hz => List.mem_append_left _ hz) (hgood := hgoodH)
    (hq := ha.hwq) (hp := ha.hp) (hf := hf1) (hro := by rfl) (hkg := ⟨by show q.keyGens ≤ m0 + 1; omega,
      by show q.party.keyGens ≤ m0 + 1; omega⟩) (htk := takes_call _ q pq _ _ (ha.ht.takes h q ha.hwq) _ hcall)
    (hbd := by have hb := bounded_call pq _ _ _ q (ha.ht.bounded h q ha.hwq) _ hcall; exact hb) (hstarted := by rfl)
    (hab := by rfl) (hcalls := by rfl) (hnum := by rfl) (happr := fun x hx => hx)
    (hruns := fun e he' => by
      rcases mem_assoc.1 he' with rfl | ⟨he0, hne⟩
      · refine Or.inr ⟨hc', ?_, ?_, fun hk14 => ?_, fun e' he'' hce => ?_⟩
        · rw [hseat']; exact (ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem
        · rw [hseat']; exact (ha.ht.honestParties h p ha.hp).1 (y.2, rn) hmem
        · rw [kept_heard_home]; exact ha.ht.homes h p ha.hp (y.2, rn) hmem (by rw [← hk']; exact hk14)
        · rcases mem_assoc.1 he'' with rfl | ⟨he1, hne1⟩
          · rfl
          · exact absurd hce.symm (hone e' he1 hne1)
      · exact Or.inl he0)
    (hrd := fun b rd hb => hb) (hlc := ⟨(y.2, rn), hmem, rfl⟩) (hmv := by rfl) (hbelow := hbelow)
    (hshare := hshare) (hstate := hstate) (hmet := hmet) (hwl := hwl) (hwrecs := hwrecs) (hbt := hbt)
    (hd := ⟨d1, d2, d3, d4, hdisk, d5, d6, d7⟩) (hlen := hlen) (hother := hother)
    (hpt := by rw [hbelow]; exact hpt'') (hready := by rw [hbelow]; exact hready'') (happ := happ'')
    (hz := fun y v hv => by cases hv) (hzr := Or.inl fun rb hb => by cases hb)
    (hnamed := fun e hem hce hwt => by
      rcases mem_assoc.1 hem with rfl | ⟨he0, hne⟩
      · obtain ⟨l, hl, hSame, -⟩ := hfr.joined0.link
        have hA := hfr.agree
        rw [he] at hA
        obtain ⟨-, p'', -, hJ', -⟩ := hA
        obtain ⟨l'', hl'', -, hop⟩ := hJ'.link
        refine runNamed_kept (X := Tables.of k r d)
          (ha.ht.named h q p ha.hwq ha.hp (y.2, rn) hmem (by simp [hwq'])) cm pr (m.getD []) tL hl ?_ ?_ ?_
        · intro l' hl'
          rw [hbelow] at hl'
          have e3 : l' = l'' := Option.some_inj.mp (hl'.symm.trans hl'')
          subst e3
          rw [((fine_of_fineAll (hfr.place.1 ▸ hk0) hfr.fine).2 l' hl'' hop).1, hSame.t]
        · intro y0 hy0
          have := hnor.2
          rw [this]; exact hy0
        · intro hs1
          have hs0 : rn.Stores := hs1
          exfalso; apply hSt
          have hk5 : rn.kind ≠ 5 := by rcases hs0.1 with e0 | e0 <;> omega
          obtain ⟨hk2, -, hf2, -, -⟩ := heard_heard (X := Tables.of k r d) (c := cm) (p := pr) hk5
          exact ⟨by rw [hk2]; exact hs0.1, by rw [hk2, hf2]; exact hs0.2⟩
      · exact absurd hce (hone e he0 hne).symm)
    (hwait := fun e he he0 hwt => by
      by_cases e1 : e.1 = y.2
      · rw [e1, hwq']; rfl
      · simpa [Function.update_of_ne e1] using hwt)
    (hx := fun L e he' => by simp only [Ledger.step, he'])
end Refine.MoulinMajorityFull
