import Refine.SeedEngineFirm.Statement.Claiming
import Refine.SeedEngineFirm.Proof.Dispute.Rings
import Refine.SeedEngineFirm.Proof.Dispute.Facts
import Refine.SeedEngineFirm.Proof.Dispute.Lists
import Refine.SeedEngineFirm.Proof.Party.Sums
import Refine.SeedEngineFirm.Proof.Party.Kits
import Refine.SeedEngineFirm.Proof.Slots.Steps
/-! # What a party makes at the first question on a test -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute hiding Next
open SeedEngineFirm.Proof (Below)
open Common (Bytes)
variable {R T : Type} [CommRing R] {d : Dying} {r : run.Run} {aes : Cipher}

theorem sent_bytes (h : Acts r d.x) (n : Usize) : run.firm.Run.sent r n ⦃ s => bytes s.val = d.x.sent.getD n.val [] ⦄ := by
  obtain ⟨⟨s, e, S⟩, -⟩ := h.firm
  have l : s.sent.val.length = d.x.sent.length := by rw [← S.logs.2.1]; simp
  simp only [run.firm.Run.sent, Proof.state_eq e, bind_tc_ok]
  split
  · next c =>
    step as ⟨v, ev⟩
    rw [← S.logs.2.1, List.getD_eq_getElem _ _ (by simpa using c)]; simp [ev]
  · next c => exact spec_mono (Batch.Proof.empty_spec _) fun y e => by rw [e, List.getD_eq_default _ _ (by scalar_tac)]; rfl
theorem there_spec (l : Slice store.Data) : firm.dispute.all_there l ⦃ b => (b = true ↔ ∀ a ∈ l.val, a ≠ .None) ⦄ := by
  unfold firm.dispute.all_there firm.dispute.all_there_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ ∀ a ∈ l.val.take k, a ≠ .None) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e hb
    have hk : k.val < l.val.length := by simpa using hk
    simp only [firm.dispute.all_there_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    rw [List.take_succ_eq_append_getElem hk, List.forall_mem_append, ← hb, ← ea]
    cases a <;> simp
  · intro it it' b e hb
    simp only [firm.dispute.all_there_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hb⟩
theorem searched_spec (W : Words64) (h : Acts r d.x) : run.dead.Run.searched r d.k ⦃ b => (b = true ↔ d.Searched) ⦄ := by
  have a : r.dead.isSome = d.x.asked.isSome := by rw [← h.firm.2]; simp
  unfold run.dead.Run.searched Dying.Searched
  simp only [core.option.Option.is_some, a, Proof.phase_eq h, Proof.phaseEq_eq, bind_tc_ok]
  split
  swap; · exact (spec_ok _).2 (by simp [*])
  split
  swap; · next c => exact (spec_ok _).2 (by simp at c; simp [c])
  refine spec_bind (Proof.fits_spec W h.remains d.k) fun b hb => ?_
  split
  swap; · next c => exact (spec_ok _).2 (by simp [← hb, c])
  refine spec_bind (rounds_spec _) fun n en => spec_bind (sent_bytes h n) fun s es => ?_
  rw [en, h.fixed.1] at es
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  have e0 : d.x.sent.getD (rounds d.x.plan) [] = [] ↔ s.val = [] := by rw [← es]; simp [bytes]
  rw [ne_eq, e0]
  split
  · next c => exact (spec_ok _).2 (by simp_all)
  refine spec_mono (there_spec _) fun y hy => ?_
  have sh := h.store.publics
  have : (∀ a ∈ r.store.publics.val, a ≠ .None) ↔ ∀ u < d.x.plan.publics.val.length, (d.x.mem.publics u).There := by
    rw [List.forall_mem_iff_forall_getElem, ← sh.1]
    exact forall₂_congr fun u hu => (sh.2 u hu).there
  rw [hy, deref_val, this]; simp_all

/-- The keys fit, the last message was sent and all public vectors are there. -/
def Dying.Sent (d : Dying) : Prop := d.x.On d.k ∧ d.x.sent.getD (rounds d.x.plan) [] ≠ [] ∧
  ∀ u < d.x.plan.publics.val.length, (d.x.mem.publics u).There
theorem Dying.Searched.sent (h : d.Searched) : d.Sent := h.2.2
theorem Dying.Sent.shown (h : d.Sent) (ok : d.Ok) : Shown d.b := by
  unfold Shown; rw [ok.seen.1, ok.seen.2.1]; exact h.2.2
theorem Dying.Sent.facts (h : d.Sent) (ok : d.Ok) : Facts d.b d.views.val.length := ok.rules.1.facts (h.shown ok)
/-- The same party with another count of questions. -/
def Dying.ask (d : Dying) (a : Option ℕ) : Dying := { d with x := { d.x with asked := a } }
theorem Dying.Ok.ask (h : d.Ok) (a) : (d.ask a).Ok := ⟨h.seen, h.keys, h.rules, h.link⟩
theorem own_ask (C : Dead R T) (a y i) : ownIn C aes (d.ask a) y i = ownIn C aes d y i := rfl
theorem works_ask (C : Dead R T) (a w) : Works C aes (d.ask a) w = Works C aes d w := rfl
theorem passes_ask (C : Dead R T) (a) : Passes C (d.ask a) = Passes C d := rfl
theorem acts_ask (h : Acts r d.x) (o : Option run.dead.Dead) : Acts { r with dead := o } (d.ask (o.map (·.asked.val))).x :=
  ⟨h.fixed, h.view, h.store, h.link, h.waiting, h.tables, h.panels, h.bounds, h.unused, h.names, h.seals,
    ⟨let ⟨s, e, S⟩ := h.firm.1; ⟨s, e, S.fixed, S.logs, S.tally, S.works⟩, rfl⟩, h.crew, h.logs, h.joining⟩

/-- The view of the code. -/
def seenBy (r : run.Run) (d : Dying) : sums.View := ⟨r.plan, r.store, r.rid, d.views, r.without⟩
theorem view_eq (h : Acts r d.x) (ok : d.Ok) : run.dead.Run.view r = .ok (seenBy r d) := by
  obtain ⟨⟨s, e, S⟩, -⟩ := h.firm
  have : s.views.deref = d.views := by
    rw [Slice.eq_iff, deref_val]
    exact List.map_injective_iff.2 (fun a b e => Aeneas.Std.Array.ext _ _ (by simpa [bytes_inj] using e)) (S.logs.1.trans ok.seen.2.2.2.1.symm)
  simp only [run.dead.Run.view, run.firm.Run.views, Proof.state_eq e, bind_tc_ok, this, seenBy]
theorem plan_eq (h : Acts r d.x) (ok : d.Ok) : r.plan = d.b.P := h.fixed.1.trans ok.seen.1.symm
theorem stands (h : Acts r d.x) (ok : d.Ok) : Stands d.b.P r.store d.b.x := by rw [ok.seen.1, ok.seen.2.1]; exact h.store
theorem sees (h : Acts r d.x) (ok : d.Ok) : Sees (seenBy r d) d.b :=
  ⟨plan_eq h ok, h.fixed.2.2.2.1.trans ok.seen.2.2.1.symm, fun k hk => (ok.seen.2.2.2.2 k hk).symm, (stands h ok).publics⟩
theorem stored (h : Acts r d.x) (ok : d.Ok) : Stored r.store d.b := ⟨stands h ok, fun w hw => by
  have := ok.rules.2 w hw
  cases e : maskOf d.b.P w with
  | none => exact .inl (by simpa [e] using this)
  | some a => exact .inr ⟨a, rfl, by simpa [e] using this⟩⟩
theorem tally_one (ok : d.Ok) : (tallies d.b.P).length = 1 := by
  obtain ⟨c, e, -⟩ := (ok.rules.1.plan.1.batch ok.rules.1.plan.2.1).tally
  simp [e]
theorem worded_nil {P : Plan} (h : P.run = false) (n : ℕ) : worded P n = [] := by
  have : ∀ l ∈ loads P n, l.word = none := by
    unfold loads
    generalize List.filter _ _ = q
    have base : ∀ l ∈ bundles P n, l.word = none := fun l m => by
      obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 m
      simp [h]
    generalize bundles P n = b at base
    induction q generalizing b with
    | nil => exact base
    | cons p q ih =>
      refine ih _ fun l m => (List.mem_append.1 m).elim (base l) fun m => ?_
      rw [List.eq_of_mem_singleton m, single]
      simp only [h, Bool.false_eq_true, if_false]
      split
      · rfl
      · split <;> rfl
  unfold worded
  split
  · rfl
  · rw [List.filter_eq_nil_iff.2 fun l m => by simp [this l m]]; rfl

/-- One ring, with the claims that a party needs in it. -/
structure InRing [Ext] (D : ℕ → Dead R T) (I : field.Whole T) (P : Plan) : Prop where
  laws : Laws (D (deg P)) P I
  answers : AnswersOn D I
  replays : Slots.ReplaysOn (D (deg P)).toField P I.checkBigInst
  read : ∀ n a v, IsVec (deg P) 1 (widened (D (deg P)).whole) n a v → v.There → (D (deg P)).Holds a ((D (deg P)).values v) ∧
    ((D (deg P)).values v).length = n
  none : (D (deg P)).values .none = []
variable [X : Ext] {D : ℕ → Dead R T} {I : field.Whole T}

theorem word_spec (B : Below) (W : Words64) (A : Aes X aes) (h : Acts r d.x) (ok : d.Ok) (s : d.Sent) (G : InRing D I d.b.P) (i : Usize)
    (hi : i.val < (ringsOf d.b.P 0).length) (e : (ringsOf d.b.P 0)[i.val]! = (D (deg d.b.P)).whole) :
    run.dead.Run.word I r d.k i ⦃ w => (D (deg d.b.P)).Is w (wordIn (D (deg d.b.P)) aes d i.val) ⦄ := by
  have L := G.laws
  have F := ok.rules.1.plan.1
  have hP := F.terms
  have rv := (s.facts ok).plan.2.2.2.1
  have r0 : rounds d.b.P ≠ 0 := fun z => by simp [revealIn, z] at rv
  have cm : committed d.b.P (rounds d.b.P - 1) = ringsOf d.b.P 0 := by
    rw [revealIn, if_neg r0] at rv; rw [committed, rv]; rfl
  have lg : rounds d.x.plan < d.x.sent.length := by
    by_contra c; exact s.2.1 (List.getD_eq_default _ _ (not_lt.1 c))
  have := h.logs.2.2.2.2.1
  have wn := worded_nil ok.rules.1.plan.2.1 (rounds d.b.P - 1)
  have m := Proof.me_lt (ok.seen.1 ▸ F.toFramed) h.remains
  unfold run.dead.Run.word
  rw [plan_eq h ok]
  refine spec_bind (rounds_spec _) fun n en => spec_bind (Usize.sub_spec (by simp; omega)) fun n1 e1 => ?_
  have e1 : n1.val = rounds d.b.P - 1 := by simp at e1; omega
  refine spec_bind (Proof.words_spec B W A (ok.seen.1 ▸ F) h ok.keys.1 s.1 n1 (by rw [← ok.seen.1]; omega) (by rw [← ok.seen.1] at lg; omega)
    (by rw [← ok.seen.1, e1, wn]; simp)) fun ws hw => ?_
  rw [← ok.seen.1, e1] at hw
  obtain ⟨l1, -, -, h4⟩ := hw
  obtain ⟨v1, v2⟩ := h4 i.val (cm ▸ hi)
  simp only [wn, cm, List.length_nil, zero_add, e] at v1 v2
  have lw : i.val < ws.val.length := by rw [l1, asks, wn, cm]; simpa using hi
  simp only [L.rings.1, bind_tc_ok]
  refine spec_bind (L.base hP _ rfl) fun base hb => ?_
  have S := L.smalls hP _ hb
  have z : Near (D (deg d.b.P)) (Array.repeat 8#usize 0#u64) 0 := S.near _ _ ⟨_, L.zero.1, by
    rw [← List.replicate_add, Nat.add_sub_cancel' L.shape.2.1]; simp [nats]⟩
  refine spec_bind (S.weight _ r.me _ _ (s.facts ok).plan.2.2.1.2.2.2.1 (by rw [h.fixed.2.1, ok.seen.1]; exact m) z) fun a ha => ?_
  refine spec_bind (L.small _ _ _ hb (S.near _ _ ha).1) fun w hw => ?_
  step as ⟨u, eu⟩
  rw [getElem!_pos ws.val _ lw, ← eu] at v1
  obtain ⟨g1, g2⟩ := G.read _ _ _ v1 v2
  refine spec_bind (Slots.holds_of L.toLevels (.inl g1)) fun q hq => spec_bind (slice_is hq _ (by rw [hq.length, g2]; simp)) fun y hy => ?_
  refine spec_bind (L.whole.times' hw hy) fun t ht => ?_
  simp only [ct.open, spec_ok]
  rwa [wordIn, L.weight, L.picks.2.2, ← h.fixed.2.1]

theorem work_spec (O : Batch.Proof.Others) (B : Below) (W : Words64) (A : Aes X aes) (h : Acts r d.x) (ok : d.Ok) (s : d.Sent)
    (G : InRing D I d.b.P) (p : Passes (D (deg d.b.P)) d) (i : Usize) (hi : i.val < (ringsOf d.b.P 0).length)
    (e : (ringsOf d.b.P 0)[i.val]! = (D (deg d.b.P)).whole) : run.dead.Run.work I r d.k i ⦃ w => let C := D (deg d.b.P)
      let o := ownIn C aes d (fun _ => none) i.val
      IsPublic C w.known (viewIn C d.b i.val) ∧ Slots.IsReplay C.toField w.replay o.replay ∧ C.Is w.word o.word ∧
        (C.Holds w.gap o.gap ∨ w.gap = .None ∧ o.gap = []) ⦄ := by
  obtain ⟨p1, -, p3, p4, p5, p6⟩ := p _ hi e
  have K := p _ hi e |>.2.1
  have F := ok.rules.1.plan.1
  have T := Tested.facts G.laws ok.rules.1 p1
  have lt : i.val < (tallies d.b.P)[0]!.tests.val.length := by simpa [ringsOf] using hi
  have er : (testAt d.b.P 0 i.val).ring = (D (deg d.b.P)).whole := p1.2.1
  unfold run.dead.Run.work
  rw [view_eq h ok, bind_tc_ok, plan_eq h ok]
  refine spec_bind (tests_spec (s.facts ok)) fun l el => ?_
  step as ⟨t, et⟩
  obtain rfl : t = testAt d.b.P 0 i.val := by rw [et, testAt, getElem!_pos (tallies d.b.P)[0]!.tests.val i.val lt]; simp [el]
  refine spec_bind (Proof.gap_spec O B W (ok.seen.1 ▸ F) h 0#usize i (by rw [← ok.seen.1, tally_one ok]; simp) (ok.seen.1 ▸ hi)
    fun _ y m => by rw [← ok.seen.1, ← ok.seen.2.1]; exact ok.link y m) fun g hg => ?_
  rw [← ok.seen.1, show (0#usize).val = 0 from rfl, er] at hg
  have gap : (D (deg d.b.P)).Holds g ((D (deg d.b.P)).values (d.x.gap 0 i.val)) ∨ g = .None ∧ (D (deg d.b.P)).values (d.x.gap 0 i.val) = [] := by
    by_cases c : (d.x.gap 0 i.val).There
    · exact .inl (G.read _ _ _ hg c).1
    · have c : d.x.gap 0 i.val = .none := by simpa [Vec.There] using c
      exact .inr ⟨by by_contra k; exact hg.there.1 k c, c ▸ G.none⟩
  have m := Proof.me_lt (ok.seen.1 ▸ F.toFramed) h.remains
  refine spec_bind ((G.replays _ T.test.2.1 d.views r.without T.test.2.2).2.2 r.store d.b.x
    (fun l => (Slots.after (D (deg d.b.P)).toField d.b.P _ d.b.x d.views 0 false l).getD []) r.me g _ (stands h ok) p3 p5 K.2.2 p4
    (fun l hl => by obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 (p6 l hl); exact e.trans (congrArg (some <| ·.getD []) e).symm) (by rw [h.fixed.2.1, ok.seen.1]; exact m) gap) fun y hy => ?_
  refine spec_bind ((G.answers.2 (seenBy r d) (viewIn _ d.b i.val) (sees h ok) ok.rules.1 (s.shown ok) p1).1 i rfl) fun a ha => ?_
  exact spec_bind (word_spec B W A h ok s G i hi e) fun w hw => (spec_ok _).2 ⟨ha, by rw [h.fixed.2.1] at hy; exact hy, hw, gap⟩

/-- One question in this ring. -/
theorem claims_spec (O : Batch.Proof.Others) (B : Below) (W : Words64) (A : Aes X aes) (h : Acts r d.x) (ok : d.Ok) (s : d.Sent)
    (G : InRing D I d.b.P) (p : Passes (D (deg d.b.P)) d) {H} {J : Held H} {held y} (ho : IsOuter J.OuterInst held d.b)
    (hh : IsHeld (D (deg d.b.P)) d.b J held y) {cache} (hc : IsCache cache d.b) {w} (hw : Works (D (deg d.b.P)) aes d w) (q : asks.Ask)
    (hq : ∀ n ∈ q.n.val, n.val < 2 ^ 32) (hi : q.test.val < (ringsOf d.b.P 0).length) (e : (ringsOf d.b.P 0)[q.test.val]! = (D (deg d.b.P)).whole) :
    run.dead.Run.claims I J r (d.k, held) cache w q ⦃ o c w' => let C := D (deg d.b.P)
      o.map (bytes ·.val) = (d.x.crew.bind fun _ => answer C (viewIn C d.b q.test.val) (ownIn C aes d y q.test.val) (askOf q)) ∧
        IsCache c d.b ∧ Works C aes d w' ⦄ := by
  obtain ⟨p1, K, -⟩ := p _ hi e
  have F := ok.rules.1.plan.1
  have T := Tested.facts G.laws ok.rules.1 p1
  have nd : (ringsOf d.b.P 0).Nodup := by
    have := ((F.tallies.2 (tallies d.b.P)[0]! (by rw [getElem!_pos _ _ (by rw [tally_one ok]; omega)]; exact List.getElem_mem _)).rings.2)
    exact this.nodup (by simp)
  unfold run.dead.Run.claims
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun a => a.2 = q ∧ ∃ v, a.1 = some v ∧ let C := D (deg d.b.P); let o := ownIn C aes d (fun _ => none) q.test.val
    IsPublic C v.known (viewIn C d.b q.test.val) ∧ Slots.IsReplay C.toField v.replay o.replay ∧ C.Is v.word o.word ∧
      (C.Holds v.gap o.gap ∨ v.gap = .None ∧ o.gap = [])) ?_ ?_
  · cases w with
    | none => exact spec_bind (work_spec O B W A h ok s G ‹_› q.test hi e) fun v hv => (spec_ok _).2 ⟨rfl, v, rfl, hv⟩
    | some v =>
      obtain ⟨i, h1, h2, h3⟩ := hw v rfl
      obtain rfl : i = q.test.val := by
        rw [← e, getElem!_pos (ringsOf d.b.P 0) i h1, getElem!_pos (ringsOf d.b.P 0) _ hi] at h2
        exact (List.Nodup.getElem_inj_iff nd).1 h2
      exact (spec_ok _).2 ⟨rfl, v, rfl, h3⟩
  rintro ⟨_, q'⟩ ⟨eq, v, rfl, v1, v2, v3, v4⟩
  obtain rfl : q = q' := eq.symm
  obtain ⟨⟨st, es, S⟩, -⟩ := h.firm
  have keep : ∀ k, IsPublic (D (deg d.b.P)) k (viewIn (D (deg d.b.P)) d.b q.test.val) → Works (D (deg d.b.P)) aes d (some { v with known := k }) :=
    fun k hk a ea => by cases ea; exact ⟨_, hi, e, hk, v2, v3, v4⟩
  simp only [run.dead.Run.answer, Proof.state_eq es, bind_tc_ok, S.fixed.1]
  cases ec : d.x.crew with
  | none => simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]; exact ⟨rfl, hc, keep _ v1⟩
  | some c =>
    have Cr := ok.keys.2 c ec
    have on := s.1
    simp only [bind_assoc, view_eq h ok, bind_tc_ok]
    refine spec_bind (Slots.holds_of G.laws.toLevels v4) fun g hg => ?_
    refine spec_bind ((G.answers.2 (seenBy r d) (viewIn _ d.b q.test.val) (sees h ok) ok.rules.1 (s.shown ok) p1).2 H J held _ (ownIn _ aes d y q.test.val) cache
      v.known q (stored h ok) K ho hh ⟨⟨h.fixed.2.1, ?_, h.fixed.2.2.1⟩, ⟨?_, fun l _ => by simp [ownIn, ec]⟩, ⟨?_, ?_, by simp [ownIn, ec]⟩, ⟨v2, v3, hg⟩, ?_⟩
      hc v1 rfl hq) ?_
    · rw [← listed_toFinset]; exact List.mem_toFinset.2 (ok.seen.1 ▸ h.bounds.1)
    · exact ok.seen.1 ▸ (h.crew c ec).1.pairs
    · rw [Cr.sets, on.2.2.1, on.1, ← ok.seen.1]; rfl
    · exact (h.crew c ec).1.covers.1
    · have ll := T.test.2.1.lasts_le
      have lv := T.test.2.1.levels.1
      refine ⟨by simp [ownIn, Slots.replay, viewIn], ?_, ?_⟩
      · simp only [ownIn, Slots.replay, Slots.terms, List.length_append, List.length_map]
        have : cap = 2 ^ 32 := cap_eq
        change (testAt d.b.P 0 q.test.val).lasts.val.length ≤ 32 at ll
        split <;> split <;> simp <;> omega
      · change (testAt d.b.P 0 q.test.val).levels.val.length = (testAt d.b.P 0 q.test.val).blocks.val.length at lv
        refine List.ext_getElem (by simp [ownIn, Slots.replay, lv]; rfl) fun j h1 h2 => ?_
        have hj : j < (nats (testAt d.b.P 0 q.test.val).blocks.val).length := by simp at h2 ⊢; exact h2
        simp only [ownIn, Slots.replay, Slots.values, List.getElem_map, List.getElem_range, List.length_map, List.length_range, Slots.blocks]
        rw [getElem!_pos (nats (testAt d.b.P 0 q.test.val).blocks.val) j hj]
        rfl
    rintro ⟨o, c', k⟩ ⟨e1, e2, e3⟩
    simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨e1, e2, keep k e3⟩

end Refine.SeedEngineFirm.Dispute
