import Refine.LargeEngine.Proof.Relay.Answer
import Refine.LargeEngine.Proof.Relay.Rooted
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The replies and the next state, after all tests. -/
def answered (d : Desk) (m : List Bytes) (x : List Bytes × ℕ) (y : Table × Bits) : List Bytes × Desk :=
  let σ := stage d.plan d.round
  let tail := textBytes y.2 ++ if σ = .Notes then m.flatten else []
  let shown := (if σ = .Form ∨ σ = .Last then (x.1.headD []).take ((x.1.headD []).length - 32) else []) ++ tail
  (List.zipWith (fun a l => a ++ textBytes l ++ tail) x.1 y.1.replies,
    { d with view := if σ = .Last then d.view else chained d.round d.view shown, held := if d.round = rounds d.plan then [] else y.1.held })
theorem answer_eq (d : Desk) (m : List Bytes) : d.answer m = match d.heads (stage d.plan d.round) m with
    | .error e => .error e
    | .ok x => if ∃ b ∈ m, b.length < x.2 then .error .Malformed else
      match d.read (stage d.plan d.round) ⟨m.map fun b => textOf (b.drop x.2), List.replicate d.plan.terms.n.val [], d.held⟩ with
      | .error e => .error e
      | .ok y => if ∃ l ∈ y.1.texts, ¬ Spent l then .error .Malformed else .ok (answered d m x y) := by
  unfold Desk.answer
  dsimp only
  cases d.heads (stage d.plan d.round) m with
  | error e => rfl
  | ok x =>
    by_cases c : ∃ b ∈ m, b.length < x.2
    · exact (if_pos c).trans (if_pos c).symm
    · refine (if_neg c).trans (Eq.trans ?_ (if_neg c).symm)
      cases d.read (stage d.plan d.round) ⟨m.map fun b => textOf (b.drop x.2), List.replicate d.plan.terms.n.val [], d.held⟩ with
      | error e => rfl
      | ok y =>
        by_cases g : ∃ l ∈ y.1.texts, ¬ Spent l
        · exact (if_pos g).trans (if_pos g).symm
        · exact (if_neg g).trans (if_neg g).symm

section
variable [W : Fact Words64]
theorem answer_spec (r : relay.Relay) (d : Desk) (m : Slice (alloc.vec.Vec U8)) (hP : Formed d.plan) (h1 : 1 ≤ d.round)
    (h2 : d.round ≤ rounds d.plan) (hm : ∀ b ∈ m.val, b.val.length < 2 ^ 48) (hn : m.val.length = d.plan.terms.n.val)
    (h : ∀ T p L, List.Forall₂ Reads T L → L.length = d.plan.terms.n.val → AreWritten p (List.replicate d.plan.terms.n.val []) →
      OnTable r d T p ⟨L, List.replicate d.plan.terms.n.val [], d.held⟩ (callsBefore d.plan d.round) 0)
    (hr : r.plan = d.plan ∧ bytes r.view.val = d.view ∧ r.round.val = d.round)
    (hz : if d.round = 1 then d.held = [] else HeldOk d.plan d.held) : relay.Relay.answer r m ⦃ o r' => match d.answer (owned m.val) with
      | .ok y => (∃ out, o = .Ok out ∧ owned out.val = y.1) ∧ ∃ held, HeldOk d.plan held ∧ IsDesk r' { y.2 with held } ∧ y.2.plan = d.plan ∧
          y.2.round = d.round ∧ y.2.view.length = d.view.length ∧ y.2.held = if d.round = rounds d.plan then [] else held
      | .error e => o = .Err e ∧ r'.plan = d.plan ∧ r'.view = r.view ⦄ := by
  have um := Calls.wide
  have sm := hP.terms.small
  have ms := hP.mass; have := Build.last_le d.plan; have := (levels_ok hP).2
  have cap : r.round.val < 2 ^ 62 := by unfold rounds at h2; omega
  unfold relay.Relay.answer
  rw [hr.1, answer_eq]
  step with ((ordered_holds W.out _ hP).1 r.round).2.1 cap as ⟨σ, eσ⟩
  rw [hr.2.2] at eσ
  simp only [← eσ]
  step with heads_spec r d σ m hP hr.1 hr.2.2 hn as ⟨o, ho⟩
  cases ev : d.heads σ (owned m.val) <;> rw [ev] at ho <;> cases o <;> try exact ho.elim
  · simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]; exact ⟨congrArg _ ho, hr.1, rfl⟩
  rename_i x a
  obtain ⟨out, head⟩ := a
  obtain ⟨a1, a2, a3, a4⟩ := ho
  dsimp only at a1 a2
  have lo : out.val.length = d.plan.terms.n.val := by rw [← a3, ← a1]; simp [owned]
  have e0 : x.1.headD [] = bytes (out.val[0]'(by omega)).val := by
    rw [← a1, List.headD_eq_head?_getD, List.head?_eq_getElem?]; simp [owned, show 0 < out.val.length by omega]
  have b0 := a4 (x.1.headD []) (by rw [e0, ← a1]; exact List.mem_map_of_mem (List.getElem_mem _))
  have cut : (σ = .Form ∨ σ = .Last) → (do
      let v ← out.index_usize 0#usize
      let v1 ← out.index_usize 0#usize
      let i1 ← v1.len - 32#usize
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := i1 }
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new U8) s) ⦃ r =>
      bytes r.val = (x.1.headD []).take ((x.1.headD []).length - 32) ⦄ := fun c => by
    have := b0.2 c
    rw [e0, bytes_length] at this ⊢
    step as ⟨v0, e0⟩
    step as ⟨v1, e1⟩
    subst e0 e1
    step as ⟨i, ei⟩
    step as ⟨s, es, es'⟩
    step as ⟨v, ev⟩
    simp [ev, es, ei, bytes_take, List.slice]
  have first : (if decide (σ = .Form) = true then (do
      let v ← out.index_usize 0#usize
      let v1 ← out.index_usize 0#usize
      let i1 ← v1.len - 32#usize
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := i1 }
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new U8) s) else if decide (σ = .Last) = true then (do
      let v ← out.index_usize 0#usize
      let v1 ← out.index_usize 0#usize
      let i1 ← v1.len - 32#usize
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := i1 }
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new U8) s) else ok (alloc.vec.Vec.new U8)) ⦃ r =>
      bytes r.val = if σ = .Form ∨ σ = .Last then (x.1.headD []).take ((x.1.headD []).length - 32) else [] ⦄ := by
    by_cases f : σ = .Form
    · simp only [eq_true f, decide_true, if_true, true_or]; exact cut (.inl f)
    by_cases l : σ = .Last
    · simp only [eq_false f, eq_true l, decide_true, decide_false, if_true, if_false, or_true, Bool.false_eq_true]; exact cut (.inr l)
    · simp [f, l]
  simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok, stageEq, uncurry_apply_pair]
  step with first as ⟨pub, epub⟩
  have lpub : pub.val.length < 2 ^ 59 := by
    have := congrArg List.length epub
    rw [bytes_length] at this
    rw [this]; split <;> simp only [List.length_take, List.length_nil] <;> omega
  step with tails_spec m head hm (by omega) as ⟨o, ho⟩
  simp only [← a2]
  split at ho <;> rename_i c
  · subst ho
    simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok, if_pos c]
    exact ⟨rfl, hr.1, rfl⟩
  obtain ⟨T, rfl, hT⟩ := ho
  simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok, if_neg c]
  step as ⟨blank, hb⟩
  step with blanks_spec _ (alloc.vec.Vec.with_capacity _ d.plan.terms.n) rfl as ⟨p, hp⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  subst eσ
  step with read_spec r d _ _ blank _ hP h1 (h T.val p.val _ hT (by simp [owned, hn]) hp) hz hb as ⟨o, r', T', p', shown, e⟩
  unfold Read at e
  split at e <;> rename_i ev' <;> erw [ev']
  swap
  · obtain ⟨rfl, e⟩ := e
    simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
    exact ⟨rfl, e.1.trans hr.1, e.2⟩
  rename_i y
  obtain ⟨rfl, e1, e2, e3, e4, e5⟩ := e
  simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
  step with Calls.Text.end_spec shown _ e4 (alloc.vec.Vec.new U8) (by omega) (by simp) as ⟨tail, et⟩
  step with all_done_spec (alloc.vec.Vec.deref ⟨T'⟩) y.1.texts (by simpa using e1.texts.1) as ⟨o, eo⟩
  by_cases g : ∃ l ∈ y.1.texts, ¬ Spent l <;> simp only [eo, g, if_true, if_false, branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
  · exact ⟨rfl, e1.names.1, e2⟩
  set σ := stage d.plan d.round
  have lt : tail.val.length ≤ 2 ^ 33 := by have := congrArg List.length et; simp at this; omega
  obtain ⟨n, en, eq⟩ : ∃ n : Usize, n.val = (if σ = .Notes then d.plan.terms.n.val else 0) ∧ ∀ q : alloc.vec.Vec Text,
      (if decide (σ = .Notes) = true then ok (q, d.plan.terms.n) else ok (q, 0#usize)) = ok (q, n) := by
    by_cases c : σ = .Notes
    · exact ⟨d.plan.terms.n, by simp [c], by simp [c]⟩
    · exact ⟨0#usize, by simp [c], by simp [c]⟩
  simp only [eq, bind_tc_ok, uncurry_apply_pair]
  step with notes_spec n m tail lt (by rw [en]; split <;> omega) (by rw [en]; split <;> omega) hm as ⟨tail', t1, t2⟩
  have t3 : bytes tail'.val = textBytes y.2 ++ if σ = .Notes then (owned m.val).flatten else [] := by
    rw [t1, et, en]; split
    · simp [List.take_of_length_le hn.le]
    · simp [owned]
  step with ends_spec _ out ⟨p'⟩ tail' y.1.replies (by simpa using e1.replies.1) lo e1.replies.2.1
    (fun b hb => by simpa using (a4 (bytes b.val) (by rw [← a1]; exact List.mem_map_of_mem hb)).1) (fun l hl => (e1.replies.2.2 l hl).trans (by norm_num)) t2 as ⟨out', eo'⟩
  obtain ⟨i, ei, -⟩ := spec_imp_exists Calls.rule.NOTES_spec
  obtain ⟨pub', ep, ep'⟩ := spec_imp_exists (extend_spec pub tail'.deref (by simp; omega))
  simp only [fun a b => ne_of_eq places.Stage.Insts.CoreCmpPartialEqStage (stageEq a b), ei, rule.off, ep, bind_tc_ok, Bool.false_eq_true, if_false, ite_self, uncurry_apply_pair]
  rw [a1, t3] at eo'
  have fin : ∀ v : Digest, let w := (answered d (owned m.val) x y).2; bytes v.val = w.view →
      (∃ out, core.result.Result.Ok (E := Abort) out' = .Ok out ∧ owned out.val = (answered d (owned m.val) x y).1) ∧
      ∃ held, HeldOk d.plan held ∧ IsDesk { r' with view := v } { w with held } ∧ w.plan = d.plan ∧ w.round = d.round ∧
        w.view.length = d.view.length ∧ w.held = if d.round = rounds d.plan then [] else held := fun v e =>
    ⟨⟨_, rfl, eo'⟩, _, e3, ⟨⟨e1.names.1, e, e1.names.2.2⟩, e1.held, e1.fits, e1.readers⟩, rfl, rfl, by rw [← e, ← hr.2.1]; simp, rfl⟩
  by_cases l : σ = .Last
  · rw [if_neg (by simp [l])]
    exact (spec_ok _).2 (fin r'.view (e1.names.2.1.trans (if_pos l).symm))
  · rw [if_pos (by simp [l])]
    step with Calls.macs.chain_spec r.round r'.view pub'.deref as ⟨v, ev⟩
    refine fin v (Eq.trans ?_ (if_neg l).symm)
    rw [ev, hr.2.2, e1.names.2.1, deref_val, ep', bytes_append, epub, deref_val, t3]

theorem reader_spec (t : Terms) (ht : Valid t) (ρ : Ring) (h : ρ ≠ .Huge) :
    relay.reader t ρ ⦃ m => IsMat ρ m (reader t ρ (allWeights t ρ)) ⦄ := by
  have := ht.small
  have key : ∀ {Self ty} (B : base.Base Self (UScalar ty)) [Laws B ρ], (do
      let v ← supply.all_weights B t
      supply.reader B t v.deref) ⦃ m => IsMat ρ m (reader t ρ (allWeights t ρ)) ⦄ := fun B _ => by
    obtain ⟨-, a, b⟩ := (weighs_holds B ρ t ht).2.2 h
    step with a as ⟨v, hv⟩
    exact spec_mono (b v.deref _ t.n.val (by simpa using hv) (by simp [allWeights, weightTable_length, pointsOf, slotsAt]) (by omega) (by omega))
      fun _ e => e.1
  cases ρ <;> first | exact absurd rfl h | exact key _

theorem new_spec (P : Plan) (q : Request) (hP : Formed P) (hq : q.body.val.length < 2 ^ 56) :
    relay.Relay.new P q ⦃ o => Matches (fun a d => IsDesk a d ∧ d.Ready) o
      (if q.salts.val.length = P.terms.n.val then .ok ⟨P, ridOf q P, 0, []⟩ else .error .Order) ⦄ := by
  have um := Calls.wide
  have sm := hP.terms.small
  unfold relay.Relay.new
  by_cases c : q.salts.val.length = P.terms.n.val
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv] using c), if_neg c]; exact (spec_ok _).2 rfl
  rw [if_neg (by simpa [UScalar.eq_equiv] using c), if_pos c]
  simp only [lift, bind_tc_ok]
  have loop : relay.Relay.new_loop ⟨0#usize, base.RINGS.to_slice.len⟩ P.terms.n P.terms.f P.terms.slots P.terms.base P.terms.numbers
      (alloc.vec.Vec.with_capacity _ base.RINGS.to_slice.len) ⦃ v =>
      List.Forall₂ (fun a ρ => IsMat ρ a (reader P.terms ρ (allWeights P.terms ρ))) v.val [.Bit, .Small, .Wide, .Q] ⦄ := by
    unfold relay.Relay.new_loop
    rw [← Calls.RINGS_val]
    refine index_loop _ (fun i (v : alloc.vec.Vec base.Matrix) =>
      List.Forall₂ (fun a ρ => IsMat ρ a (reader P.terms ρ (allWeights P.terms ρ))) v.val (base.RINGS.val.take i)) _ _ _ _ (by simp) .nil ?_ ?_
    · intro i it it' v hi e h
      have hi' : i.val < base.RINGS.val.length := by simpa using hi
      have : v.val.length ≤ 4 := by rw [h.length_eq]; simp
      simp only [relay.Relay.new_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨ρ, eρ⟩
      have : ρ ∈ [Ring.Bit, .Small, .Wide, .Q] := Calls.RINGS_val ▸ eρ ▸ List.getElem_mem hi'
      step with reader_spec P.terms hP.terms ρ (by rintro rfl; simp at this) as ⟨m, hm⟩
      step as ⟨v', ev⟩
      refine ⟨_, rfl, ?_⟩
      rw [ev, List.take_succ_eq_append_getElem hi', ← eρ]
      exact List.rel_append h (.cons hm .nil)
    · intro it it' v e h
      simp only [relay.Relay.new_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
  step with loop as ⟨v, hv⟩
  step with Calls.Request.name_spec q P hq (by omega) hP as ⟨a, ha⟩
  step with (handed_holds.1 P.terms).1 as ⟨f, f1, f2⟩
  exact ⟨⟨⟨rfl, ha, rfl, rfl⟩, .nil, ⟨f2, by simp [f1]⟩, hv⟩, ⟨hP, Nat.zero_le _, Pairs.digest_length ..⟩, by simp⟩

theorem ended_spec {r : relay.Relay} {d : Desk} (h : IsDesk r d) (hP : Formed d.plan) : relay.Relay.ended r = ok (decide d.Ended) := by
  obtain ⟨i, e, ei⟩ := spec_imp_exists (Calls.Plan.rounds_spec _ hP)
  simp [relay.Relay.ended, h.names.1, h.names.2.2.2, e, Desk.Ended, UScalar.eq_equiv, ei, h.names.2.2.1]
  congr
end

theorem relays_holds : Relays := fun W => by
  have := Fact.mk W
  refine ⟨new_spec, fun r m hm => ⟨fun h => ⟨by simp [relay.Relay.impl.round, h.1], by simp [relay.Relay.ended, h.1], rfl⟩, fun d h hd => ?_⟩⟩
  obtain ⟨hP, h1, h2⟩ := hd.plan
  have en := ended_spec h hP
  refine ⟨by simp [en], (spec_ok _).2 h.names.2.1, fun c => ?_, fun c hn => ?_⟩
  · by_cases e : d.Ended
    · simp [relay.Relay.impl.round, h.names.2.2.2, en, e]
    · simp [relay.Relay.impl.round, h.names.2.2.2, en, e, h.names.1, UScalar.eq_equiv, c.resolve_left e]
  have um := Calls.wide
  have ms := hP.mass; have := Build.last_le d.plan; have := (levels_ok hP).2
  have lt : d.round < rounds d.plan := lt_of_le_of_ne h1 c
  have rd := h.names.2.2.1
  have : r.round.val < 2 ^ 40 := by unfold rounds at lt; omega
  unfold relay.Relay.impl.round
  rw [if_neg (by simp [h.names.2.2.2]), en]
  simp only [bind_tc_ok, c, decide_false, Bool.false_eq_true, if_false]
  rw [if_neg (by simp [UScalar.eq_equiv, h.names.1, hn])]
  step as ⟨i, ei⟩
  have hz := hd.held
  step with answer_spec { r with round := i } { d with round := d.round + 1 } m hP (by simp) lt hm hn
    (fun T p L a b e => ⟨⟨h.names.1, h.names.2.1, by simp [ei, rd], h.names.2.2.2⟩, h.held, h.fits, h.readers, ⟨a, b⟩, e, by simp, by simp⟩)
    ⟨h.names.1, h.names.2.1, by simp [ei, rd]⟩ (by
      by_cases z : d.round = 0
      · simpa [z] using hz
      · rw [if_neg (by simp [z, c])] at hz; rw [if_neg (by simpa using z)]; exact hz) as ⟨o, r', e⟩
  split at e <;> rename_i ev <;> simp only [ev]
  · obtain ⟨⟨out, rfl, e1⟩, held, e2, e3, e4, e5, e6, e7⟩ := e
    rename_i y
    have st : ({ r' with stopped := false } : relay.Relay) = r' := by rw [← e3.names.2.2.2]
    have en' := ended_spec e3 (e4 ▸ hP)
    have iff : Desk.Ended { y.2 with held } ↔ d.round + 1 = rounds d.plan := by simp [Desk.Ended, e4, e5]
    have ready : y.2.Ready := ⟨⟨e4 ▸ hP, by rw [e4, e5]; exact lt, e6.trans h2⟩, by
      by_cases g : d.round + 1 = rounds d.plan
      · rw [if_pos (.inr (iff.2 g)), e7, if_pos g]
      · rw [if_neg (by rw [e5]; exact fun c => c.elim (by simp) fun c => g (iff.1 c)), e7, if_neg g, e4]; exact e2⟩
    simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, st, en', iff]
    by_cases g : d.round + 1 = rounds d.plan <;> simp only [g, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] at e7 ⊢
    · simp only [alloc.vec.Vec.clear, bind_tc_ok, spec_ok]
      exact ⟨⟨_, rfl, e1⟩, ⟨⟨e3.names.1, e3.names.2.1, e3.names.2.2.1, rfl⟩, by simp [e7], e3.fits, e3.readers⟩, ready⟩
    · exact (spec_ok _).2 ⟨⟨_, rfl, e1⟩, { e3 with held := e7 ▸ e3.held }, ready⟩
  · obtain ⟨rfl, e1, e2⟩ := e
    simp only [core.result.Result.is_err, bind_tc_ok, if_true, alloc.vec.Vec.clear, spec_ok]
    exact ⟨rfl, ⟨rfl, e1 ▸ hP, rfl⟩, e2⟩

end Refine.LargeEngine
