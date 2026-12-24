import Refine.SeedEngineFirm.Proof.Sheet.Run.Course
import Refine.SeedEngineFirm.Proof.Sheet.Run.Waits
import Refine.SeedEngineFirm.Proof.Sheet.Run.Sides
import Refine.SeedEngineFirm.Proof.Sheet.Run.Linear
import Refine.SeedEngineFirm.Proof.Sheet.Run.Dots
import Refine.SeedEngine.Proof.Primes.Cross
/-! # The rows of one vector -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
variable {c : Scene} {p : Page} {st : store.Store} {lines : List ℕ} {last r i : ℕ} {s : Sheet} {w w' : Making}
open Vectors
open seed_engine.firm.account.record (Sent)
variable {S : Type} {inst : Sent S} {sent : S} {closed msg} {left : Left} {k : Course}

theorem taken_mem (hi : i ∈ c.taken lines r) : i < (loads c.P r).length ∧ (loads c.P r)[i]!.senders.testBit c.j := by
  have := List.mem_filter.1 hi
  exact ⟨List.mem_range.1 this.1, (of_decide_eq_true this.2).1⟩
theorem room (l : List Load) {i j : ℕ} (hi : i < l.length) (b : l[i].senders.testBit j) : loadAt l i j + l[i].bytes ≤ loadAt l l.length j := by
  have := (((l.take_sublist (i + 1)).filter (·.senders.testBit j)).map (·.bytes)).sum_le_sum fun _ _ => Nat.zero_le _
  rw [Signers.take_snoc hi, List.filter_append] at this
  simpa [loadAt, b] using this
theorem whole_single (h : Online c.P) (h1 : 1 ≤ r) (h2 : r ≤ rounds c.P) {l} (hl : l ∈ loads c.P r) (w : IsWholeRing l.ring) :
    ∃ q, IsSingle c.P l q ∧ l.carry = .plain q ∧ Commits l.ring := by
  rcases h.kind h1 h2 hl with ⟨_, _, k, -⟩ | ⟨q, k, e, -⟩ | ⟨_, -, -, -, e, -⟩
  · rcases k.ring with (e | e | e) | ⟨_, e, -⟩ <;> simp [e, IsWholeRing] at w
  · exact ⟨q, k, e, commits (k.ring ▸ (h.place k.place.1).ring) h.facts.2.2.2.1 w⟩
  · simp [e, IsWholeRing] at w
theorem other_spec (W : Words64) (h : Staged c p st lines last) (T : Tells inst sent closed msg) (hm : ∀ r, c.msg r = msg r c.j) {y} (hs : IsSheet s { p with book := y })
    (r' i' : Usize) (h1 : 1 ≤ r'.val) (h2 : r'.val ≤ last) (hi : i'.val ∈ c.taken lines r'.val) (all : Slice program.firm.Load)
    (ha : List.Forall₂ IsLoad all.val (loads c.P r'.val)) (d : Slice store.Data) {L} (live : Live c r'.val d.val L)
    (mine : ∀ n ∈ (loads c.P r'.val)[i'.val]!.word, L n) {z} (e : c.other r'.val i'.val w = some z) :
    firm.account.sheet.Sheet.other inst s c.P sent (r', i') all d ⦃ x d' => z.2 = w ∧ Matches (IsOther c.P (loads c.P r'.val)[i'.val]!) x z.1 ∧
      Live c r'.val d'.val fun n => L n ∧ (loads c.P r'.val)[i'.val]!.word ≠ some n ⦄ := by
  obtain ⟨lt, sends⟩ := taken_mem hi
  have r2 := h2.trans h.check.2.2.1
  have O := h.plan
  have la := ha.length_eq
  have A : IsLoad (all.val[i'.val]'(la ▸ lt)) (loads c.P r'.val)[i'.val] := (List.forall₂_iff_get.1 ha).2 _ _ lt
  have m := List.getElem_mem lt
  obtain ⟨terms, ej, own⟩ : s.terms = c.P.terms ∧ s.j.val = c.j ∧ (s.owner.isSome ↔ c.word.isSome) :=
    ⟨hs.fixed.1.trans h.sheet.1.symm, hs.fixed.2.1.trans h.sheet.2.1.symm, by rw [h.sheet.2.2.2, ← show _ = p.owner from hs.fixed.2.2.1]; simp⟩
  unfold firm.account.sheet.Sheet.other
  unfold Scene.other at e
  rw [getElem!_pos (loads c.P r'.val) _ lt] at *
  simp only [uncurry_apply_pair]
  have : i'.val < all.val.length := la ▸ lt
  step as ⟨a, ea⟩
  subst ea
  refine spec_bind (Pₘ := fun n : Usize => IsWholeRing (loads c.P r'.val)[i'.val].ring → n.val = (((loads c.P r'.val)[i'.val].places c.P).map fun a =>
    (step c.P a.1).count.val).sum ∧ n.val < cap ∧ Commits (loads c.P r'.val)[i'.val].ring) ?_ fun n hn => ?_
  · unfold firm.account.course.lanes
    rw [whole_iff, A.fields.2.1, bind_tc_ok]
    by_cases w : IsWholeRing (loads c.P r'.val)[i'.val].ring
    · obtain ⟨q, k, e, cm⟩ := whole_single O h1 r2 m w
      have f := A.fields.2.2.2.2.2
      rw [e] at f
      cases ec : all.val[i'.val].carry <;> simp only [ec, carryOf, reduceCtorEq, Carry.plain.injEq] at f
      subst f
      have := k.place.1
      simp only [w, decide_true, if_true]
      step as ⟨t, ht⟩
      obtain rfl : t = step c.P _ := by rw [ht, step, getElem!_pos c.P.steps.val _ this]
      exact ⟨by simp [k.places], (O.laid.toFramed.sized this).count, cm⟩
    · split <;> simp [w]
  rw [terms]
  rcases ew : c.word with _ | f <;> simp only [ew, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, iff_false, iff_true] at e own
  · rw [if_neg (by simpa using own)]
    step with T.2 r' s.j as ⟨b, hb⟩
    rw [ej, ← hm] at hb
    have lb : b.val.length = (c.msg r'.val).length := by rw [← hb, bytes_length]
    unfold firm.account.record.within firm.account.record.end_of
    simp only [uncurry_apply_pair, bind_assoc]
    have j32 : s.j.val < 32 := ej ▸ (mem_members.1 h.sheet.2.2.1).1
    step with (((loads_holds W c.P O.laid).2.2 r' h1 r2).2 all i' ha this.le).1 s.j j32 as ⟨a, ha'⟩
    step with ((counts_holds W c.P O.laid).2 r' r2).2 h1 s.j j32 as ⟨t, ht⟩
    rw [ej] at ha' ht
    obtain ⟨x, w1, e1, rfl⟩ | ⟨x, w1, e1, e2⟩ := then_some e <;> unfold Scene.bytesIn at e1 <;> split at e1 <;> cases e1
    · rw [if_pos (by scalar_tac)]
      simp only [bind_tc_ok, branch_err, passed_on]
      exact (spec_ok _).2 ⟨trivial, rfl, fun g hg => by simp [ew] at hg⟩
    rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]
    have fit := room _ lt sends
    have eb : all.val[i'.val].bytes.val = (loads c.P r'.val)[i'.val].bytes := by rw [A.2]
    have := b.property
    have : a.val + all.val[i'.val].bytes.val ≤ b.val.length := by rw [lb, ‹(c.msg r'.val).length = _›, sentFirm]; omega
    simp only [bind_assoc]
    step as ⟨u, hu⟩
    subst hu
    step as ⟨v, hv⟩
    simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    step as ⟨q, hq, _⟩
    step with less_spec W O h1 r2 m A n hn q as ⟨x, hx⟩
    rw [slice_bytes hq, hb, hv, eb, ha'] at hx
    generalize (if IsWholeRing _ then _ else _ : Option Vec) = o at hx e2
    cases o <;> cases e2 <;> cases x <;> exact ⟨rfl, hx, fun g hg => by simp [ew] at hg⟩
  · rw [if_pos (by simpa using own)]
    cases e
    exact spec_bind (worded_spec W h h1 h2 lt A n s.j ej hn d ew live mine) fun ⟨x, d'⟩ k => (spec_ok _).2 ⟨rfl, k.1, k.2⟩
theorem vector_eq (c : Scene) (r i : ℕ) (lane : LaneRing (loads c.P r)[i]!.ring) :
    c.vector r i = c.other r i >>= fun v => laneRows c (loads c.P r)[i]! (v.add (c.linear (loads c.P r)[i]!)) := by
  unfold Scene.vector laneRows
  rcases lane with e | e | e <;> simp only [e]
theorem other_same {z} (e : c.other r i w = some z) : z.2 = w := by
  unfold Scene.other at e
  rcases ew : c.word with _ | f <;> simp only [ew] at e
  swap; · cases e; rfl
  obtain ⟨x, w1, e1, rfl⟩ | ⟨x, w1, e1, e2⟩ := then_some e <;> unfold Scene.bytesIn at e1 <;> split at e1 <;> cases e1
  · rfl
  · generalize (if IsWholeRing _ then _ else _ : Option Vec) = o at e2
    cases o <;> cases e2 <;> rfl
theorem vector_grows (c : Scene) (r i : ℕ) : Grows (c.vector r i) := by
  intro w y e
  by_cases lane : LaneRing (loads c.P r)[i]!.ring
  · rw [vector_eq c r i lane] at e
    obtain ⟨x, w1, e1, rfl⟩ | ⟨x, w1, e1, e2⟩ := then_some e <;> obtain rfl : w1 = w := other_same e1
    · rfl
    · obtain ⟨w2, e3, -, -, g⟩ := laneRows_ok c (loads c.P r)[i]! (x.add (c.linear (loads c.P r)[i]!)) w1
      rw [e3] at e2; cases e2; exact g
  unfold Scene.vector at e
  obtain ⟨x, w1, e1, rfl⟩ | ⟨x, w1, e1, e2⟩ := then_some e <;> obtain rfl : w1 = w := other_same e1
  · rfl
  generalize (loads c.P r)[i]! = l at e2 lane
  cases k : l.ring <;> simp only [k, LaneRing, reduceCtorEq, or_false, false_or, not_true_eq_false, or_self] at e2 lane
  case Z => cases e2; simp [entries, Book.sizes]; omega
  all_goals split at e2 <;> cases e2 <;> rfl
theorem vector_spec (W : Words64) (h : Staged c p st lines last) (T : Tells inst sent closed msg) (hm : ∀ r, c.msg r = msg r c.j) (C : IsCourse c lines last k)
    (H : Holding c p s left w) (r' i' : Usize) (h1 : 1 ≤ r'.val) (h2 : r'.val ≤ last) (hi : i'.val ∈ c.taken lines r'.val) (d : Slice store.Data) {L}
    (live : Live c r'.val d.val L) (mine : ∀ n ∈ (loads c.P r'.val)[i'.val]!.word, L n) {y} (e : c.vector r'.val i'.val w = some y) (b : entries y.2.book < 2 ^ 30) :
    firm.account.sheet.Sheet.vector inst s (k, st) sent (r', i') d left ⦃ x s' d' left' => Matches (fun _ _ => True) x y.1 ∧ Holding c p s' left' y.2 ∧
      (Live c r'.val d'.val fun n => L n ∧ (loads c.P r'.val)[i'.val]!.word ≠ some n) ∧ y.2.ends = w.ends ∧ (∀ q, (w.rest q).There → (y.2.rest q).There) ∧
      (y.1 = .ok () → ∀ q, (loads c.P r'.val)[i'.val]!.carry = .plain q → IsWholeRing (step c.P q).ring → (y.2.rest q).There) ⦄ := by
  obtain ⟨lt, -⟩ := taken_mem hi
  have r2 := h2.trans h.check.2.2.1
  have O := h.plan
  unfold firm.account.sheet.Sheet.vector
  simp only [uncurry_apply_pair, C.plan.1, C.plan.2]
  step as ⟨u, hu⟩
  have : u.val < k.rounds.val.length := by rw [C.rounds.1]; omega
  step as ⟨R, hR⟩
  have ha := (C.rounds.2 _ this).1
  rw [← hR, show u.val + 1 = r'.val by omega] at ha
  have la := ha.length_eq
  have e0 := e
  unfold Scene.vector at e
  obtain ⟨z, ez⟩ : ∃ z, c.other r'.val i'.val w = some z := by obtain ⟨_, _, e1, -⟩ | ⟨_, _, e1, -⟩ := then_some e <;> exact ⟨_, e1⟩
  refine spec_bind (other_spec W h T hm H.sheet r' i' h1 h2 hi R.all.deref (by simpa using ha) d live mine ez) fun ⟨x, d'⟩ ⟨z1, z2, z3⟩ => ?_
  simp only [uncurry_apply_pair]
  obtain ⟨a, w1, e1, rfl⟩ | ⟨v, w1, e1, e2⟩ := then_some e <;> rw [ez] at e1 <;> cases e1 <;> obtain rfl : w = w1 := z1.symm <;> cases x <;> simp only [Matches] at z2
  · subst z2
    simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, H, z3, trivial, fun _ => id, nofun⟩
  rename_i x _
  have : i'.val < R.all.val.length := la ▸ lt
  simp only [branch_ok, bind_tc_ok]
  step as ⟨a, ea⟩
  have A : IsLoad a (loads c.P r'.val)[i'.val]! := by rw [ea, getElem!_pos (loads c.P r'.val) _ lt]; exact (List.forall₂_iff_get.1 ha).2 _ this lt
  have m : (loads c.P r'.val)[i'.val]! ∈ loads c.P r'.val := by rw [getElem!_pos (loads c.P r'.val) _ lt]; exact List.getElem_mem lt
  have f2 := A.fields.2.1
  have f6 := A.fields.2.2.2.2.2
  unfold firm.account.course.whole_at IsOther at *
  simp only [whole_iff, f2, bind_tc_ok, bind_assoc]
  by_cases wh : IsWholeRing (loads c.P r'.val)[i'.val]!.ring
  · obtain ⟨q, K, ec, cm⟩ := whole_single O h1 r2 m wh
    rw [ec] at f6
    cases eq : a.carry <;> simp only [eq, carryOf, reduceCtorEq, Carry.plain.injEq] at f6
    rename_i q'
    subst f6
    rw [if_pos wh, K.places] at z2
    have e3 : (if q'.val ∈ c.whole then modify fun w => { w with rest := Function.update w.rest q'.val v } else throw .Order : Rowing Unit) w = some y := by
      rcases cm with e | e | e | ⟨_, e, -⟩ <;> simpa only [e, K.places, List.headD_cons] using e2
    simp only [wh, decide_true, if_true, bind_tc_ok, contains_eq program.Place.Insts.CoreCmpPartialEqPlace (fun _ _ => rfl), deref_val]
    have iff : q' ∈ k.whole.val ↔ q'.val ∈ c.whole := by rw [← C.check.2.2]; simp [nats, ← UScalar.eq_equiv]
    split at e3 <;> cases e3
    swap; · rw [if_neg (by simpa [iff])]; exact (spec_ok _).2 ⟨rfl, H, z3, rfl, fun _ => id, nofun⟩
    rw [if_pos (by simpa [iff])]
    have : q'.val < left.rest.val.length := H.rest.1 ▸ K.place.1
    step as ⟨o, back, _, hb⟩
    refine ⟨trivial, ⟨H.sheet, ⟨by simp [hb, H.rest.1], fun q hq => ?_⟩, H.inner, H.ends⟩, z3, fun q t => ?_, fun q eq _ => ?_⟩
    · simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem_set, Function.update]
      split
      · rename_i c; subst c; simpa [← K.ring] using z2.1
      · rw [dif_neg (by omega)]; exact H.rest.2 q _
    · by_cases c : q = q'.val
      · subst c; simpa using z2.2
      · simpa [Function.update, c] using t
    · rw [ec] at eq; cases eq; simpa using z2.2
  rw [if_neg wh] at z2
  have never : ∀ q, (loads c.P r'.val)[i'.val]!.carry = .plain q → IsWholeRing (step c.P q).ring → False := fun q eq t => by
    rcases O.kind h1 r2 m with ⟨_, _, K, -⟩ | ⟨q', K, e', -⟩ | ⟨_, -, e', -⟩
    · rw [K.carry] at eq; cases eq
    · rw [e'] at eq; cases eq; exact wh (K.ring ▸ t)
    · rw [e'] at eq; cases eq
  refine spec_bind (Pₘ := (· = none)) (by split <;> simp only [wh, decide_false, Bool.false_eq_true, if_false, spec_ok]) ?_
  rintro _ rfl
  dsimp only
  have ej : s.j.val = c.j := H.sheet.fixed.2.1.trans h.sheet.2.1.symm
  by_cases lane : LaneRing (loads c.P r'.val)[i'.val]!.ring
  · rw [vector_eq c _ _ lane] at e0
    obtain ⟨w2, e3, a1, a2, -⟩ := laneRows_ok c (loads c.P r'.val)[i'.val]! (v.add (c.linear (loads c.P r'.val)[i'.val]!)) w
    obtain ⟨_, _, e1, -⟩ | ⟨_, _, e1, e4⟩ := then_some e0 <;> rw [ez] at e1 <;> cases e1
    rw [e3] at e4
    cases e4
    have fin : (do
        let val1 ← firm.account.sides.linear c.flat st a s.j x
        let (r3, self1, v) ← firm.account.sheet.Sheet.load s (c.P, st) a val1 left.inner
        ok (r3, self1, d', { left with inner := v })) ⦃ x s' d'' left' => Matches (fun _ _ => True) x (.ok () : Except Abort Unit) ∧ Holding c p s' left' w2 ∧
        (Live c r'.val d''.val fun n => L n ∧ (loads c.P r'.val)[i'.val]!.word ≠ some n) ∧ w2.ends = w.ends ∧ (∀ q, (w.rest q).There → (w2.rest q).There) ∧
        ((.ok () : Except Abort Unit) = .ok () → ∀ q, (loads c.P r'.val)[i'.val]!.carry = .plain q → IsWholeRing (step c.P q).ring → (w2.rest q).There) ⦄ :=
      spec_bind (linear_spec W h h1 h2 hi A lane s.j ej z2) fun y hy => spec_bind (load_spec W h h1 h2 hi A lane hy H.sheet H.inner e3 b)
        fun ⟨_, _, _⟩ ⟨b1, b2, b3⟩ => (spec_ok _).2 ⟨by cases b1; trivial, ⟨b2, a1 ▸ H.rest, b3, a2 ▸ H.ends⟩, z3, a2, fun q => a1 ▸ id, fun _ q a b => (never q a b).elim⟩
    rcases lane with e | e | e <;> rw [e] <;> exact fin
  obtain ⟨n, en⟩ : ∃ n, (loads c.P r'.val)[i'.val]!.ring = .Z n := by
    rcases O.kind h1 r2 m with ⟨_, _, K, -⟩ | ⟨q, K, -⟩ | ⟨_, -, -, -, e', -⟩
    · exact (K.ring.resolve_left lane).imp fun _ k => k.1
    · rcases K.ring ▸ (O.place K.place.1).ring with (e | e | e | e) | (e | e) | ⟨n, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> simp_all [LaneRing, IsWholeRing]
    · exact absurd (.inr (.inl e')) lane
  rw [en] at z2 e2 ⊢
  cases e2
  exact spec_bind (star_spec W h h1 h2 hi A en z2 H.sheet b) fun ⟨_, _⟩ ⟨b1, b2⟩ => (spec_ok _).2
    ⟨by cases b1; trivial, ⟨b2, H.rest, H.inner, H.ends⟩, z3, rfl, fun _ => id, fun _ q a b => (never q a b).elim⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
