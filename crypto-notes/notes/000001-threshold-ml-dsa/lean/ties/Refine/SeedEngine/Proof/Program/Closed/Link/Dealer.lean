import Refine.SeedEngine.Proof.Program.Closed.Link.Sums
/-! # The list and the rows of one dealer -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {m : ℕ}

/-- The numbers of dealer j, the words of its leaves and the depth of its tree. -/
def ownOf (P : Plan) (j : ℕ) : List ℕ := (List.range P.numbers.val.length).filter fun l => (P.numbers.val[l]!).owner.val = j
def wordsOf (P : Plan) (j : ℕ) : ℕ :=
  11 + ((ownOf P j).map fun l => ((P.numbers.val[l]!).count.val + 63) / 64 * (P.numbers.val[l]!).bits.val.length).sum
def depthOf (P : Plan) (j : ℕ) : ℕ := Nat.clog 2 (64 * wordsOf P j)

theorem own_mem {P : Plan} {j l : ℕ} (h : l ∈ ownOf P j) : l < P.numbers.val.length ∧ P.numbers.val[l]! ∈ P.numbers.val ∧
    (P.numbers.val[l]!).owner.val = j := by
  obtain ⟨a, b⟩ := List.mem_filter.1 h
  have a := List.mem_range.1 a
  exact ⟨a, by rw [getElem!_pos P.numbers.val l a]; exact List.getElem_mem _, by simpa using b⟩
/-- The words of the leaves, if all counts are at most 64 A. -/
theorem words_le {P : Plan} {j A B : ℕ} (h1 : ∀ l ∈ ownOf P j, (P.numbers.val[l]!).count.val ≤ 64 * A)
    (h2 : (P.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum ≤ 16 * B) : wordsOf P j ≤ 11 + A * B := by
  have a : ((ownOf P j).map fun l => ((P.numbers.val[l]!).count.val + 63) / 64 * (P.numbers.val[l]!).bits.val.length).sum ≤
      ((ownOf P j).map fun l => A * (P.numbers.val[l]!).bits.val.length).sum :=
    List.sum_le_sum fun l hl => Nat.mul_le_mul_right _ (by have := h1 l hl; omega)
  have b := sum_filter_le P.numbers.val (fun x => x.bits.val.length) fun l => (P.numbers.val[l]!).owner.val = j
  have d : (P.numbers.val.map fun x => 16 * x.bits.val.length).sum ≤ (P.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum :=
    List.sum_le_sum fun _ _ => Nat.le_succ _
  rw [List.sum_map_mul_left] at a d
  have : A * ((ownOf P j).map fun l => (P.numbers.val[l]!).bits.val.length).sum ≤ A * B := Nat.mul_le_mul_left _ (by unfold ownOf; omega)
  unfold wordsOf
  omega
theorem depth_le {P : Plan} {j k : ℕ} (h : 64 * wordsOf P j ≤ 2 ^ k) : depthOf P j ≤ k := (Nat.clog_le_iff_le_pow (by norm_num)).2 h

theorem dealer_eq (after j : ℕ) (s : Sums) (c : Program) : dealer after j s c =
    let d := word (depthOf c.plan j)
    let r := word (after + 4)
    let c1 := need c (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)
    let c2 := (listed' (word j) .K (word (depthOf c.plan j * (depthOf c.plan j + 1))) r c1).2
    let a := given .K d r 0#u32 c2
    let b := given .K d r 0#u32 a.2
    let e := given .K d r 0#u32 b.2
    let z := given .K c.plan.terms.slots r 0#u32 e.2
    let c7 := addLine .K d ⟨vec [(a.1, b.1)], none, none⟩ (some e.1) none (some 0#usize) 4 z.2
    (⟨word j, vec ((ownOf c.plan j).map word), vec [s], d, word c.plan.steps.val.length, a.1, b.1, e.1, z.1⟩,
      addLine .K 1#usize ⟨vec [], some z.1, none⟩ none none none 5 c7) := rfl

theorem Made.isGiven {c c' : Program} {w : Wire} {k r : Usize} {U o s z} (h : Made c c' w ⟨.K, k, r, U, o, s, z, .Given⟩) :
    IsGiven c'.plan w.val k.val := ⟨⟨h.has.1, by rw [h.node], by rw [h.node]⟩, by rw [h.node]⟩

theorem dealer_atom (h : Inv c m) (hm : m + 20000 < 2 ^ 32 - 2 ^ 20) {after j : ℕ} {s : Sums} (ha : after + 4 ≤ m) (h64 : 64 ≤ m) (hj : j < 32)
    (nb : NoBlind c) (hs : c.slot.val = 0) (hn : (c.plan.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum ≤ 2 ^ 31)
    (own : c.refused = false → ownOf c.plan j ≠ []) (hb : ∀ x ∈ c.plan.numbers.val, ∀ b ∈ x.bits.val, (node c.plan b.1.val).ready.val ≤ after)
    (h1 : 1 ≤ after) (hs0 : s.modulus.val = 0) (hx : c.refused = false → Summed c after j s) : let r := dealer after j s c
    Atom c r.2 (m + 20000) ∧ NoBlind r.2 ∧ nats r.1.numbers.val = ownOf c.plan j ∧ (r.2.refused = false → Dealt r.2 after r.1) := by
  have hd : depthOf c.plan j ≤ 61 := depth_le (by
    have := words_le (P := c.plan) (j := j) (A := 2 ^ 26) (B := 2 ^ 27)
      (fun l hl => by have := (h.1.numbers _ (own_mem hl).2.1).2.1; omega) (by omega)
    omega)
  have hd2 : depthOf c.plan j * (depthOf c.plan j + 1) ≤ 61 * 62 := Nat.mul_le_mul hd (by omega)
  have ed : (word (depthOf c.plan j)).val = depthOf c.plan j := word_val (by omega)
  have ed2 : (word (depthOf c.plan j * (depthOf c.plan j + 1))).val = depthOf c.plan j * (depthOf c.plan j + 1) := word_val (by omega)
  have er : (word (after + 4)).val = after + 4 := word_val (by omega)
  have ej : (word j).val = j := word_val (by omega)
  have hsl : 1 ≤ c.plan.terms.slots.val ∧ c.plan.terms.slots.val ≤ 32 := by
    obtain ⟨-, t2, t3, -, t5, t6, -⟩ := h.1.terms
    omega
  have hN := h.1.numbers_le
  have en : nats (vec ((ownOf c.plan j).map word)).val = ownOf c.plan j := by
    have hl : (ownOf c.plan j).length ≤ c.plan.numbers.val.length := (List.length_filter_le ..).trans (by simp)
    rw [vec_val (by simp; omega), nats, List.map_map]
    conv_rhs => rw [← List.map_id (ownOf c.plan j)]
    exact List.map_congr_left fun l hl => word_val (by have := (own_mem hl).1; omega)
  rw [dealer_eq]
  dsimp only
  obtain ⟨a1, p1, ok1⟩ := need_atom h (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)
  generalize need c _ = c1 at *
  obtain ⟨a2, -, nb2, m2, ⟨am, au, pl, am1, am2⟩, -⟩ := listed_atom a1.inv (m := m + 19000) (by omega) (word j) (ring := .K)
    (count := word (depthOf c.plan j * (depthOf c.plan j + 1))) (round := word (after + 4)) (.inr (.inr (.inl rfl)))
    (by simp only [room, ed2]; omega) (by omega)
  have nb2 := nb2 (fun G hG => nb G (p1 ▸ hG))
  generalize listed' _ _ _ _ c1 = x2 at *
  obtain ⟨a3, -, s3, g3, m3, -⟩ := given_atom a2.inv (m := m + 19001) (by omega) (count := word (depthOf c.plan j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x2.2 = x3 at *
  obtain ⟨a4, -, s4, g4, m4, -⟩ := given_atom a3.inv (m := m + 19002) (by omega) (count := word (depthOf c.plan j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x3.2 = x4 at *
  obtain ⟨a5, -, s5, g5, m5, -⟩ := given_atom a4.inv (m := m + 19003) (by omega) (count := word (depthOf c.plan j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x4.2 = x5 at *
  obtain ⟨a6, -, s6, g6, m6, -⟩ := given_atom a5.inv (m := m + 19004) (by omega) (count := c.plan.terms.slots) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x5.2 = x6 at *
  have e36 := a4.grown.trans (a5.grown.trans a6.grown)
  have e46 := a5.grown.trans a6.grown
  have e26 := a3.grown.trans e36
  have e06 := a1.grown.trans (a2.grown.trans e26)
  have i3 := e36.isGiven m3.isGiven
  have i4 := e46.isGiven m4.isGiven
  have i5 := a6.grown.isGiven m5.isGiven
  have i6 := m6.isGiven
  obtain ⟨q1, q2⟩ := pl.step
  obtain ⟨q3, q4⟩ := e26.step q1
  have ev : (vec [(x3.1, x4.1)]).val = [(x3.1, x4.1)] := vec_val (by simp)
  have fw : formWires ⟨vec [(x3.1, x4.1)], none, none⟩ = [x3.1.val, x4.1.val] := by simp [formWires, ev]
  have fw2 : formWires ⟨vec [], some x6.1, none⟩ = [x6.1.val] := by simp [formWires]
  have t6 : x6.2.plan.terms = c.plan.terms := e06.ext.fixed.1
  obtain ⟨a7, s7, g7, n7, -, -⟩ := line_atom a6.inv (m := m + 19200) (by omega) (ring := .K) (count := word (depthOf c.plan j))
    (f := ⟨vec [(x3.1, x4.1)], none, none⟩) (some x5.1) (slot := some 0#usize) 4 (by simp only [ev, ed, List.length_singleton]; omega)
    ⟨.inr (.inr (.inl rfl)), rfl, by simp [fw], by simpa [fw] using ⟨i3.1.1, i4.1.1⟩, by simp [t6]; omega⟩ fun _ => by
      refine ⟨?_, fun _ => rfl, ⟨nofun, by simp [ev, cap], ?_⟩, ?_, by simp⟩
      · simp only [reads_none (f := ⟨_, _, none⟩) rfl, fw, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false]
        rintro w (rfl | rfl | rfl)
        exacts [e36.ext.has _ m3.has, e46.ext.has _ m4.has, a6.grown.ext.has _ m5.has]
      · simp only [fw, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl)
        exacts [i3.1, i4.1]
      · rintro _ ⟨⟩
        refine ⟨i5.1, ?_⟩
        have := round_le (c := addLine .K (word (depthOf c.plan j)) ⟨vec [(x3.1, x4.1)], none, none⟩ (some x5.1) none (some 0#usize) 4 x6.2) q3
          (fun v => by show (step x6.2.plan _).kind ≠ _; rw [q4, q2]; simp [bare])
        refine le_trans (le_of_eq ?_) this
        show (node x6.2.plan _).ready.val = (step x6.2.plan _).round.val
        rw [a6.grown.node m5.has.1, m5.node, q4, q2]; rfl
  generalize addLine _ _ _ _ _ _ _ x6.2 = c7 at *
  obtain ⟨a8, s8, g8, n8, -, -⟩ := line_atom a7.inv (m := m + 20000) (by omega) (ring := .K) (count := 1#usize)
    (f := ⟨vec [], some x6.1, none⟩) none (slot := none) 5 (by simp)
    ⟨.inr (.inr (.inl rfl)), rfl, by simp [fw2], by simpa [fw2, n7] using i6.1.1, by simp⟩ fun _ => by
      refine ⟨?_, rfl, rfl, by simp, rfl, rfl, rfl, x6.1, rfl, ?_⟩
      · simp only [reads_none (f := ⟨_, _, none⟩) rfl, fw2, Option.toList_none, List.map_nil, List.append_nil, List.mem_singleton]
        rintro w rfl
        exact a7.grown.ext.has _ m6.has
      · have := a7.grown.isWire i6.1
        rw [← t6, ← a7.grown.ext.fixed.1] at this
        exact this
  generalize addLine _ _ _ _ _ _ _ c7 = c8 at *
  have e68 := a7.grown.trans a8.grown
  have e08 := e06.trans e68
  have e28 := e26.trans e68
  have nb8 : NoBlind c8 := fun G hG => nb2 G (by rw [← g3, ← g4, ← g5, ← g6, ← g7, ← g8]; exact hG)
  refine ⟨a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans a8)))))), nb8, en, fun ok => ?_⟩
  let D : Dealer := ⟨word j, vec ((ownOf c.plan j).map word), vec [s], word (depthOf c.plan j), word c.plan.steps.val.length, x3.1, x4.1, x5.1, x6.1⟩
  show Dealt c8 after D
  have ok1' : c1.refused = false := (a2.grown.trans e28).ext.refused ok
  obtain ⟨ok0, small⟩ := ok1.1 ok1'
  obtain ⟨g0, r0⟩ := h.2 ok0
  have S := (hx ok0).mono g0 e08
  have ez : c8.plan.numbers = c.plan.numbers := e08.same.2.1
  have eA : numbersAt c8.plan = fun l => c.plan.numbers.val[l]! := by funext l; rw [numbersAt, ez]
  have es : D.sums.val = [s] := vec_val (by simp)
  have el : D.list.val = c1.plan.steps.val.length := by
    rw [p1]; exact word_val (by have := h.1.steps_le; omega)
  obtain ⟨q5, q6⟩ := e28.step q1
  have q7 := q6.trans q2
  rw [← el] at q5 q7
  have eo : D.owner.val = j := ej
  have en' : nats D.numbers.val = ownOf c.plan j := en
  have e1 : nuWires D = [s.nu.val] := by simp [nuWires, es]
  have e2 : leafWires c8.plan D = numberWires c8.plan D ++ [s.nu_bits.val, s.quotients.val] := by simp [leafWires, es]
  have e5 : listMask c8.plan D = am.val := by simp [listMask, q7]
  have e6 : listWire c8.plan D = x2.1.val := by simp [listWire, q7]
  have nw : ∀ w ∈ numberWires c8.plan D, Stays c8 w after ∧ Knows c8.plan w j := by
    intro w hw
    simp only [numberWires, en', eA, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨l, hl, b, hb', rfl⟩ := hw
    obtain ⟨-, o2, o3⟩ := own_mem hl
    obtain ⟨u1, -, u3⟩ := (r0.numbers _ o2).2.2.1 b hb'
    exact ⟨(Stays.of g0 nb u1 (hb _ o2 b hb')).mono g0 e08, e08.knows u1.1 (o3 ▸ u3)⟩
  have lw : leafWords c8.plan D = wordsOf c.plan j := by
    simp only [leafWords, e2, List.map_append, List.sum_append, List.map_cons, List.map_nil, S.bits.1.wire.2.2, S.bits.2.wire.2.2,
      numberWires, en', eA, List.map_flatMap, wordsOf]
    rw [List.flatMap_def, List.sum_flatten, List.map_map, Nat.add_comm]
    refine congrArg₂ _ rfl (congrArg _ (List.map_congr_left fun l hl => ?_))
    obtain ⟨-, o2, -⟩ := own_mem hl
    rw [Function.comp, List.map_map, List.map_congr_left (g := fun _ => ((c.plan.numbers.val[l]!).count.val + 63) / 64), List.map_const',
      List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    intro b hb'
    obtain ⟨u1, u2, -⟩ := (r0.numbers _ o2).2.2.1 b hb'
    simp only [Function.comp, e08.node u1.1, u2.2.2]
  have d48 : depthOf c.plan j ≤ 48 := depth_le (by
    have := words_le (P := c.plan) (j := j) (A := 2 ^ 14) (B := 2 ^ 27)
      (fun l hl => (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨l, hl, rfl⟩)).trans (small.trans (by norm_num))) (by omega)
    omega)
  have ln : D.numbers.val.length = (ownOf c.plan j).length := by rw [← en', nats, List.length_map]
  have hl : (ownOf c.plan j).length ≤ c.plan.numbers.val.length := (List.length_filter_le ..).trans (by simp)
  have edd : D.depth.val = depthOf c.plan j := ed
  refine ⟨⟨⟨fun e => own ok0 (by rw [← en', e]; rfl), by rw [ln, cap]; omega, fun l hl => ?_, by rw [en', eA]; exact small⟩,
    ?_, by rw [es, List.forall_mem_singleton, SumsOk, hs0]; exact ⟨S.nu.1.wire, S.note.1, S.bits.1.wire, S.bits.2.wire, S.bits.1.slot,
      S.bits.2.slot⟩, ⟨by rw [lw, edd]; rfl, edd ▸ d48⟩,
    ⟨q5, by rw [q7]; rfl, by rw [q7]; rfl, by rw [q7, edd]; exact ed2⟩,
    e68.isGiven i3, e68.isGiven i4, e68.isGiven i5, by rw [e08.ext.fixed.1]; exact e68.isGiven i6⟩,
    by rw [e1, List.forall_mem_singleton]; exact ⟨S.nu.1.stays, S.nu.2⟩, fun w hw => (nw w hw).1, fun w hw => ?_, fun w hw => ?_,
    ⟨e5 ▸ am1.trans_le e28.nodes.length_le, e6 ▸ m2.has.1.trans_le e28.nodes.length_le⟩, 
    by rw [es, List.forall_mem_singleton]; exact S.note.2, by rw [q7]; exact er⟩
  · rw [ez]; exact (own_mem (j := j) (by rw [← en']; exact List.mem_map.2 ⟨l, hl, rfl⟩)).1
  · have z : ∀ l ∈ ownOf c.plan j, (c.plan.numbers.val[l]!).modulus.val = 0 := fun l hl => (h.1.numbers _ (own_mem hl).2.1).1
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (own ok0)
    rw [es, en', eA, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨l, hl, z l hl⟩), List.filter_cons_of_neg,
      List.map_singleton, hs0]
    · rfl
    · simp only [decide_eq_true_eq]; rintro ⟨l, hl, e⟩; rw [z l hl] at e; cases e
  · simp only [e2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl
    exacts [(nw w hw).1.le (by omega), S.bits.1.stays.le (by omega), S.bits.2.stays]
  · simp only [e1, e2, e5, e6, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [eo]
    rcases hw with rfl | rfl | rfl | hw | rfl | rfl
    · exact S.nu.1.knows
    · exact e28.knows am1 (by rw [Knows, am2]; exact one_word_bit hj)
    · exact e28.knows m2.has.1 (by rw [Knows, m2.node]; exact one_word_bit hj)
    exacts [(nw w hw).2, S.bits.1.knows, S.bits.2.knows]

end Refine.SeedEngine.Batch.Build
