import Refine.SeedEngine.Proof.Full.Closed.Sums
/-! # The tree of a dealer -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)
variable [M : Mode] {c d : Program} {m : ℕ}

/-- All rules on one dealer. -/
structure Dealt (c : Program) (r : ℕ) (d : Dealer) : Prop where
  ok : DealerOk c.plan d
  flow : (∀ w ∈ nuWires d, Stays c w 0 ∧ From c.plan w .Source) ∧ (∀ w ∈ numberWires c.plan d, Stays c w r) ∧
    (∀ w ∈ leafWires c.plan d, Stays c w (r + 2)) ∧
    (∀ w ∈ nuWires d ++ listMask c.plan d :: listWire c.plan d :: leafWires c.plan d, Knows c.plan w d.owner.val) ∧
    (listMask c.plan d < c.plan.nodes.val.length ∧ listWire c.plan d < c.plan.nodes.val.length) ∧
    (∀ u ∈ d.sums.val, (step c.plan u.gaps.val).round.val = r + 2) ∧ (step c.plan d.list.val).round.val = r + 4
theorem Dealt.mono (g : Core c) (e : Grown c d) {r x} (h : Dealt c r x) : Dealt d r x := by
  have W := e.wider
  have e1 : numbersAt d.plan = numbersAt c.plan := by funext l; rw [numbersAt, e.same.2.1]; rfl
  have e2 : numberWires d.plan x = numberWires c.plan x := by rw [numberWires, e1]; rfl
  have e3 : leafWires d.plan x = leafWires c.plan x := by rw [leafWires, e2]; rfl
  obtain ⟨f1, f3, f4, f5, f6, f7, f8⟩ := h.flow
  have e4 : leafWords d.plan x = leafWords c.plan x := by
    rw [leafWords, e3, leafWords]
    exact congrArg _ (List.map_congr_left fun w hw => by rw [e.node (f4 w hw).1.lt])
  have e5 := (e.step h.ok.list.1).2
  have e6 : listMask d.plan x = listMask c.plan x := by rw [listMask, e5]; rfl
  have e7 : listWire d.plan x = listWire c.plan x := by rw [listWire, e5]; rfl
  obtain ⟨r1, r2, r3, r4⟩ := h.ok.rows
  refine ⟨⟨by rw [e1, e.same.2.1]; exact h.ok.numbers, by rw [e1]; exact h.ok.moduli, fun u hu => ?_, by rw [e4]; exact h.ok.depth,
    e.isPlace h.ok.list, e.isGiven r1, e.isGiven r2, e.isGiven r3, by rw [W.terms]; exact e.isGiven r4⟩,
    fun w hw => ⟨(f1 w hw).1.mono g e, From.mono g e (f1 w hw).1.1.lt (f1 w hw).2⟩, ?_, ?_, ?_, ?_,
    fun u hu => by rw [(e.step (h.ok.sums u hu).2.1.1).2]; exact f7 u hu, by rwa [e5]⟩
  · obtain ⟨s3, s4, b1, b2, b3, b4⟩ := h.ok.sums u hu
    exact ⟨W.isWire s3, e.isPlace s4, W.isWire b1, W.isWire b2, by rwa [e.node b1.1], by rwa [e.node b2.1]⟩
  · rw [e2]; exact fun w hw => (f3 w hw).mono g e
  · rw [e3]; exact fun w hw => (f4 w hw).mono g e
  · rw [e3, e6, e7]
    intro w hw
    refine (W.knows ?_).2 (f5 w hw)
    simp only [List.mem_append, List.mem_cons] at hw
    rcases hw with hw | rfl | rfl | hw
    exacts [(f1 w hw).1.1.lt, f6.1, f6.2, (f4 w hw).1.lt]
  · rw [e6, e7]; exact ⟨f6.1.trans_le W.nodes, f6.2.trans_le W.nodes⟩

/-- The numbers and the sums of dealer j, the words of its leaves and the depth of its tree. -/
def ownOf (P : Plan) (j : ℕ) : List ℕ := (List.range P.numbers.val.length).filter fun l => (P.numbers.val[l]!).owner.val = j
def sumsOf (all : List (ℕ × Sums)) (j : ℕ) : List Sums := (all.filter (·.1 = j)).map (·.2)
def baseOf (l : List Sums) : ℕ := (l.map fun s => if s.modulus.val = 0 then 11 else 14).sum
def leavesOf (P : Plan) (j : ℕ) : ℕ := ((ownOf P j).map fun l => upto (P.numbers.val[l]!).count.val 64 * (P.numbers.val[l]!).bits.val.length).sum
def depthOf (P : Plan) (all : List (ℕ × Sums)) (j : ℕ) : ℕ := Nat.clog 2 (64 * (baseOf (sumsOf all j) + leavesOf P j))
theorem own_mem {P : Plan} {j l : ℕ} (h : l ∈ ownOf P j) : l < P.numbers.val.length ∧ P.numbers.val[l]! ∈ P.numbers.val ∧
    (P.numbers.val[l]!).owner.val = j := by
  obtain ⟨a, b⟩ := List.mem_filter.1 h
  have a := List.mem_range.1 a
  exact ⟨a, mem_get a, by simpa using b⟩
theorem baseOf_le (l : List Sums) : baseOf l ≤ 14 * l.length := by
  induction l with
  | nil => simp [baseOf]
  | cons x l ih => unfold baseOf at *; simp only [List.map_cons, List.sum_cons, List.length_cons]; split <;> omega
/-- The words of the leaves, if all counts are at most 64 A. -/
theorem leaves_le {P : Plan} {j A B : ℕ} (h1 : ∀ l ∈ ownOf P j, (P.numbers.val[l]!).count.val ≤ 64 * A)
    (h2 : (P.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum ≤ 16 * B) : leavesOf P j ≤ A * B := by
  have a : leavesOf P j ≤ ((ownOf P j).map fun l => A * (P.numbers.val[l]!).bits.val.length).sum :=
    List.sum_le_sum fun l hl => Nat.mul_le_mul_right _ (by have := h1 l hl; unfold upto; omega)
  have b := Code.sum_among P.numbers.val (fun x => x.bits.val.length) (l := ownOf P j) (List.nodup_range.filter _) fun l hl => (own_mem hl).1
  have d : (P.numbers.val.map fun x => 16 * x.bits.val.length).sum ≤ (P.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum :=
    List.sum_le_sum fun _ _ => Nat.le_succ _
  rw [List.sum_map_mul_left] at a d
  exact a.trans (Nat.mul_le_mul_left _ (by omega))
theorem depth_le {P : Plan} {all j k} (h : 64 * (baseOf (sumsOf all j) + leavesOf P j) ≤ 2 ^ k) : depthOf P all j ≤ k :=
  (Nat.clog_le_iff_le_pow (by norm_num)).2 h
theorem dealer_eq (after : ℕ) (all : List (ℕ × Sums)) (j : ℕ) (c : Program) : dealer after all j c =
    let d := word (depthOf c.plan all j)
    let r := word (after + 4)
    let c1 := Build.need c (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)
    let c2 := (masked (bare r (.Input (word j)) .K (word (depthOf c.plan all j * (depthOf c.plan all j + 1))) (one (word j)))
      (.Known (word j) 0#u32) (one (word j)) c1).2
    let a := given .K d r 0#u32 c2
    let b := given .K d r 0#u32 a.2
    let e := given .K d r 0#u32 b.2
    let z := given .K c.plan.terms.slots r 0#u32 e.2
    let c7 := addRow ⟨.K, d, ⟨vec [(a.1, b.1)], none, none⟩, some e.1, none, some 0#usize, Build.ruled 4, none, vec [], 0#usize⟩ z.2
    (⟨word j, vec ((ownOf c.plan j).map word), vec (sumsOf all j), d, word c.plan.steps.val.length, a.1, b.1, e.1, z.1⟩,
      addRow ⟨.K, 1#usize, lone (some z.1), none, none, none, Build.ruled 5, none, vec [], 0#usize⟩ c7) := rfl
theorem Made.isGiven {w : Wire} {k r : Usize} {U o s z} (h : Made c d w ⟨.K, k, r, U, o, s, z, .Given⟩) :
    IsGiven d.plan w.val k.val := ⟨h.isWire, by rw [h.node]⟩
theorem sums_words {l : List Sums} {r j} (h : ∀ s ∈ l, Summed c r j s) :
    ((l.flatMap fun u => [u.nu_bits.val, u.quotients.val]).map fun w => ((node c.plan w).count.val + 63) / 64).sum = baseOf l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have S := h s (by simp)
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun t ht => h t (by simp [ht])]
    simp only [baseOf, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, S.bits.1.wire.2.2, S.bits.2.wire.2.2, widthN, widthK, sumCount]
    split <;> rfl

theorem dealer_atom (h : Good c m) (hm : m + 20000 < 2 ^ 32 - 2 ^ 22) {after j : ℕ} {all : List (ℕ × Sums)} (ha : after + 4 ≤ m) (h64 : 64 ≤ m)
    (hj : j < 32) (hall : all.length ≤ 64) (nb : NoBlind c) (hn : (c.plan.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum ≤ 2 ^ 31)
    (own : c.refused = false → ownOf c.plan j ≠ []) (hb : ∀ x ∈ c.plan.numbers.val, ∀ b ∈ x.bits.val, (node c.plan b.1.val).ready.val ≤ after)
    (h1 : 1 ≤ after) (hs0 : c.refused = false → (sumsOf all j).map (·.modulus.val) =
      [0, 1].filter fun k => ∃ l ∈ ownOf c.plan j, (c.plan.numbers.val[l]!).modulus.val = k)
    (hx : c.refused = false → ∀ s ∈ sumsOf all j, Summed c after j s) : let r := dealer after all j c
    Atom c r.2 (m + 20000) ∧ NoBlind r.2 ∧ (nats r.1.numbers.val = ownOf c.plan j ∧ r.1.owner = word j) ∧
      (r.2.refused = false → Dealt r.2 after r.1) := by
  have ls : (sumsOf all j).length ≤ 64 := by rw [sumsOf, List.length_map]; exact (List.length_filter_le ..).trans hall
  have bs := baseOf_le (sumsOf all j)
  have hd : depthOf c.plan all j ≤ 61 := depth_le (by
    have := leaves_le (P := c.plan) (j := j) (A := 2 ^ 26) (B := 2 ^ 27)
      (fun l hl => by have := (h.1.numbers _ (own_mem hl).2.1).2.1; omega) (by omega)
    omega)
  have hd2 : depthOf c.plan all j * (depthOf c.plan all j + 1) ≤ 61 * 62 := Nat.mul_le_mul hd (by omega)
  have ed : (word (depthOf c.plan all j)).val = depthOf c.plan all j := word_val (by omega)
  have ed2 : (word (depthOf c.plan all j * (depthOf c.plan all j + 1))).val = _ := word_val (by omega)
  have er : (word (after + 4)).val = after + 4 := word_val (by omega)
  have ej : (word j).val = j := word_val (by omega)
  have hsl : 1 ≤ c.plan.terms.slots.val ∧ c.plan.terms.slots.val ≤ 16 := ⟨h.1.terms.2.2.2.2.1, h.1.slots_le.1⟩
  have hN := h.1.numbers_le
  have hl : (ownOf c.plan j).length ≤ c.plan.numbers.val.length := (List.length_filter_le ..).trans (by simp)
  have en : nats (vec ((ownOf c.plan j).map word)).val = ownOf c.plan j := nats_words (by omega) fun l x => by have := (own_mem x).1; omega
  rw [dealer_eq]
  dsimp only
  have a1 := need_atom h (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)
  have ok1 := need_refused c (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)
  have nb1 := nb.same a1.grown rfl
  have p1 : (Build.need c (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)).plan = c.plan := rfl
  generalize Build.need c _ = c1 at *
  obtain ⟨a2, -, nb2, pl, m2, am1, am2⟩ := masked_atom a1.good (m := m + 19000) (by omega) (kind := .Input (word j)) (ring := .K)
    (count := word (depthOf c.plan all j * (depthOf c.plan all j + 1))) (round := word (after + 4)) (U := one (word j)) (known := one (word j))
    (family := .Known (word j) 0#u32) served_k (by simp only [room, Build.room, ed2]; simp; omega) (by omega)
    (.inl ⟨_, rfl, rfl, rfl, rfl, by simp [ShortRing]⟩)
  have nb2 := nb2 _ (.inr rfl) nb1
  have ev2 : (masked (bare (word (after + 4)) (.Input (word j)) .K (word (depthOf c.plan all j * (depthOf c.plan all j + 1))) (one (word j)))
    (.Known (word j) 0#u32) (one (word j)) c1).1 = word (c1.plan.nodes.val.length + 1) := rfl
  generalize masked _ _ _ c1 = x2 at *
  obtain ⟨a3, s3, g3, m3⟩ := given_atom a2.good (m := m + 19001) (by omega) (count := word (depthOf c.plan all j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x2.2 = x3 at *
  obtain ⟨a4, s4, g4, m4⟩ := given_atom a3.good (m := m + 19002) (by omega) (count := word (depthOf c.plan all j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x3.2 = x4 at *
  obtain ⟨a5, s5, g5, m5⟩ := given_atom a4.good (m := m + 19003) (by omega) (count := word (depthOf c.plan all j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x4.2 = x5 at *
  obtain ⟨a6, s6, g6, m6⟩ := given_atom a5.good (m := m + 19004) (by omega) (count := c.plan.terms.slots) (ready := word (after + 4))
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
  have fw2 : formWires (lone (some x6.1)) = [x6.1.val] := by simp [formWires, lone]
  have t6 : x6.2.plan.terms = c.plan.terms := e06.wider.terms
  have late {y : Program} (e : x6.2.plan.steps.val ⊆ y.plan.steps.val) : after + 4 ≤ reach y := by
    have := round_le_reach (c := y) (e (mem_get q3)) fun v => by
      show (step x6.2.plan _).kind ≠ _
      rw [q4, q2]; simp [maskedStep, bare]
    rwa [show x6.2.plan.steps.val[c1.plan.steps.val.length]! = _ from q4.trans q2, maskedStep, bare, er] at this
  have a7 := line_atom a6.good (m := m + 19200) (by omega)
    (L := ⟨.K, word (depthOf c.plan all j), ⟨vec [(x3.1, x4.1)], none, none⟩, some x5.1, none, some 0#usize, Build.ruled 4, none, vec [], 0#usize⟩)
    (by simp only [ev, ed, List.length_singleton, joinedOf, Option.elim]; omega)
    ⟨served_k, rfl, fun _ => by simp [fw], by simpa [lineWires, fw, nats] using ⟨i3.1.1, i4.1.1, i5.1.1⟩, nofun, by simp⟩ fun ok => by
      refine ⟨fun w hw => ?_, nofun, by simp, ⟨by show 0 < x6.2.plan.terms.slots.val; rw [t6]; omega, served_k.form, by simp [starWires],
        fun z => nomatch z.symm.trans (a6.good.2 ok).2.2.1⟩, fun _ => rfl,
        ⟨nofun, by simp [ev, cap], ?_⟩, ?_, nofun⟩
      · have : w = x3.1.val ∨ w = x4.1.val ∨ w = x5.1.val := by simpa [lineWires, fw, nats] using hw
        refine ⟨?_, le_trans ?_ (late (List.Subset.refl _))⟩
        · rcases this with rfl | rfl | rfl
          exacts [e36.holds.has _ (m3.has (e36.refused ok)), e46.holds.has _ (m4.has (e46.refused ok)), a6.grown.holds.has _ (m5.has (a6.ok ok))]
        · show (node x6.2.plan w).ready.val ≤ _
          rcases this with rfl | rfl | rfl
          · rw [e36.node m3.new.2, m3.node, er]
          · rw [e46.node m4.new.2, m4.node, er]
          · rw [a6.grown.node m5.new.2, m5.node, er]
      · simp only [fw, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl)
        exacts [i3.1, i4.1]
      · rintro _ ⟨⟩; exact ⟨i5.1, rfl, fun ⟨_, z⟩ => nomatch z⟩
  have n7 : ∀ L, (addRow L x6.2).plan.regions = x6.2.plan.regions := fun _ => rfl
  specialize n7 ⟨.K, word (depthOf c.plan all j), ⟨vec [(x3.1, x4.1)], none, none⟩, some x5.1, none, some 0#usize, Build.ruled 4, none, vec [], 0#usize⟩
  generalize addRow _ x6.2 = c7 at *
  have i7 := a7.grown.isGiven i6
  have a8 := line_atom a7.good (m := m + 20000) (by omega)
    (L := ⟨.K, 1#usize, lone (some x6.1), none, none, none, Build.ruled 5, none, vec [], 0#usize⟩) (by simp [lone, joinedOf])
    ⟨served_k, rfl, fun _ => by simp [fw2], by simpa [lineWires, fw2, nats] using i7.1.1, nofun, nofun⟩ fun ok => by
      refine ⟨fun w hw => ?_, nofun, by simp, rfl, rfl, by simp [lone], rfl, rfl, x6.1, rfl, ?_, rfl⟩
      · obtain rfl : w = x6.1.val := by simpa [lineWires, fw2, nats] using hw
        refine ⟨a7.grown.holds.has _ (m6.has (a7.ok ok)), le_trans ?_ (late a7.grown.wider.steps.subset)⟩
        show (node c7.plan _).ready.val ≤ _
        rw [a7.grown.node m6.new.2, m6.node, er]
      · have := i7.1
        rw [← t6, ← a7.grown.wider.terms] at this
        exact this
  have n8 : ∀ L, (addRow L c7).plan.regions = c7.plan.regions := fun _ => rfl
  specialize n8 ⟨.K, 1#usize, lone (some x6.1), none, none, none, Build.ruled 5, none, vec [], 0#usize⟩
  generalize addRow _ c7 = c8 at *
  have e68 := a7.grown.trans a8.grown
  have e08 := e06.trans e68
  have e28 := e26.trans e68
  have nb8 : NoBlind c8 := nb2.same e28 (by rw [n8, n7, g6, g5, g4, g3])
  refine ⟨a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans a8)))))), nb8, ⟨en, rfl⟩, fun ok => ?_⟩
  generalize hD : (⟨word j, vec ((ownOf c.plan j).map word), vec (sumsOf all j), word (depthOf c.plan all j), word c.plan.steps.val.length,
    x3.1, x4.1, x5.1, x6.1⟩ : Dealer) = D
  obtain ⟨ok0, small⟩ := ok1.1 ((a2.grown.trans e28).refused ok)
  obtain ⟨g0, r0, -⟩ := h.2 ok0
  have S := fun s hs => (hx ok0 s hs).mono g0 e08
  have ez : c8.plan.numbers = c.plan.numbers := e08.same.2.1
  have eA : numbersAt c8.plan = fun l => c.plan.numbers.val[l]! := by funext l; rw [numbersAt, ez]
  have es : D.sums.val = sumsOf all j := by rw [← hD]; exact vec_val (by omega)
  have el : D.list.val = c1.plan.steps.val.length := by
    rw [p1, ← hD]; exact word_val (by have := h.1.steps_le; omega)
  obtain ⟨q5, q6⟩ := e28.step q1
  have q7 := q6.trans q2
  rw [← el] at q5 q7
  have eo : D.owner = word j := by rw [← hD]
  have en' : nats D.numbers.val = ownOf c.plan j := by rw [← hD]; exact en
  have rm := a1.good.1.room
  have e5 : listMask c8.plan D = c1.plan.nodes.val.length := by rw [listMask, q7]; exact word_val (by omega)
  have e6 : listWire c8.plan D = x2.1.val := by rw [listWire, q7, ev2, maskedStep, none0]; rfl
  have nw : ∀ w ∈ numberWires c8.plan D, Stays c8 w after ∧ Knows c8.plan w j := by
    intro w hw
    simp only [numberWires, en', eA, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨l, hl, b, hb', rfl⟩ := hw
    obtain ⟨-, o2, o3⟩ := own_mem hl
    obtain ⟨u1, -, u3⟩ := (r0.numbers _ o2).2.2.1 b hb'
    exact ⟨(Stays.of g0 (nb ok0) u1 (hb _ o2 b hb')).mono g0 e08, (e08.wider.knows u1.lt).2 (o3 ▸ u3)⟩
  have lw : leafWords c8.plan D = baseOf (sumsOf all j) + leavesOf c.plan j := by
    rw [leafWords, leafWires, es, List.map_append, List.sum_append, sums_words S, Nat.add_comm]
    simp only [numberWires, en', eA, List.map_flatMap, leavesOf]
    rw [List.flatMap_def, List.sum_flatten, List.map_map]
    refine congrArg₂ _ rfl (congrArg _ (List.map_congr_left fun l hl => ?_))
    obtain ⟨-, o2, -⟩ := own_mem hl
    rw [Function.comp, List.map_map, List.map_congr_left (g := fun _ => upto (c.plan.numbers.val[l]!).count.val 64), List.map_const',
      List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    intro b hb'
    obtain ⟨u1, u2, -⟩ := (r0.numbers _ o2).2.2.1 b hb'
    simp only [Function.comp, e08.node u1.lt, u2.2.2]
    rfl
  have d48 : depthOf c.plan all j ≤ 48 := depth_le (by
    have := leaves_le (P := c.plan) (j := j) (A := 2 ^ 14) (B := 2 ^ 27)
      (fun l hl => (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨l, hl, rfl⟩)).trans (small.trans (by norm_num))) (by omega)
    omega)
  have ln : D.numbers.val.length = (ownOf c.plan j).length := by rw [← en', nats, List.length_map]
  have edd : D.depth.val = depthOf c.plan all j := by rw [← hD]; exact ed
  have leaf : ∀ w ∈ leafWires c8.plan D, Stays c8 w (after + 2) ∧ Knows c8.plan w j := fun w hw => by
    simp only [leafWires, es, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | ⟨s, hs, rfl | rfl⟩
    exacts [⟨(nw w hw).1.le (by omega), (nw w hw).2⟩, ⟨(S s hs).bits.1.stays.le (by omega), (S s hs).bits.1.knows⟩,
      ⟨(S s hs).bits.2.stays, (S s hs).bits.2.knows⟩]
  have nu : ∀ w ∈ nuWires D, ∃ s ∈ sumsOf all j, s.nu.val = w := fun w hw => by simpa [nuWires, es] using hw
  refine ⟨⟨⟨fun e => own ok0 (by rw [← en', e]; rfl), by rw [ln, cap]; omega, fun l hl => ?_, by rw [en', eA]; exact small⟩,
    by rw [es, en', eA]; exact hs0 ok0, fun u hu => ?_, ⟨by rw [lw, edd]; rfl, edd ▸ d48⟩,
    ⟨q5, by rw [q7, eo]; rfl, by rw [q7]; rfl, by rw [q7, edd]; exact ed2⟩, ?_⟩, fun w hw => ?_, fun w hw => (nw w hw).1,
    fun w hw => (leaf w hw).1, fun w hw => ?_, ⟨e5 ▸ am1.trans_le e28.wider.nodes, e6 ▸ m2.new.2.trans_le e28.wider.nodes⟩,
    fun u hu => (S u (es ▸ hu)).note.2, by rw [q7]; exact er⟩
  · rw [ez]; exact (own_mem (j := j) (by rw [← en']; exact List.mem_map.2 ⟨l, hl, rfl⟩)).1
  · have y := S u (es ▸ hu)
    exact ⟨y.nu.1.wire, eo ▸ y.note.1, y.bits.1.wire, y.bits.2.wire, y.bits.1.slot, y.bits.2.slot⟩
  · rw [e08.wider.terms, ← hD]
    exact ⟨e68.isGiven i3, e68.isGiven i4, e68.isGiven i5, e68.isGiven i6⟩
  · obtain ⟨s, hs, rfl⟩ := nu w hw
    exact ⟨(S s hs).nu.1.stays, (S s hs).nu.2⟩
  · simp only [e5, e6, List.mem_append, List.mem_cons] at hw
    rw [eo, ej]
    rcases hw with hw | rfl | rfl | hw
    · obtain ⟨s, hs, rfl⟩ := nu w hw
      exact (S s hs).nu.1.knows
    · exact (e28.wider.knows am1).2 (by rw [Knows, am2]; exact one_word_bit hj)
    · exact (e28.wider.knows m2.new.2).2 (by rw [Knows, m2.node]; exact one_word_bit hj)
    · exact (leaf w hw).2

end Refine.SeedEngine.Batch.Full.Closed
