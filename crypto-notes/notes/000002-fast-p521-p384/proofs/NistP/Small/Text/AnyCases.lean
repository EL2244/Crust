import NistP.Small.Text.Any
import NistP.Small.Text.Choice
/-! # What the theorems for all values of cpu and all lengths take for granted of their cases -/
namespace NistP.Small.Text
variable [Routines]
open Isa NistP.Edge Expect NistP.SmallBase.Trace
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p}

theorem number_inj : ∀ {a b : List W}, a.length = b.length → number a = number b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, l, e => by
    simp only [number] at e
    have := x.isLt; have := y.isLt
    rw [BitVec.eq_of_toNat_eq (show x.toNat = y.toNat by omega), number_inj (by simpa using l) (show number a = number b by omega)]

theorem beNat_zeros {h : Bytes} : ∀ {z}, beNat (.replicate z 0 ++ h) = beNat h
  | 0 => rfl
  | z + 1 => by rw [List.replicate_succ, List.cons_append, ← List.singleton_append, beNat_append, beNat_zeros]; simp [show beNat [0] = 0 from rfl]

theorem digest_value {n} {h : Bytes} {ι x y} (c : Computes C D R X (100 + n) x y) (e : ι 0 = values h) (l : h.length = n) (g : ∀ g ∈ D.givenOf (100 + n), g.Holds X ι x) :
    number (words y [0]) = 0 ∧ number (words y (List.range' 1 9)) = beNat h := by
  obtain ⟨vs, a, b⟩ := (c ι g).1 [[0], [beNat h]] fun ι' q => by
    have := load_real (R := R) (K := { D.consts with size := n }) (ι := ι') (h := 0) ((q 0 (by decide)).trans e) l
    simp only [load] at this
    simp only [treeOf, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left, this]
    exact ⟨fine_real, by simp [all_real, status_real, ones]⟩
  simp only [Dump.wantOf, show ¬ 100 + n < 100 by omega, if_false] at a
  obtain _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ := a
  simp only [Arg.Holds, Format.has, if_true, List.map, List.cons.injEq] at a1 a2 b
  exact ⟨by simpa [a1] using b.1, by simpa [a2] using b.2.1⟩

/-- STATUS: the run that reads a digest gives what the run on the digest with zeros before it gives, whatever the other words are. -/
theorem digest_same {Y f} (O : Obeys Y C D R X f) {n z} (le : z + n ≤ D.form.size) {h : Bytes} (l : h.length = n) {ι ι' x x'} (e : ι 0 = values h) (e' : ι' 0 = values (.replicate z 0 ++ h))
    (g : ∀ g ∈ D.givenOf (100 + n), g.Holds X ι x) (g' : ∀ g ∈ D.givenOf (100 + (z + n)), g.Holds X ι' x') : f (100 + n) x = f (100 + (z + n)) x' := by
  have m (k) (hk : k ≤ D.form.size) : 100 + k ∈ D.numbers := by simp only [Dump.numbers, List.mem_append, List.mem_range'_1]; omega
  have r (k) : (D.runOf (100 + k)).results = 10 := by rw [Dump.runOf, if_neg (by omega)]; show 1 + cellsOf 0 + (List.range' _ 9).length = 10; simp [cellsOf]
  obtain ⟨c, s⟩ := (O _ (m n (by omega))).2 x
  obtain ⟨c', s'⟩ := (O _ (m _ le)).2 x'
  have a := digest_value c e l g
  have b := digest_value c' e' (by simp [l]) g'
  rw [beNat_zeros] at b
  have all {y : List W} (q : y.length = 10) : y = words y [0] ++ words y (List.range' 1 9) := by
    match y, q with | [_, _, _, _, _, _, _, _, _, _], _ => rfl
  rw [all (s.trans (r _)), all (s'.trans (r _)), number_inj (by simp [words]) (a.1.trans b.1.symm), number_inj (by simp [words]) (a.2.trans b.2.symm)]

/-- The bits of cpu on which a function branches once the bits m have chosen the field: TUNED. -/
def further (_wide _a : ℕ) : List ℕ := [65536]
def branching (wide a m : ℕ) : ℕ := (further wide a).foldl (· ||| ·) m
def valued (wide a m v : ℕ) : List ℕ := (further wide a).foldl (fun l b => if m &&& b = 0 then l.flatMap fun x => [x, x + b] else l) [v]
/-- The number of a field, the bits that choose it, and their values; TUNED is off where it could choose routines.  The portable field is last. -/
def x86Fields (wide : ℕ) : List (ℕ × ℕ × List ℕ) := 
  [(4, 81921, [1]), (14, 16385, [16385]), (6, 65571, [34]), (2, 65571, [2]), (0, 3, [0])].map fun e => (e.1 + wide, e.2)
def a64Fields (wide : ℕ) : List (ℕ × ℕ × List ℕ) := if wide = 0 then [(8, 67844, [4]), (12, 67844, [260]), (10, 67588, [2052]), (0, 4, [0])] else [(9, 67844, [4, 260]), (11, 67588, [2052]), (1, 4, [0])]
/-- The same with TUNED free -/
def choosing (e : ℕ × ℕ × List ℕ) : List (ℕ × ℕ) := e.2.2.map (e.2.1 % 65536, ·)

theorem passed {cpu M : ℕ} {l : List ℕ} (lt : cpu < 2 ^ 32) (m : M < 2 ^ 32) (k : cpu &&& M ∈ l) : ∃ v ∈ l, cpu &&& (2 ^ 32 - 1 - M) ||| v = cpu := by
  refine ⟨_, k, Nat.eq_of_testBit_eq fun i => ?_⟩
  have t : (2 ^ 32 - 1 - M).testBit i = (decide (i < 32) && !M.testBit i) := by rw [Nat.sub_sub, Nat.add_comm]; exact Nat.testBit_two_pow_sub_succ m i
  simp only [Nat.testBit_or, Nat.testBit_and, t]
  by_cases q : i < 32
  · cases cpu.testBit i <;> cases M.testBit i <;> simp [q]
  · simp [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (show 32 ≤ i by omega)))]

/-- The bits on which anything branches -/
def bits : List ℕ := [0, 1, 2, 5, 8, 11, 14, 16]
def word (s : List ℕ) : ℕ := (s.map (2 ^ ·)).sum
theorem kept_word (cpu : ℕ) : ∃ s ∈ bits.sublists, cpu &&& word bits = word s := by
  refine ⟨bits.filter cpu.testBit, List.mem_sublists.2 List.filter_sublist, ?_⟩
  have h : ∀ s ∈ bits.sublists, ∀ i < 17, (word s).testBit i = s.contains i := by decide +kernel
  have z : ∀ s ∈ bits.sublists, word s < 2 ^ 17 := by decide +kernel
  have m := List.mem_sublists.2 (List.filter_sublist (l := bits) (p := cpu.testBit))
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases q : i < 17
  · rw [Nat.testBit_and, h _ (List.mem_sublists.2 (.refl _)) i q, h _ m i q]; rw [Bool.eq_iff_iff]; simp [and_comm]
  · have p := Nat.pow_le_pow_right (n := 2) (by decide) (show 17 ≤ i by omega)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((z _ (List.mem_sublists.2 (.refl _))).trans_le p), Nat.testBit_lt_two_pow ((z _ m).trans_le p), Bool.and_false]
theorem through {cpu M c : ℕ} (e : cpu &&& word bits = c) (m : word bits &&& M = M) : cpu &&& M = c &&& M := by rw [← e, Nat.and_assoc, m]
theorem bit_through {cpu c : ℕ} (e : cpu &&& word bits = c) (i) (h : (word bits).testBit i = true) : cpu.testBit i = c.testBit i := by rw [← e, Nat.testBit_and, h, Bool.and_true]

/-- cpu chooses the field e. -/
def Chooses' (wide : ℕ) (b : ℕ → Bool) (e : ℕ × ℕ × List ℕ) : Prop := e ∈ x86Fields wide ∧ e.1 = fieldWithout 0 wide b ∨ e ∈ a64Fields wide ∧ e.1 = fieldA64 "" wide b
instance {wide b e} : Decidable (Chooses' wide b e) := by unfold Chooses'; infer_instance
theorem Chooses'.through {cpu c wide e} (q : cpu &&& word bits = c) (h : Chooses' wide cpu.testBit e) : Chooses' wide c.testBit e := by
  have b (i) (h : (word bits).testBit i = true := by decide) := bit_through q i h
  simpa only [Chooses', fieldWithout, fieldA64, ← b 0, ← b 1, ← b 2, ← b 5, ← b 8, ← b 11, ← b 14] using h

/-- STATUS: a value of cpu that chooses a field, without TUNED where that could choose routines, has one of the listed values at the bits of the mask, and the driver then passes it on as it is. -/
theorem cases_cover (cpu : ℕ) (lt : cpu < 2 ^ 32) : ∀ wide < 2, ∀ a < 6, ∀ e, Chooses' wide cpu.testBit e → (e.2.1.testBit 16 → !cpu.testBit 16) →
    ∃ v ∈ e.2.2.flatMap (valued wide a e.2.1), cpu &&& (2 ^ 32 - 1 - branching wide a e.2.1) ||| v = cpu := by
  have key : ∀ s ∈ bits.sublists, ∀ wide < 2, ∀ a < 6, ∀ e ∈ x86Fields wide ++ a64Fields wide, Chooses' wide (word s).testBit e → (e.2.1.testBit 16 → !(word s).testBit 16) →
      word bits &&& branching wide a e.2.1 = branching wide a e.2.1 ∧ branching wide a e.2.1 < 2 ^ 32 ∧ word s &&& branching wide a e.2.1 ∈ e.2.2.flatMap (valued wide a e.2.1) := by
    set_option synthInstance.maxSize 4000 in set_option synthInstance.maxHeartbeats 200000 in decide +kernel
  intro wide hw a ha e he off
  obtain ⟨s, hs, q⟩ := kept_word cpu
  obtain ⟨m, l, k⟩ := key s hs wide hw a ha e (List.mem_append.2 (he.imp (·.1) (·.1))) (he.through q) (bit_through q 16 (by decide) ▸ off)
  exact passed lt l (through q m ▸ k)

/-- STATUS: a value of cpu that chooses a field, with TUNED or without, is among those under which the curves of other fields are refused. -/
theorem others_cover (cpu : ℕ) (lt : cpu < 2 ^ 32) : ∀ wide < 2, ∀ e, Chooses' wide cpu.testBit e → ∃ x ∈ choosing e, cpu &&& (2 ^ 32 - 1 - x.1) ||| x.2 = cpu := by
  have key : ∀ s ∈ bits.sublists, ∀ wide < 2, ∀ e ∈ x86Fields wide ++ a64Fields wide, Chooses' wide (word s).testBit e →
      ∃ x ∈ choosing e, word bits &&& x.1 = x.1 ∧ x.1 < 2 ^ 32 ∧ word s &&& x.1 = x.2 := by
    set_option synthInstance.maxSize 4000 in set_option synthInstance.maxHeartbeats 200000 in decide +kernel
  intro wide hw e he
  obtain ⟨s, hs, q⟩ := kept_word cpu
  obtain ⟨x, hx, m, l, k⟩ := key s hs wide hw e (List.mem_append.2 (he.imp (·.1) (·.1))) (he.through q)
  obtain ⟨v, hv, z⟩ := passed (l := [x.2]) lt l (List.mem_singleton.2 ((through q m).trans k))
  exact ⟨x, hx, List.mem_singleton.1 hv ▸ z⟩

/-- STATUS: the same without assembly, where no bit chooses. -/
theorem long_cover (cpu : ℕ) (lt : cpu < 2 ^ 32) : ∀ wide < 2, ∀ a < 6, ∃ v ∈ valued wide a 0 0, cpu &&& (2 ^ 32 - 1 - branching wide a 0) ||| v = cpu := fun wide hw a ha => by
  have key : ∀ s ∈ bits.sublists, ∀ wide < 2, ∀ a < 6, word bits &&& branching wide a 0 = branching wide a 0 ∧ branching wide a 0 < 2 ^ 32 ∧ word s &&& branching wide a 0 ∈ valued wide a 0 0 := by decide +kernel
  obtain ⟨s, hs, q⟩ := kept_word cpu
  obtain ⟨m, l, k⟩ := key s hs wide hw a ha
  exact passed lt l (through q m ▸ k)

/-- STATUS: every value of cpu chooses one of these fields. -/
theorem fields_cover (b : ℕ → Bool) : ∀ wide < 2, fieldWithout 0 wide b ∈ (x86Fields wide).map (·.1) ∧ fieldA64 "" wide b ∈ (a64Fields wide).map (·.1) := by
  have x : ∀ s ∈ bitsX86.sublists, ∀ wide < 2, fieldWithout 0 wide s.contains ∈ (x86Fields wide).map (·.1) := by decide +kernel
  have a : ∀ s ∈ bitsA64.sublists, ∀ wide < 2, fieldA64 "" wide s.contains ∈ (a64Fields wide).map (·.1) := by decide +kernel
  exact fun w h => ⟨only_x86 0 w b ▸ x _ (List.mem_sublists.2 List.filter_sublist) w h, only_a64 "" w b ▸ a _ (List.mem_sublists.2 List.filter_sublist) w h⟩

end NistP.Small.Text
