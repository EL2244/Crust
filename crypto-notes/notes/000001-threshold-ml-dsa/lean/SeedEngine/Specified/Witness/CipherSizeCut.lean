import SeedEngine.Specified.Witness.SizeStreams
import SeedEngine.Specified.Statement.Cipher

/-! # The engine as specified at its sizes: the blocks of one long stream

Each of the three streams of a seed is cut into the strings of its entries. Its main blocks are those that hold the first string of an entry. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)
open List (finRange)

theorem position_where {ι : Type} [Fintype ι] (kind : ι → Lane) (home : ι → Fin 3) (main : Fin 3 → List (Cell ι)) {M : ℕ}
    (fit : ∀ k, (main k ++ rest kind).length ≤ M) (i s β γ) :
    (position kind home main fit ⟨i, s, β⟩).2.1 = (position kind home main fit ⟨i, s, γ⟩).2.1 := by
  unfold position
  dsimp only
  split_ifs <;> rfl

theorem position_first {ι : Type} [Fintype ι] (kind : ι → Lane) (home : ι → Fin 3) (main : Fin 3 → List (Cell ι)) {M : ℕ}
    (fit : ∀ k, (main k ++ rest kind).length ≤ M) (i β) :
    (position kind home main fit ⟨i, 0, β⟩).2.1 = .inl ⟨cellOf kind (main (home i)) i, cellOf_lt kind main fit _ i⟩ := rfl

theorem position_spare {ι : Type} [Fintype ι] (kind : ι → Lane) (home : ι → Fin 3) (main : Fin 3 → List (Cell ι)) {M : ℕ}
    (fit : ∀ k, (main k ++ rest kind).length ≤ M) (i s β) (h : s.val ≠ 0) :
    ∃ y, (position kind home main fit ⟨i, s, β⟩).2.1 = .inr y := by
  unfold position
  dsimp only
  rw [dif_neg h]
  exact ⟨_, rfl⟩

/-- The first `n` blocks of a stream. -/
def firstBlocks (n : ℕ) : Finset (Fin blockCount) :=
  (univ.filter fun j : Fin (2 ^ 15) => j.val < n).image fun j => blockList (.inl j)

theorem card_firstBlocks (n : ℕ) : #(firstBlocks n) ≤ n :=
  card_image_le.trans ((card_le_card_of_injOn (t := range n) Fin.val (fun _ h => mem_range.2 (mem_filter.1 h).2)
    Fin.val_injective.injOn).trans_eq (card_range n))

theorem spare_notMem (n : ℕ) (y) : blockList (.inr y) ∉ firstBlocks n := fun h => by
  obtain ⟨j, -, e⟩ := mem_image.1 h
  cases blockList.injective e

theorem blockPlace_inl (c : Fin (2 ^ 15 * 4)) : (blockPlace (.inl c)).1 = blockList (.inl c.divNat) := rfl
theorem blockPlace_inr (y) : ∃ z, (blockPlace (.inr y)).1 = blockList (.inr z) := ⟨_, rfl⟩

variable (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) [few : Fact (Z.N ≤ 31)]

theorem length_front' (k) : (front Z pick k).length ≤ ![960, 37890, 2130] k := by
  have := few.out
  have room (m : Bool) (b : ℕ) : b / (resLane m).room ≤ b := Nat.div_le_self ..
  fin_cases k
  · show _ ≤ 960
    have a := length_flatMap_le (finRange Z.N) _ 5 fun j _ => length_piece .bit ((finRange 3).map fun i => (.inl ⟨j, i⟩ : (seedCode Z).ι))
      (b := 3) (by simp)
    have b := length_flatMap_le (finRange Z.N) _ 25 fun j _ => (length_piece (resLane (pick j)) ((sumsOf Z (pick j)).map fun t =>
      (.inr (.inl (.inl ⟨j, t, ()⟩)) : (seedCode Z).ι)) (b := 20) (by simpa using length_sumsOf Z _)).trans (Nat.add_le_add_right (room ..) 5)
    have c := length_piece .bit ([false, true].flatMap fun b => (finRange 256).map fun i =>
      (.inr (.inl (.inr (.inl ⟨b, i⟩))) : (seedCode Z).ι)) (length_flatMap_le _ _ 256 fun _ _ => by rw [List.length_map, List.length_finRange])
    rw [List.length_finRange] at a b
    exact (List.length_append.trans (congrArg (· + _) List.length_append)).trans_le
      ((add_le_add (add_le_add a b) c).trans (by simp only [Lane.room, List.length_cons, List.length_nil]; omega))
  · show _ ≤ 37890
    have a := length_flatMap_le (finRange Z.N) (dealerMasks Z pick) 1200 fun j _ => by
      refine (length_region _).trans ?_
      rw [List.length_append, List.length_append]
      refine (Nat.add_le_add_right (add_le_add (add_le_add (length_wire ..) (length_wire ..)) (length_wire ..)) 3).trans ?_
      have s := length_sumsOf Z (pick j)
      refine (Nat.add_le_add_right (add_le_add (add_le_add
        (Nat.add_le_add_right (Nat.div_le_div_right (length_flatMap_le _ _ 23 fun t _ => ?_)) 2)
        (Nat.add_le_add_right (Nat.div_le_div_right (length_flatMap_le _ _ 43 fun t _ => ?_)) 2))
        (Nat.add_le_add_right (Nat.div_le_div_right (length_flatMap_le _ _ 512 fun t _ => ?_)) 2)) 3).trans ?_
      · rw [List.length_map, List.length_finRange]; exact (by decide : ∀ m : Bool, (pair.modulus m).nbits ≤ 23) t.1
      · rw [List.length_map, List.length_finRange]; exact (by decide : ∀ m : Bool, (pair.modulus m).kbits ≤ 43) t.1
      · simp only [List.length_map, List.length_append, List.length_finRange, le_refl]
      · simp only [List.length_finRange, Lane.room, show parts 11 = 66 from rfl]; omega
    rw [List.length_finRange] at a
    refine List.length_append.trans_le ((add_le_add a (length_piece _ _ (b := 6 * (14 * 256) + 256) ?_)).trans ?_)
    · rw [List.length_append, List.length_map, List.length_finRange]
      refine Nat.add_le_add_right ((length_flatMap_le _ _ (14 * 256) fun _ _ => (length_flatMap_le _ _ 256 fun _ _ => ?_).trans ?_).trans ?_) _
      all_goals simp only [List.length_map, List.length_finRange, le_refl]
    · simp only [Lane.room]; omega
  · show _ ≤ 2130
    refine List.length_append.trans_le ((add_le_add (length_piece _ _ (b := Z.N * 512) ?_)
      (length_flatMap_le _ _ (Z.N * 26 + 5) fun m _ => ?_)).trans ?_)
    · refine (length_flatMap_le _ _ 512 fun _ _ => (length_flatMap_le _ _ 256 fun _ _ => ?_).trans ?_).trans ?_
      all_goals simp only [List.length_map, List.length_finRange, List.length_cons, List.length_nil, le_refl]
    · split_ifs
      · refine (length_piece _ _ (b := Z.N * 26) ((length_flatMap_le _ _ 26 fun _ _ => ?_).trans ?_)).trans
          (Nat.add_le_add_right (room ..) 5)
        · rw [List.length_map, List.length_finRange]; cases m <;> decide
        · rw [List.length_finRange]
      · exact Nat.zero_le _
    · simp only [Lane.room, List.length_cons, List.length_nil]; omega

/-- The number of main blocks of sources, masks and blinds. Each adds room for all entries of the table to the cells of its own stream. -/
def mainBlocks : Fin 3 → ℕ := ![11200, 20400, 11500]

theorem fit' (k) : (front Z pick k ++ rest (seedCode Z).kind).length ≤ 4 * mainBlocks k := by
  have a := length_front' Z pick k
  have b := length_rest (seedCode Z).kind
  have c := tallies Z
  rw [← Coded.tally_eq, ← Coded.tally_eq, ← Coded.tally_eq] at b
  rw [List.length_append]
  have d : ![960, 37890, 2130] k + 43710 ≤ 4 * mainBlocks k := by fin_cases k <;> decide
  omega

/-- The places of all bits of strings in the three streams of blocks. -/
abbrev places := seedPlaces Z pick (M := 2 ^ 15 * 4) (by norm_num) blockPlace

/-- The entries of stream `k`. -/
@[reducible] def homeCode (k : Fin 3) : Laned ((i : {i // home Z i = k}) → ZMod ((seedCode Z).kind i).m) :=
  ⟨{i // home Z i = k}, fun i => (seedCode Z).kind i, .refl _⟩

/-- The places of their bits in this stream. -/
def homePlaces (k : Fin 3) : Bits (homeCode Z k).kind ↪ (Fin blockCount × Fin 4) × Fin 32 :=
  ⟨fun x => (places Z pick ⟨x.1.1, x.2⟩).2, by
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩ h
    have e := (places Z pick).injective (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) (Prod.ext (hi.trans hj.symm) h)
    cases e
    rfl⟩

/-- The bits of one stream of blocks. -/
def streamBits : (Fin blockCount → Block) ≃ ((Fin blockCount × Fin 4) × Fin 32 → Fin 2) :=
  (Equiv.piCongrRight fun _ => cells 4).trans ((Equiv.curry _ _ _).symm.trans (Equiv.curry _ _ _).symm)

theorem bits_pos (a : Lane) : 0 < a.bits := by cases a <;> decide

/-- The strings of stream `k` in its blocks. -/
def strung (k : Fin 3) : Strung (Fin blockCount) Block {i // home Z i = k} (fun i => ((seedCode Z).kind i).bits)
    fun i => ((seedCode Z).kind i).spares where
  Rest := {x // ¬ x ∈ Set.range (homePlaces Z pick k)} → Fin 2
  cut := cutAt (homeCode Z k) streamBits (homePlaces Z pick k)
  place i s := (homePlaces Z pick k ⟨i, s, ⟨0, bits_pos _⟩⟩).1.1
  pick i s v := finFunctionFinEquiv fun β => cells 4 v (homePlaces Z pick k ⟨i, s, β⟩).1.2 (homePlaces Z pick k ⟨i, s, β⟩).2
  inside t i s := by
    refine congrArg finFunctionFinEquiv (funext fun β => ?_)
    have e : (homePlaces Z pick k ⟨i, s, β⟩).1.1 = (homePlaces Z pick k ⟨i, s, ⟨0, bits_pos _⟩⟩).1.1 :=
      congrArg (fun w => (blockPlace w).1) (position_where _ _ _ (fun k => (fit Z pick k).trans (by norm_num)) i.1 s β _)
    rw [← e]
    rfl
  main := firstBlocks (mainBlocks k)
  first i := by
    obtain ⟨i, rfl⟩ := i
    refine mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, ?_⟩, (blockPlace_inl ⟨cellOf (seedCode Z).kind (front Z pick (home Z i)) i, _⟩).symm⟩
    obtain ⟨_, h, _⟩ := stands (seedCode Z).kind (front Z pick (home Z i)) i
    have lt := (List.getElem?_eq_some_iff.1 h).1.trans_le (fit' Z pick (home Z i))
    show _ / 4 < _
    exact Nat.div_lt_of_lt_mul lt

/-- The strings of an entry in the three streams are those in its own stream. -/
theorem strings_home {R : Type} [Unique R] (t : R × (Fin 3 → Fin blockCount → Block)) (i) :
    stringsAt (seedCode Z) ((Equiv.uniqueProd _ _).trans (allBits blockCount 4)) (places Z pick) t i =
      ((strung Z pick (home Z i)).cut (t.2 (home Z i))).1 ⟨i, rfl⟩ := rfl

end SeedEngine.Specified.Witness.Size
