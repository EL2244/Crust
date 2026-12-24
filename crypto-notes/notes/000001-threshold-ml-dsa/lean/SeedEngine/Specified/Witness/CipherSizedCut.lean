import SeedEngine.Specified.Witness.CipherSizeForm
import SeedEngine.Specified.Witness.Size

/-! # The engine as specified at its sizes: many programs, and the entries that a seed serves

The input of a name decides which modulus each dealer picks, so the profile has many programs with layouts of their own. The seed of a set serves
the entries that the program uses, but for those of owners in the set. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)
open List (finRange)

/-! ## Blocks that hold cells of a kind -/
section Count
variable {A : Type} (p : A → Prop)

/-- The cell `c` of the list is of the kind `p`. -/
def KindAt (l : List A) (c : ℕ) : Prop := ∃ x, l[c]? = some x ∧ p x

/-- The blocks that hold a cell of the kind `p`, for a list of cells that begins at the cell `o`. -/
def blocksOf (o : ℕ) (l : List A) : Finset ℕ := ((range l.length).filter (KindAt p l)).image fun c => (o + c) / 4

theorem blocksOf_append (o : ℕ) (l l' : List A) : blocksOf p o (l ++ l') ⊆ blocksOf p o l ∪ blocksOf p (o + l.length) l' := fun b h => by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 h
  obtain ⟨lt, x, e, k⟩ := mem_filter.1 hc
  rw [mem_range, List.length_append] at lt
  by_cases s : c < l.length
  · exact mem_union_left _ (mem_image.2 ⟨c, mem_filter.2 ⟨mem_range.2 s, x, by rwa [List.getElem?_append_left s] at e, k⟩, rfl⟩)
  · refine mem_union_right _ (mem_image.2 ⟨c - l.length, mem_filter.2 ⟨mem_range.2 (by omega), x, ?_, k⟩, congrArg (· / 4) (by omega)⟩)
    rwa [List.getElem?_append_right (by omega)] at e

theorem card_append (l l' : List A) {a b : ℕ} (h : ∀ o, #(blocksOf p o l) ≤ a) (h' : ∀ o, #(blocksOf p o l') ≤ b) (o) :
    #(blocksOf p o (l ++ l')) ≤ a + b :=
  (card_le_card (blocksOf_append p o l l')).trans ((card_union_le _ _).trans (add_le_add (h _) (h' _)))

theorem card_length (l : List A) {n : ℕ} (h : l.length ≤ n) (o) : #(blocksOf p o l) ≤ n / 4 + 2 := by
  refine (card_le_card (t := Ico (o / 4) (o / 4 + (n / 4 + 2))) fun b hb => ?_).trans (by simp)
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
  have := mem_range.1 (mem_filter.1 hc).1
  rw [mem_Ico]
  omega

theorem card_none (l : List A) (h : ∀ x ∈ l, ¬ p x) (o) : #(blocksOf p o l) ≤ 0 := by
  rw [blocksOf, filter_false_of_mem fun c _ ⟨x, e, k⟩ => h x (List.mem_of_getElem? e) k]
  rfl

theorem card_flatMap {J : Type} (js : List J) (f : J → List A) (a : J → ℕ) (h : ∀ j o, #(blocksOf p o (f j)) ≤ a j) (o) :
    #(blocksOf p o (js.flatMap f)) ≤ (js.map a).sum := by
  induction js generalizing o with
  | nil => exact card_none p _ (by simp) o
  | cons j js ih => exact card_append p _ _ (h j) ih o
end Count

variable (Z : SeedEngine.Witness.Sizes)

/-! ## The profile -/

/-- The modulus that each dealer of a program picks. -/
def pickOf (P : (G Z).Program) (j : Fin Z.N) : Bool := decide (P.under j true)

theorem pickOf_program (pick : Fin Z.N → Bool) : pickOf Z (program Z pick) = pick := funext fun j => by
  cases e : pick j
  exacts [decide_eq_false fun h : true = pick j => by simp [e] at h, decide_eq_true (show true = pick j from e.symm)]

variable (sel : (G Z).Name → Fin Z.N → Bool)

/-- The profile in which the input `x` of a name holds the program with the picks `sel x`. -/
def chosen : (G Z).Profile :=
  { profile Z (fun _ => true) with parse := fun x => some ⟨program Z (sel x), x, fun _ c => c.elim⟩, used := univ }

/-- The matching of each program. -/
def matchings (P : (G Z).Program) : (G Z).Matching := matching Z (pickOf Z P) P

variable [few : Fact (Z.N ≤ 31)]

theorem chosen_ok : (chosen Z sel).Ok (matchings Z) := by
  refine ⟨fun x y hy => ?_, (profile_ok Z fun _ => true).two, ⟨.two, mem_univ _⟩, subset_univ _⟩
  cases hy
  obtain ⟨g, w⟩ := (profile_ok Z (sel x)).good x _ rfl
  rw [matchings, pickOf_program]
  exact ⟨{ g with
    shape := { g.shape with
      link := fun h => ⟨(g.shape.link h).1, (g.shape.link h).2.1, (g.shape.link h).2.2.1, fun _ => mem_univ _⟩
      rings := nofun } }, w⟩

theorem chosen_suffices : Suffices (chosen Z sel) (1 / 2 ^ 260) := by
  obtain ⟨s, a, b⟩ := suffices' Z fun _ => true
  exact ⟨s, a, fun x y h => by cases h; exact b x ⟨program Z fun _ => true, x, fun _ c => c.elim⟩ rfl⟩

/-! ## Served entries -/

/-- The holder to whom an entry is known, or whose inputs it masks. -/
def ownerOf : (seedCode Z).ι → Option (Fin Z.N)
  | .inl ⟨j, _⟩ | .inr (.inl (.inl ⟨j, _⟩)) | .inr (.inl (.inr (.inr (.inl ⟨j, _⟩)))) | .inr (.inl (.inr (.inr (.inr (.inl ⟨j, _⟩)))))
  | .inr (.inl (.inr (.inr (.inr (.inr (.inl ⟨j, _⟩)))))) => some j
  | _ => none

variable (pick : Fin Z.N → Bool) (U : (G Z).Sets)

/-- The program uses the entry, and its owner lies outside `U`. -/
def Served (i : (seedCode Z).ι) : Prop := Held (seedCode Z).kind (front Z pick (home Z i)) i ∧ ∀ j ∈ U.1, ownerOf Z i ≠ some j

/-- The cell holds an entry with no owner in `U`. -/
def Wanted (c : Cell (seedCode Z).ι) : Prop := ∃ π i, c.2 π = some i ∧ ∀ j ∈ U.1, ownerOf Z i ≠ some j

omit few in
theorem not_wanted {j} (hj : j ∈ U.1) {a : Lane} {x : List (seedCode Z).ι} (h : ∀ i ∈ x, ownerOf Z i = some j) :
    ∀ c ∈ wire a x, ¬ Wanted Z U c := by
  rintro c hc ⟨π, i, e, k⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
  exact k j hj (h i (List.mem_of_getElem? e))

omit few in
theorem not_wanted_region {l : List (Cell (seedCode Z).ι)} (h : ∀ c ∈ l, ¬ Wanted Z U c) : ∀ c ∈ region l, ¬ Wanted Z U c := fun c hc => by
  rcases List.mem_append.1 hc with k | k
  · exact h c k
  · obtain rfl := List.eq_of_mem_replicate k
    rintro ⟨π, i, e, -⟩
    cases e

omit few in
theorem sum_outside (a : ℕ) : ((finRange Z.N).map fun j => if j ∈ U.1 then 0 else a).sum = (Z.N - Z.f) * a := by
  rw [← Fin.sum_univ_def, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
  congr 1
  rw [show Z.N - Z.f = #(univ \ U.1) by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, U.2]]
  exact congrArg card (by ext; simp)

/-- A bound on the main blocks of sources, masks and blinds, for `n` holders outside the set. -/
def servedBlocks (n : ℕ) : Fin 3 → ℕ := ![11 * n + 7, 302 * n + 174, 534]

theorem card_served (k o) : #(blocksOf (Wanted Z U) o (front Z pick k)) ≤ servedBlocks (Z.N - Z.f) k := by
  have room (m : Bool) (b : ℕ) : b / (resLane m).room ≤ b := Nat.div_le_self ..
  have one (f : Fin Z.N → List (Cell (seedCode Z).ι)) (n : ℕ) (len : ∀ j, (f j).length ≤ n) (no : ∀ j ∈ U.1, ∀ c ∈ f j, ¬ Wanted Z U c) (o) :
      #(blocksOf (Wanted Z U) o ((finRange Z.N).flatMap f)) ≤ (Z.N - Z.f) * (n / 4 + 2) := by
    refine (card_flatMap _ _ f (fun j => if j ∈ U.1 then 0 else n / 4 + 2) (fun j o => ?_) o).trans_eq (sum_outside Z U _)
    split_ifs with h
    exacts [card_none _ _ (no j h) o, card_length _ _ (len j) o]
  fin_cases k
  · refine (card_append _ _ _ (card_append _ _ _ (one _ 5 (fun j => length_piece .bit _ (b := 3) (by simp)) fun j hj => ?_)
      (one _ 25 (fun j => (length_piece _ _ (b := 20) (by simpa using length_sumsOf Z _)).trans (Nat.add_le_add_right (room ..) 5)) fun j hj => ?_))
      (card_length _ _ (length_piece .bit _ (length_flatMap_le _ _ 256 fun _ _ => by rw [List.length_map, List.length_finRange]))) o).trans ?_
    · exact not_wanted_region Z U (not_wanted Z U hj fun i hi => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hi; rfl)
    · exact not_wanted_region Z U (not_wanted Z U hj fun i hi => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hi; rfl)
    · show _ ≤ 11 * _ + 7
      simp only [Lane.room, List.length_cons, List.length_nil]
      omega
  · refine (card_append _ _ _ (one (dealerMasks Z pick) 1200 (fun j => ?_) fun j hj => ?_)
      (card_length _ _ (length_piece _ _ (b := 6 * (14 * 256) + 256) ?_)) o).trans ?_
    · refine (length_region _).trans ?_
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
    · refine not_wanted_region Z U fun c hc => ?_
      rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc <;> refine not_wanted Z U hj (fun i hi => ?_) c hc <;>
        · obtain ⟨_, -, hi⟩ := List.mem_flatMap.1 hi
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hi
          rfl
      · refine not_wanted Z U hj (fun i hi => ?_) c hc
        obtain ⟨_, -, hi⟩ := List.mem_flatMap.1 hi
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hi
        rfl
    · rw [List.length_append, List.length_map, List.length_finRange]
      refine Nat.add_le_add_right ((length_flatMap_le _ _ (14 * 256) fun _ _ => (length_flatMap_le _ _ 256 fun _ _ => ?_).trans ?_).trans ?_) _
      all_goals simp only [List.length_map, List.length_finRange, le_refl]
    · show _ ≤ 302 * _ + 174
      simp only [Lane.room]
      omega
  · exact card_length _ _ (length_front' Z pick 2) o

/-- The served entries of stream `k`. -/
@[reducible] def servedCode (k : Fin 3) : Laned ((i : {i // home Z i = k ∧ Served Z pick U i}) → ZMod ((seedCode Z).kind i).m) :=
  ⟨{i // home Z i = k ∧ Served Z pick U i}, fun i => (seedCode Z).kind i, .refl _⟩

/-- The places of their bits in this stream, which are those of the specification. -/
def servedPlaces (k : Fin 3) : Bits (servedCode Z pick U k).kind ↪ (Fin blockCount × Fin 4) × Fin 32 :=
  ⟨fun x => homePlaces Z pick k ⟨⟨x.1.1, x.1.2.1⟩, x.2⟩, by
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩ h
    cases (homePlaces Z pick k).injective h
    rfl⟩

/-- Their strings. The main blocks are those that hold a first string. -/
def servedStrung (k : Fin 3) : Strung (Fin blockCount) Block {i // home Z i = k ∧ Served Z pick U i} (fun i => ((seedCode Z).kind i).bits)
    fun i => ((seedCode Z).kind i).spares where
  Rest := {x // ¬ x ∈ Set.range (servedPlaces Z pick U k)} → Fin 2
  cut := cutAt (servedCode Z pick U k) streamBits (servedPlaces Z pick U k)
  place i := (strung Z pick k).place ⟨i.1, i.2.1⟩
  pick i := (strung Z pick k).pick ⟨i.1, i.2.1⟩
  inside t i s := (strung Z pick k).inside t ⟨i.1, i.2.1⟩ s
  main := univ.image fun i : {i // home Z i = k ∧ Served Z pick U i} => (strung Z pick k).place ⟨i.1, i.2.1⟩ 0
  first i := mem_image_of_mem _ (mem_univ i)

theorem card_main (k) : #(servedStrung Z pick U k).main ≤ servedBlocks (Z.N - Z.f) k := by
  refine le_trans (card_le_card (t := (blocksOf (Wanted Z U) 0 (front Z pick k)).image fun b =>
    if h : b < 2 ^ 15 then blockList (.inl ⟨b, h⟩) else blockList (.inl 0)) fun b hb => ?_) (card_image_le.trans (card_served Z pick U k 0))
  obtain ⟨⟨i, rfl, a, c⟩, -, rfl⟩ := mem_image.1 hb
  have lt := a.first
  obtain ⟨f, e, -, g⟩ := stands (seedCode Z).kind (front Z pick (home Z i)) i
  have small := cellOf_lt (seedCode Z).kind (front Z pick) (M := 2 ^ 15 * 4) (fun k => (fit Z pick k).trans (by norm_num)) (home Z i) i
  refine mem_image.2 ⟨_, mem_image.2 ⟨_, mem_filter.2 ⟨mem_range.2 lt, _, (List.getElem?_append_left lt).symm.trans e, _, i, g, c⟩, rfl⟩, ?_⟩
  rw [dif_pos (by omega)]
  refine Eq.trans ?_ (blockPlace_inl ⟨_, small⟩).symm
  exact congrArg (fun x => blockList (.inl x)) (Fin.ext (congrArg (· / 4) (Nat.zero_add _)))

end SeedEngine.Specified.Witness.Size
