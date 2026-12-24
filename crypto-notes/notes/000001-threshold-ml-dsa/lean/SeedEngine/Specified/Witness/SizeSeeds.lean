import SeedEngine.Specified.Witness.SizeHash
import SeedEngine.Specified.Witness.SizeCells

/-! # The engine as specified at its sizes: what a seed gives

Sources, masks and blinds stand in three long streams, at the positions that section 2 of `specs/seed-engine.md` gives to the calls of the
program, the link and the check. Entries that the program does not use follow. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)

/-- Values as entries of a long stream. -/
abbrev Laned := Coded Lane.m

/-- The kind of a residue. -/
@[reducible] def resLane : Bool → Lane
  | true => .big
  | false => .small
/-- Its values. -/
def laneEq : (m : Bool) → ZMod (resLane m).m ≃ ZMod (pair.modulus m).p
  | true => .refl _
  | false => .refl _

/-- `n` bits. -/
@[reducible] def bitLanes (n : ℕ) : Laned (Fin n → ZMod 2) := .many .bit n (.refl _)
/-- An element of `K` is 256 bits. -/
@[reducible] def wideLanes : Laned FieldK := .many .bit 256 (coords 2 256)

variable (Z : SeedEngine.Witness.Sizes)

/-- An element of a check ring. -/
@[reducible] def ringLanes : (c : (G Z).Rg) → Laned ((G Z).ring c).Λ
  | .two => wideLanes
  | .odd m => .many (resLane m) (pair.degree m) ((Equiv.piCongrRight fun _ => laneEq m).trans (coords _ _))
  | .more r => r.elim

/-- The entries of the part for link and check. -/
@[reducible] def sideCode : Laned (G Z).Side := .via
  ((Coded.pi fun _ => .pi fun t : (G Z).Sums => .one (resLane t.1) (laneEq t.1)).prod <| (Coded.pi fun _ => wideLanes).prod <|
    (Coded.pi fun _ => .pi fun _ => bitLanes _).prod <| (Coded.pi fun _ => .pi fun _ => bitLanes _).prod <|
    (Coded.pi fun _ => .pi fun _ => wideLanes.prod wideLanes).prod <|
    (Coded.pi fun c => .pi fun _ => .pi fun _ => ringLanes Z c).prod (.pi fun c => .pi fun _ => ringLanes Z c))
  ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩,
    fun s => (s.nu, s.coin, s.nbit, s.kbit, s.part, s.level, s.last), fun _ => rfl, fun _ => rfl⟩

/-- What a seed gives under a name. -/
abbrev Seeded := (G Z).Stream × (G Z).Side × ((G Z).H → (c : (G Z).Rg) → (G Z).Tested → ((G Z).ring c).Λ)

/-- Its entries. -/
@[reducible] def seedCode : Laned (Seeded Z) :=
  (Coded.pi fun _ => bitLanes 3).prod ((sideCode Z).prod (.pi fun _ => .pi fun c => .pi fun _ => ringLanes Z c))

/-- The stream of an entry: sources, masks or blinds. -/
def home : (seedCode Z).ι → Fin 3
  | .inl _ | .inr (.inl (.inl _)) | .inr (.inl (.inr (.inl _))) => 0
  | .inr (.inl (.inr (.inr _))) => 1
  | .inr (.inr _) => 2

variable (pick : Fin Z.N → Bool)
open List (finRange)

/-- Sources: the bits of each holder, the residues `ν` of each dealer, and the two coins. -/
def sources : List (Cell (seedCode Z).ι) :=
  ((finRange Z.N).flatMap fun j => region (wire .bit ((finRange 3).map fun i => .inl ⟨j, i⟩))) ++
  ((finRange Z.N).flatMap fun j => region (wire (resLane (pick j)) ((sumsOf Z (pick j)).map fun t => .inr (.inl (.inl ⟨j, t, ()⟩))))) ++
  region (wire .bit ([false, true].flatMap fun b => (finRange 256).map fun i => .inr (.inl (.inr (.inl ⟨b, i⟩)))))

/-- The masks of the inputs of a dealer: the bits of `N_t`, those of the quotients, and the parts of its list. -/
def dealerMasks (j : Fin Z.N) : List (Cell (seedCode Z).ι) := region (
  wire .bit ((sumsOf Z (pick j)).flatMap fun t => (finRange _).map fun i => .inr (.inl (.inr (.inr (.inl ⟨j, t, i⟩))))) ++
  wire .bit ((sumsOf Z (pick j)).flatMap fun t => (finRange _).map fun i => .inr (.inl (.inr (.inr (.inr (.inl ⟨j, t, i⟩)))))) ++
  wire .bit ((finRange (parts 11)).flatMap fun i => ((finRange 256).map Sum.inl ++ (finRange 256).map Sum.inr).map fun x =>
    .inr (.inl (.inr (.inr (.inr (.inr (.inl ⟨j, i, x⟩))))))))

/-- Masks: those of each dealer, those of the levels, and `x₀`. -/
def masks : List (Cell (seedCode Z).ι) := (finRange Z.N).flatMap (dealerMasks Z pick) ++ region (wire .bit (
  ((finRange 6).flatMap fun i => (finRange 14).flatMap fun m => (finRange 256).map fun x =>
    .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨.two, i, m, x⟩)))))))) ++
  (finRange 256).map fun x => .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨.two, 0, x⟩)))))))))

/-- Blinds toward each holder: two in `K`, and one in the ring of each modulus in use. -/
def blinds : List (Cell (seedCode Z).ι) :=
  region (wire .bit ((finRange Z.N).flatMap fun v => [some (some 0), some none].flatMap fun i => (finRange 256).map fun x =>
    .inr (.inr ⟨v, .two, i, x⟩))) ++
  [true, false].flatMap fun m => if ∃ j, m = pick j then
    region (wire (resLane m) ((finRange Z.N).flatMap fun v => (finRange (pair.degree m)).map fun x => .inr (.inr ⟨v, .odd m, none, x⟩))) else []

/-- The three streams. -/
def front : Fin 3 → List (Cell (seedCode Z).ι) := ![sources Z pick, masks Z pick, blinds Z pick]

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (b : ℕ) (h : ∀ x ∈ l, (f x).length ≤ b) :
    (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem length_piece {ι : Type} (a : Lane) (x : List ι) {b : ℕ} (h : x.length ≤ b) : (region (wire a x)).length ≤ b / a.room + 5 :=
  (length_region _).trans (Nat.add_le_add_right ((length_wire a x).trans (Nat.add_le_add_right (Nat.div_le_div_right h) 2)) 3)

theorem length_sumsOf (m : Bool) : (sumsOf Z m).length ≤ 20 := by
  cases m <;> simp [sumsOf] <;> decide

theorem tally_ring (c : (G Z).Rg) (a : Lane) : (ringLanes Z c).tally a = match c, a with
    | .two, .bit => 256
    | .odd true, .big => 11
    | .odd false, .small => 26
    | _, _ => 0 := by
  rcases c with _ | (_ | _) | r
  iterate 3 cases a <;> exact (Coded.tally_many ..).trans (by simp [show pair.degree true = 11 from rfl, show pair.degree false = 26 from rfl])
  exact r.elim

variable [few : Fact (Z.N ≤ 31)]

theorem tallies : (seedCode Z).tally .bit ≤ 2 ^ 20 + 2 ^ 17 ∧ (seedCode Z).tally .big ≤ 2 ^ 12 ∧ (seedCode Z).tally .small ≤ 2 ^ 13 := by
  have := few.out
  have a := sum_sums Z fun m => (pair.modulus m).nbits
  have b := sum_sums Z fun m => (pair.modulus m).kbits
  have c (x : Lane) := sum_sums Z fun m => if resLane m = x then 1 else 0
  have n : (pair.modulus true).nbits = 23 ∧ (pair.modulus false).nbits = 10 ∧ (pair.modulus true).kbits = 43 ∧
    (pair.modulus false).kbits = 31 := ⟨rfl, rfl, rfl, rfl⟩
  rw [n.1, n.2.1] at a
  rw [n.2.2.1, n.2.2.2] at b
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Coded.tally_prod, Coded.tally_pi, Coded.tally_via, Coded.tally_one, Coded.tally_many, tally_ring, sum_rings, c, if_true,
      reduceCtorEq, if_false, a, b, sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, smul_eq_mul,
      show parts 11 = 66 from rfl]
    omega

theorem length_front (k) : (front Z pick k).length ≤ 2 ^ 16 := by
  have := few.out
  have room (m : Bool) (b : ℕ) : b / (resLane m).room ≤ b := Nat.div_le_self ..
  fin_cases k
  · have a := length_flatMap_le (finRange Z.N) _ 5 fun j _ => length_piece .bit ((finRange 3).map fun i => (.inl ⟨j, i⟩ : (seedCode Z).ι))
      (b := 3) (by simp)
    have b := length_flatMap_le (finRange Z.N) _ 25 fun j _ => (length_piece (resLane (pick j)) ((sumsOf Z (pick j)).map fun t =>
      (.inr (.inl (.inl ⟨j, t, ()⟩)) : (seedCode Z).ι)) (b := 20) (by simpa using length_sumsOf Z _)).trans (Nat.add_le_add_right (room ..) 5)
    have c := length_piece .bit ([false, true].flatMap fun b => (finRange 256).map fun i =>
      (.inr (.inl (.inr (.inl ⟨b, i⟩))) : (seedCode Z).ι)) (length_flatMap_le _ _ 256 fun _ _ => by rw [List.length_map, List.length_finRange])
    rw [List.length_finRange] at a b
    exact (List.length_append.trans (congrArg (· + _) List.length_append)).trans_le
      ((add_le_add (add_le_add a b) c).trans (by simp only [Lane.room, List.length_cons, List.length_nil]; omega))
  · have a := length_flatMap_le (finRange Z.N) (dealerMasks Z pick) 1200 fun j _ => by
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
  · refine List.length_append.trans_le ((add_le_add (length_piece _ _ (b := Z.N * 512) ?_)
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

/-- Each of the three streams fits `2¹⁷` cells. -/
theorem fit (k) : (front Z pick k ++ rest (seedCode Z).kind).length ≤ 2 ^ 17 := by
  have a := length_front Z pick k
  have b := length_rest (seedCode Z).kind
  have c := tallies Z
  rw [← Coded.tally_eq, ← Coded.tally_eq, ← Coded.tally_eq] at b
  rw [List.length_append]
  omega

set_option exponentiation.threshold 400 in
theorem tallies_cost : ((seedCode Z).tally .big : ℝ) / 2 ^ 320 + (seedCode Z).tally .small / 2 ^ 277 ≤ 1 / 2 ^ 263 := by
  have a : ((seedCode Z).tally .big : ℝ) ≤ 2 ^ 12 := by exact_mod_cast (tallies Z).2.1
  have b : ((seedCode Z).tally .small : ℝ) ≤ 2 ^ 13 := by exact_mod_cast (tallies Z).2.2
  refine le_trans (add_le_add (div_le_div_of_nonneg_right a (by positivity)) (div_le_div_of_nonneg_right b (by positivity))) ?_
  norm_num

variable {M n w : ℕ} (h : 2 ^ 17 ≤ M) (place : Where M ↪ Fin n × Fin w) {Raw : Type} (e : Raw ≃ (Fin 3 → Fin n → Fin (w * 4) → Fin 256))

/-- The places of all bits of strings, where `place` puts cells and spare strings into units of `w` cells. -/
def seedPlaces : Bits (seedCode Z).kind ↪ Fin 3 × (Fin n × Fin w) × Fin 32 := Embedding.trans
  ⟨_, position_injective _ (home Z) (front Z pick) fun k => (fit Z pick k).trans h⟩ ((Embedding.refl _).prodMap (place.prodMap (.refl _)))

/-- The values of a seed. -/
def seedRead : Raw → Seeded Z := readAt (seedCode Z) (e.trans (allBits n w)) (seedPlaces Z pick h place)
/-- Its refused strings. -/
def seedRefused : Raw → (seedCode Z).Marks := refusedIn (seedCode Z) (e.trans (allBits n w)) (seedPlaces Z pick h place)

/-- Both come from the strings into which the stream is cut, and the refused strings differ between streams. -/
theorem seedRefused_shows : (∃ (Rest : Type) (x : Raw ≃ (seedCode Z).Strings × Rest), ∀ t,
    seedRead Z pick h place e t = (seedCode Z).e (fun i => spared 1 _ ((x t).1 i)) ∧
    seedRefused Z pick h place e t = fun i => refusedAt ((seedCode Z).kind i).m ((x t).1 i)) ∧
    ∃ t t', seedRefused Z pick h place e t ≠ seedRefused Z pick h place e t' :=
  ⟨⟨_, cutAt (seedCode Z) (e.trans (allBits n w)) (seedPlaces Z pick h place), fun _ => ⟨rfl, rfl⟩⟩, refusedIn_varies (seedCode Z) _ _
    (i := .inr (.inl (.inl ⟨⟨0, (Nat.succ_pos _).trans_le Z.many⟩, ⟨true, (0 : Fin 9)⟩, ()⟩))) rfl⟩

variable [Fintype Raw] [Nonempty Raw]

theorem seedRead_near : statDist ((unif Raw).map (seedRead Z pick h place e)) (unif (Seeded Z)) ≤ 1 / 2 ^ 263 :=
  (readAt_near ..).trans (tallies_cost Z)

theorem seedRead_timed : leak (seedRead Z pick h place e) (seedRefused Z pick h place e) ≤ 1 / 2 ^ 263 :=
  (readAt_timed ..).trans (tallies_cost Z)

end SeedEngine.Specified.Witness.Size
