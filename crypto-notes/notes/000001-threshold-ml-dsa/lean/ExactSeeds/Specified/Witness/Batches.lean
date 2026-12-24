import ExactSeeds.Prep.Witness.FullMet
import ExactSeeds.Specified.Witness.Streams
import ExactSeeds.Specified.Witness.GatesOnly
/-! # Batches of 32 attempts among nine holders, with coins from streams

This is the design of `Prep.Witness.Full`, whose header lists its limits. Answers of the hash now hold pages, and programs read their coins there.
A third request makes gates only, and its program leaves out the ring of the modulus 1021. -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Classical Finset Function Batch Lines Prep Prep.Design Prep.Witness
open Common (Mat q)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts chain9 chain9_forms)
open Prep.Witness.Full (most times_ok card_stock columns)
open Joined.Witness.Blocks (card_rings card_sums)
open scoped BigOperators

namespace Batches
variable (κ : Key)
/-- The setting with trees of 28 layers, nine levels of eight, and pages in the answers of the hash. -/
@[reducible] def base : Setting :=
  { SeedEngine.Witness.Paired.G κ.sizes with
    deep := 28, top := 9, Name := (Fin 9 → Digest) × Option (Option (Digest × Digest)), A := Fin (2 ^ 30), B := Unit
    left := inferInstance, right := inferInstance, Tail := Tail, tail := inferInstance, tail' := inferInstance }
/-- The design before its straight-line program. A request for more than 32 parts of a kind does not fit. -/
@[reducible] def bare : Design 9 :=
  { κ.bare with
    base := base κ, chosen := ⟨κ.plus⟩, large := true, small := false
    toQ := ZMod.ringEquivCongr rfl, toP := ZMod.ringEquivCongr rfl
    n := 49161
    lines := fun r => if r.kept ≤ 32 ∧ r.fresh ≤ 32 then (1151 * (768 * r.kept + 512 * r.fresh) + 999) / 1000 + 456 else 2 ^ 16
    digits := fun r u => if made r u.1 = 0 then 0 else (1112 * ((layouts u.1).slots * made r u.1) + 999) / 1000 + 50
    prods := fun _ => Empty.elim, lin := fun _ => Empty.elim, opens := fun _ _ => ⟨0, 0⟩, gives := fun _ _ => ⟨0, 0⟩ }
theorem narrow : (bare κ).Narrow := ⟨(by decide : 2 ≤ 3), (by decide : 3 ≤ 6), fun i =>
  ⟨(chain9_forms i).2.1.trans_lt (by decide : 4 < 2 ^ 3), (chain9_forms i).2.2⟩⟩
theorem digits_le (r u) : (bare κ).digits r u ≤ (1112 * ((layouts u.1).slots * made r u.1) + 999) / 1000 + 50 := by
  dsimp only
  split_ifs
  exacts [Nat.zero_le _, le_rfl]
theorem within : (bare κ).Within most := fun r h s => by
  have a : (if r.kept ≤ 32 ∧ r.fresh ≤ 32 then (1151 * (768 * r.kept + 512 * r.fresh) + 999) / 1000 + 456 else 2 ^ 16) ≤ 49161 :=
    h .nonce
  have b : 1536 * r.attempts.length ≤ 49161 := h .round
  have c : r.kept ≤ 32 ∧ r.fresh ≤ 32 := by
    by_contra c
    rw [if_neg c] at a
    omega
  have d (P) : made r P ≤ 32 := by cases P <;> simp only [made] <;> omega
  cases s with
  | nonce => exact (if_pos c).trans_le (by simp only [most]; omega)
  | round => exact show 1536 * r.attempts.length ≤ 49152 by omega
  | digit u => exact (digits_le κ r u).trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (d _))) _)) _)
  | mask P => exact Nat.mul_le_mul_left _ (d _)
theorem built : (bare κ).Built (Sizes.schedule 3 28) (11446700, 39057356) := by
  have h := Gates.sized 9 (bare κ) most (narrow κ) (within κ)
  have p (P) : (bare κ).parts most P = 32 := by cases P <;> simp [parts, most, layouts, Part.width, Part.height, Sorter.lowLayout,
    Sorter.keptLayout, Sorter.freshLayout]
  rw [Gates.sortRounds_eq ⟨rfl, rfl, rfl⟩, Gates.size_eq _ ⟨rfl, rfl, rfl⟩, Gates.sum_stock, p, p, p] at h
  simp only [Stock.width, carries9_large, carries9_small] at h
  exact Gates.built_mono h (by decide +kernel)
/-- A straight-line program with its claims. -/
structure Circuit where
  Node : Type
  nodes : Fintype Node
  round : Node → ℕ
  prods : BatchReq 9 → Node → List (Lin (In 49161 Cols ⊕ Node) × Lin (In 49161 Cols ⊕ Node))
  lin : BatchReq 9 → Node → Lin (In 49161 Cols ⊕ Node)
  opens : BatchReq 9 → Opening 49161 → Lin (In 49161 Cols ⊕ Node)
  gives : BatchReq 9 → Out 49161 → Lin (In 49161 Cols ⊕ Node)
  rounds : ∀ x, 1 ≤ round x ∧ round x ≤ 141
  computes : Computes { bare κ with
    times := Sizes.schedule 3 28, Node := Node, nodes := nodes, round := round, prods := prods, lin := lin, opens := opens
    gives := gives }
  small : Fintype.card Node ≤ 11446700 ∧ ∀ r, ∑ x, (prods r x).length ≤ 39057356
attribute [instance] Circuit.nodes
@[irreducible] def circuit : Circuit κ := Classical.choice <| by
  obtain ⟨Node, i, round, prods, lin, opens, gives, -, -, a, b, c⟩ := built κ
  exact ⟨⟨Node, i, round, prods, lin, opens, gives, a, b, c⟩⟩
@[reducible] def design : Design 9 :=
  { bare κ with
    times := Sizes.schedule 3 28, Node := (circuit κ).Node, nodes := (circuit κ).nodes, round := (circuit κ).round
    prods := (circuit κ).prods, lin := (circuit κ).lin, opens := (circuit κ).opens, gives := (circuit κ).gives }
instance : (design κ).setting.Chosen := ⟨κ.plus⟩

theorem setting_ok : (design κ).setting.Ok :=
  let h := SeedEngine.Witness.Paired.ok κ.sizes
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem paired : (design κ).setting.Paired 256 :=
  let h := SeedEngine.Witness.Paired.paired κ.sizes
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
theorem design_ok : (design κ).Ok :=
  ⟨setting_ok κ, κ.design_ok.rows, fun _ => @ExactSeeds.Witness.circulant_part 9 1 _ _ _ _ _ (_), narrow κ,
    ExactSeeds.Witness.layouts_cover, times_ok, (circuit κ).computes⟩
theorem places_le : @Fintype.card _ (design κ).setting.places ≤ 2 ^ 28 := by
  have a : Fintype.card Part = 3 := by decide
  have b := (circuit κ).small.1
  change Fintype.card (Place 49161 Cols (circuit κ).Node) ≤ _
  rw [Fintype.card_congr (proxy_equiv% Place 49161 Cols (circuit κ).Node).symm]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, card_stock,
    Fintype.card_congr (proxy_equiv% Opening 49161).symm, sum_const, card_univ, smul_eq_mul, a, Fintype.card_bool,
    Fintype.card_option, ZMod.card]
  omega
theorem lines_le : Fintype.card (design κ).setting.Line ≤ 2 ^ 29 := (SeedEngine.Witness.card_line _).trans
  ((Nat.add_le_add (places_le κ) (by decide : Fintype.card Empty + (2 + Fintype.card (Fin 9) * (SeedEngine.parts 28 + 1)) ≤ 2 ^ 28)))
theorem room : Room (design κ) := by
  refine ⟨setting_ok κ, (by decide : 2 * 4 + 1 ≤ Fintype.card (Fin 9)), ⟨times_ok, (by decide : 49 + 4 ≤ 141)⟩, (circuit κ).rounds, ?_,
    (lines_le κ).trans ((by decide : 2 ^ 29 ≤ 2 ^ 30).trans_eq (Fintype.card_fin _).symm)⟩
  rw [card_leaf, (card_num _).trans (by decide : 11 * (49161 * Fintype.card Cols) + 49161 * 4 = 9930522)]
  let m := SeedEngine.Witness.both.modulus
  exact (by decide : 9930522 * 23 + (∑ b : Bool, (m b).sums * (m b).nbits + ∑ b : Bool, (m b).sums * (m b).kbits) ≤ 2 ^ 28)

/-! ## Orders and a profile -/

theorem ties_le (m) : Fintype.card ((design κ).setting.Tie m) ≤ 2 ^ 32 := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_stock, Fintype.card_option, ZMod.card]
  norm_num
/-- The entries of coins. -/
def codes : Codes (design κ).setting where
  ring | .two => twoCode | .odd m => oddCode m | .more r => r.elim
  res := residueCode
  star := .one .exponent (.refl _)
  home m := cond m 0 1
  join := .refl _
  entries := ⟨fun | .two => (by decide : Fintype.card Unit ≤ 26) | .odd m => odd_le m | .more r => r.elim, fun _ => Fintype.card_unit.le,
    Fintype.card_unit.le⟩
  sizes := ⟨card_rings, (Fintype.card_fin _).trans_le (by norm_num), Fintype.card_unit.le, card_sums, ties_le κ⟩
abbrev request := Full.request
/-- Holder `i` deals entry `i` of each vector, holders 0 to 3 lead each place of a gate, and holder 4 is the further sender. -/
def plain (second : Bool) (rid : Digest) : (design κ).Order :=
  ⟨request second, fun d => d.2, fun _ => Fin.castLEEmb (by decide : 4 ≤ 9), fun _ => (4 : Fin 9), fun _ => rid,
    (room κ).frame fun _ _ => False⟩
def framed (second : Bool) (rid : Digest) : (design κ).Order := (room κ).framed (plain κ second rid)
/-- The frame names the rings of Verdict and reads its coins from the stream. -/
def order (second : Bool) (rid : Digest) : (design κ).Order :=
  { framed κ second rid with frame := (codes κ).reread (framed κ second rid).frame }
theorem program_order (b rid) : program (order κ b rid) = (codes κ).reread (program (framed κ b rid)) := program_reread _ _
/-- A request for 32 gates only. -/
def bareGates : (design κ).Order := { plain κ false 0 with r := ⟨univ, none, 0, 0, 32, []⟩ }
/-- Its frame also leaves out the ring of the modulus 1021. -/
def gates : (design κ).Order :=
  { (room κ).framed (bareGates κ) with frame := without ((codes κ).reread ((room κ).framed (bareGates κ)).frame) false }
theorem program_gates : program (gates κ) =
    { without (program ((room κ).framed (bareGates κ))) false with coins := (codes κ).coins, expand := (codes κ).expand } :=
  program_without _ _ _
/-- The order that a name asks for. -/
def asked : Option (Option (Digest × Digest)) → (design κ).Order
  | none => gates κ
  | some x => order κ x.isSome ((x.map Prod.fst).getD 0)
/-- Each name gives a request. A carried wire comes from the output that its address names. -/
def profile : (design κ).setting.Profile where
  parse x := let y := asked κ x.2
    some ⟨program y, x.1, fun _ c => ((x.2.join.map Prod.snd).getD 0, ((address y c).map (·.tag)).getD (.gate 0))⟩
  read _ _ i := if h : i < Fintype.card (design κ).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := 10
theorem order_ok (b : Bool) (rid : Digest) : (order κ b rid).Ok where
  hides := ExactSeeds.Proof.rank9
  fits := by
    have a (P) : made (request b) P ≤ 32 := by cases b <;> cases P <;> decide
    have c (P) : (layouts P).slots * made (request b) P ≤ 26 * 32 := Nat.mul_le_mul (by cases P <;> decide) (a P)
    refine ⟨fun s => ?_, (by decide : 1536 * 32 ≤ 49161), fun P => (a P).trans (by decide : 32 ≤ 49161)⟩
    cases s with
    | nonce =>
      have k : (order κ b rid).r.kept ≤ 32 ∧ (order κ b rid).r.fresh ≤ 32 := ⟨a .kept, a .fresh⟩
      exact (Nat.add_le_add_right (if_pos k).le 9).trans (show _ ≤ 49161 by omega)
    | round => exact (by decide : 1536 * 32 + 9 ≤ 49161)
    | digit u =>
      have := c u.1
      exact (Nat.add_le_add_right (digits_le κ (request b) u) 9).trans (show _ ≤ 49161 by omega)
    | mask P =>
      have := c P
      exact show (layouts P).slots * made (request b) P + 9 ≤ 49161 by omega
  once k := by
    change (Protocol.partsOf (request b) k).Nodup
    cases b <;> cases k <;> decide
theorem shape (b : Bool) (rid : Digest) : (program (order κ b rid)).Shape (profile κ) := by
  rw [program_order]
  refine (codes κ).shape ?_ rfl
  refine (room κ).framed_shape (fun p hp => ?_) (fun _ d => (d.2.trans_eq (rfl : 4 = (4 : Fin 9).val)).ne ∘ congrArg Fin.val) rfl rfl
    (fun j => (numbers_le (plain κ b rid) (order_ok κ b rid).fits.1 (c := 2) (by convert columns j using 2; congr)).trans
      (show 11 * (49161 / 9 * 2) + 49161 * 4 ≤ 2 ^ 20 by decide))
    (by decide : 0 < 9) ((Nat.add_le_add_left ((circuit κ).small.2 _) _).trans_lt
      (by decide : 384 * 49161 + Fintype.card (Fin 9) * SeedEngine.parts 28 + 39057356 < 8 ^ 9))
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 hi
  exact ⟨show i < 49161 by omega, show i < 49161 by omega⟩
theorem gates_ok : (gates κ).Ok where
  hides := ExactSeeds.Proof.rank9
  fits := by
    refine ⟨fun s => ?_, (by decide : 1536 * 32 ≤ 49161), fun P => by cases P <;> exact Nat.zero_le _⟩
    rcases s with _ | _ | ⟨_ | _ | _, _⟩ | (_ | _ | _)
    · change (if 0 ≤ 32 ∧ 0 ≤ 32 then (1151 * (768 * 0 + 512 * 0) + 999) / 1000 + 456 else 2 ^ 16) + 9 ≤ 49161
      decide
    all_goals exact (by decide : 0 + 9 ≤ 49161)
  once k := by cases k <;> exact List.nodup_nil
theorem gates_shape : (program (gates κ)).Shape (profile κ) := by
  have rows := (Nat.add_le_add_left ((circuit κ).small.2 (bareGates κ).r) _).trans_lt
    (by decide : 384 * 49161 + Fintype.card (Fin 9) * SeedEngine.parts 28 + 39057356 < 8 ^ 9)
  have h := framed_without (room κ) (y := bareGates κ) (X := profile κ) nofun (fun s e => by
      rcases s with _ | _ | ⟨_ | _ | _, _⟩ | (_ | _ | _) <;> first | rfl | cases e)
    ((room κ).framed_shape (fun _ h => absurd h List.not_mem_nil) (fun _ d => (d.2.trans_eq (rfl : 4 = (4 : Fin 9).val)).ne ∘ congrArg Fin.val) rfl rfl
      (fun j => (numbers_le (bareGates κ) (gates_ok κ).fits.1 (c := 2) (by convert columns j using 2; congr)).trans
        (show 11 * (49161 / 9 * 2) + 49161 * 4 ≤ 2 ^ 20 by decide)) (by decide : 0 < 9) rows) rfl (by decide : 0 < 9) rows
  rw [program_gates]
  exact (codes κ).shape_named h
theorem gates_separates : (program (gates κ)).Separates := by
  rw [program_gates]
  exact (codes κ).separates_named (without_separates _ _)
theorem gates_linked : (program (gates κ)).Linked :=
  ⟨(0 : Fin 9), mem_filter.2 ⟨mem_univ _, .inr (⟨0, Nat.succ_pos _⟩, 0), by
    rw [owner, if_pos (show 0 < 1536 * (gates κ).r.gates from (by decide : 0 < 1536 * 32))]
    rfl⟩⟩
theorem separates (b : Bool) (rid : Digest) : (program (order κ b rid)).Separates :=
  program_order κ b rid ▸ (codes κ).separates (Room.framed_separates _ _)
theorem linked (b : Bool) (rid : Digest) : (program (order κ b rid)).Linked :=
  ⟨(0 : Fin 9), mem_filter.2 ⟨mem_univ _, .inr (⟨0, Nat.succ_pos _⟩, 0), by
    rw [owner, if_pos (show 0 < 1536 * (order κ b rid).r.gates from (by decide : 0 < 1536 * 32))]
    rfl⟩⟩
theorem last_eq (b : Bool) (rid : Digest) : (program (order κ b rid)).last = 151 := by
  have : (program (order κ b rid)).height = 9 := sup_const (univ_nonempty_iff.2 ⟨.two⟩) 9
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, this]
  rfl
theorem gates_last : (program (gates κ)).last ≤ 151 := by
  have h : (program (gates κ)).height ≤ 9 := Finset.sup_le fun c _ => by
    show (if c = .odd false then [] else List.replicate 9 8).length ≤ _
    split_ifs <;> simp
  have d : (program (gates κ)).depth = 141 := rfl
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, d]
  split_ifs <;> omega
theorem rounds_le (x) : (program (asked κ x)).last ≤ 151 := by
  rcases x with _ | x
  exacts [gates_last .., (last_eq ..).le]

/-! ## The picker -/

/-- The order that a program names. It is the second one if the program carries its first coefficient, with the name in the
address of this coefficient, and the third one if the program leaves out a ring. -/
def read (P : (design κ).setting.Program) : (design κ).Order :=
  let a := P.reads .large (⟨0, Nat.succ_pos _⟩, 0)
  if P.rings = some univ then order κ a.isSome ((a.map (·.rid)).getD 0) else gates κ
theorem read_cases (P) : (∃ b rid, read κ P = order κ b rid) ∨ read κ P = gates κ := by
  unfold read
  split_ifs
  exacts [.inl ⟨_, _, rfl⟩, .inr rfl]
def picker : (design κ).Picker where
  get P := if program (read κ P) = P then some (read κ P) else none
  ok P y e := by
    split_ifs at e with h
    cases e
    refine ⟨?_, h⟩
    obtain ⟨_, _, e⟩ | e := read_cases κ P <;> rw [e]
    exacts [order_ok .., gates_ok κ]
theorem no_reads (rid s c) : (program (order κ false rid)).reads s c = none := by
  refine if_neg fun ⟨_, lt, ne⟩ => ne ?_
  change (if _ then ((request false).attempts.getD c.1 default).1.1 else ((request false).attempts.getD c.1 default).2.1) = 0
  rw [List.getD_eq_getElem _ _ (show c.1.val < (request false).attempts.length from lt)]
  simp [request, Full.request]
theorem read_order (b rid) (h : b = false → rid = 0) : read κ (program (order κ b rid)) = order κ b rid := by
  have all (b rid) : (program (order κ b rid)).rings = some univ := rfl
  cases b
  · simp only [read, no_reads, h rfl, all, if_true]
    rfl
  · have : (program (order κ true rid)).reads .large (⟨0, Nat.succ_pos _⟩, 0) = address (order κ true rid) (⟨0, Nat.succ_pos _⟩, 0) :=
      if_pos ⟨rfl, (by decide : 0 < 32), Nat.one_ne_zero⟩
    simp only [read, this, all, if_true]
    rfl
theorem rings : (design κ).setting.Rings 256 (profile κ).used := ⟨.inl rfl, fun r => r.elim⟩
theorem get_order (b rid) (h : b = false → rid = 0) : (picker κ).get (program (order κ b rid)) = some (order κ b rid) :=
  (if_pos (congrArg program (read_order κ b rid h))).trans (congrArg some (read_order κ b rid h))
theorem gates_rings : (program (gates κ)).rings = some (univ.erase (.odd false)) := rfl
theorem get_gates : (picker κ).get (program (gates κ)) = some (gates κ) := by
  have : read κ (program (gates κ)) = gates κ := if_neg fun e =>
    notMem_erase _ _ ((Option.some.inj ((gates_rings κ).symm.trans e)).symm ▸ mem_univ (SeedEngine.Ring3.odd false))
  exact (if_pos (congrArg program this)).trans (congrArg some this)
theorem asked_good (x) : (picker κ).get (program (asked κ x)) = some (asked κ x) ∧ (program (asked κ x)).Shape (profile κ) ∧
    (program (asked κ x)).Separates ∧ (program (asked κ x)).Linked ∧ (program (asked κ x)).targets = (program (asked κ x)).preparers := by
  rcases x with _ | x
  exacts [⟨get_gates κ, gates_shape κ, gates_separates κ, gates_linked κ, rfl⟩,
    ⟨get_order κ _ _ (by cases x <;> simp), shape .., separates _ _ _, linked .., rfl⟩]
theorem serves : (picker κ).Serves (profile κ) := by
  refine ⟨(by decide : 2 ≤ 10), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z h => ?_⟩
  cases h
  obtain ⟨a, b, c, -⟩ := asked_good κ x.2
  exact ⟨(SeedEngine.Witness.Pair.card_fields (S := (design κ).setting) _ _ fun _ _ => rfl).trans_eq
    (congrArg (· + 1) (Fintype.card_fin 9)), a.trans_ne (Option.some_ne_none _), b, c⟩
theorem least : ∀ c ∈ (profile κ).used, q ^ 11 ≤ SeedEngine.residues ((design κ).setting.ring c).Λ :=
  SeedEngine.Proof.least_paired (paired κ) (rings κ)
theorem wide : (codes κ).Wide :=
  ⟨fun _ => nofun, fun m _ => by cases m <;> exact nofun, by rintro (_ | (_ | _) | ⟨⟨⟩⟩) _ <;> exact nofun⟩
theorem follows (x) : SeedEngine.Specified.Follows (codes κ).courses (program (asked κ x)) ∧ (program (asked κ x)).rings ≠ none := by
  rcases x with _ | x
  · exact ⟨(codes κ).follows rfl rfl, (gates_rings κ).trans_ne nofun⟩
  · rw [asked, program_order]
    exact (codes κ).follows_reread _
theorem read_write (P r) (m : (design κ).setting.Msg) :
    (profile κ).read P r (Fintype.equivFin (design κ).setting.Msg m : ℕ) = some m := by
  dsimp only [profile]
  exact number_read m
end Batches
end ExactSeeds.Joined.Specified.Witness
