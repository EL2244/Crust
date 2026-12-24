import MoulinCores.Witness.Engine.Printed
import MoulinCores.Witness.Engine.First.Deployed
import MoulinCores.Witness.Engine.First.Honest

/-! # The row 5 of 9 of the specification

The first kind, at the numbers of section 2 of specs/serac.md for 5 of 9 beside 4 in two stages: the chain with three lines on nine dealers, its groups, `b' = 18`, cells of 10 bits,
the scale 384 and the chains of the noise. A stage is one block, which all signers open. The frame has one slot, checks in degree 256, the order of dealers with its five
turns, all signers as holders of dithers, and tag keys of 256 and 24 elements. -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinCores.Run.PrintedFirst
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness Run.Witness
attribute [local instance 10000] Lift.instFactPrimeQ_moulinCores

/-! ## The chain and the profile -/
/-- The chain on nine dealers. Place `l` of a stage lies in group `l mod 256` and reads the line `⌊l/256⌋`. -/
@[reducible] def onNine : Engine where
  f := 4
  b := 18
  dealers := 9
  lines := 3
  groups := 512
  inner := [[(1, 1), (2, 1)], [(4, 1), (5, 1)], [(7, 1), (8, 1)]]
  last := ![[(10, 1), (6, 1), (11, 1)], [(9, 1), (3, 1), (10, -1)], [(0, 1), (9, -1), (11, 1)]]
  seat := ⟨fun i => (⟨i.val / 768 * 256 + i.val % 256, by have := i.2; omega⟩, ⟨i.val % 768 / 256, by omega⟩), fun i j h => by
    have a := congrArg (·.1.val) h; have b := congrArg (·.2.val) h
    exact Fin.ext (by simp only at a b; omega)⟩
  cuts := [3, 3]
def columns : List (List ℤ) := [[0, 0, 1], [0, 1, -1], [0, 1, 0], [1, -1, 0], [1, 0, 0], [1, 0, 1]]
def kinds : List ℕ := [0, 1, 1, 2, 3, 3, 4, 5, 5]
def minors : List (List ℕ) := [[0, 2, 4], [0, 1, 3], [0, 1, 5], [0, 3, 5], [1, 2, 3], [1, 2, 5], [1, 3, 4], [1, 3, 5], [1, 4, 5], [2, 3, 5], [3, 4, 5]]
theorem short (l) : onNine.below l + onNine.above l ≤ 150 := by revert l; decide +kernel
/-- **The chain meets the premises,** with the listed ranges. -/
theorem onNine_ok : onNine.Ok 10 10 ∧ (List.ofFn fun l => (onNine.below l, onNine.above l)) = [(21, 129), (52, 98), (52, 98)] :=
  ⟨⟨by decide, Lift.rank_of_check onNine 6 (kinds.getD · 0) (fun κ l => (columns.getD κ []).getD l 0) (kinds.count ·) minors
      (by decide +kernel : Forms onNine columns kinds) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun l => by have := short l; have : Common.q = 8380417 := rfl; omega⟩, by decide +kernel⟩
/-- The chains of Table 2 of proofs/serac-keys.md for the scale 384 and one surely honest signer. -/
abbrev chains : Chains := ⟨(11, 254385452), (3, 81)⟩
theorem by_rule : chains.ByRule 384 1 := Main.rows.2 (384, 1, chains) (by simp)
/-- Blocks, openers and widths, before the rule for the lift. -/
@[reducible] def base : Profile where
  N := 9
  f := 4
  T := 5
  k := 384
  r := 10
  r₂ := 10
  slots := 2
  last := 1
  dev := chains.dev
  Crew := {S : Finset (Fin 9) // #S = 5}
  Named := Unit
  Coins := Unit
  signers := (·.1)
  slot i := ⟨i.val / 768, by have := i.2; omega⟩
  stage := (·.val)
  openers S _ := S.1
  below _ := 0
  above _ := 0
  coins _ _ := pure ()
  lift _ _ J ξ _ i := (ξ i + 16 * ((Common.q - 1) / 2 ^ 10 * J i : ℕ)).val
theorem base_ok : base.Ok where
  scale := .inr (.inl rfl)
  sizes := ⟨by norm_num, by norm_num, fun c => c.2⟩
  widths := (Main.rows.1 _ _ _ by_rule).2
  stages b := by have : b.val < 2 := b.2; show b.val ≤ 1; omega
  openers c _ := ⟨Subset.rfl, c.2.ge⟩
  places c j hj := by rw [filter_true_of_mem fun _ _ => hj, card_univ, Fintype.card_fin]; norm_num
  range _ _ J ξ _ i _ := by
    have := ZMod.val_lt (ξ i + 16 * (((Common.q - 1) / 2 ^ 10 * J i : ℕ) : Fq))
    exact ⟨by simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl, by simp only; omega, by simp only; omega⟩
/-- The row, with the engine's rule for the lift. -/
abbrev printed : Profile := ontoLate onNine base
theorem printed_ok : printed.Ok := lateFits _ _ onNine_ok.1 base_ok
theorem inside (i) : ∃ v, printed.Inside i v := ⟨4000000, by
  have v : (4000000 : Fq).val = 4000000 := by decide +kernel
  have := short (onNine.seat i).2
  show onNine.above _ + _ ≤ _ ∧ _ + onNine.below _ + _ < 8380417
  rw [v]; omega⟩

/-! ## The frame -/
theorem helpers (S : printed.Crew) : #S.1ᶜ = 4 := by rw [card_compl, S.2]; rfl
/-- The order of a batch: the helpers, and then the signers from number `τ` on in a cycle. -/
def order' (S : printed.Crew) (τ : Fin 5) (d : Fin 9) : Fin 9 :=
  if h : d.val < 4 then S.1ᶜ.orderEmbOfFin (helpers S) ⟨d, h⟩ else S.1.orderEmbOfFin S.2 ⟨(d.val - 4 + τ.val) % 5, Nat.mod_lt _ (by norm_num)⟩
theorem order_injective (S τ) : Injective (order' S τ) := fun d d' e => by
  have out (i j) : S.1ᶜ.orderEmbOfFin (helpers S) i ≠ S.1.orderEmbOfFin S.2 j := fun z =>
    mem_compl.1 (S.1ᶜ.orderEmbOfFin_mem (helpers S) i) (z ▸ S.1.orderEmbOfFin_mem S.2 j)
  unfold order' at e
  split_ifs at e with a b b
  · exact Fin.ext (congrArg Fin.val ((S.1ᶜ.orderEmbOfFin (helpers S)).injective e) :)
  · exact (out _ _ e).elim
  · exact (out _ _ e.symm).elim
  · have : (d.val - 4 + τ.val) % 5 = (d'.val - 4 + τ.val) % 5 := congrArg Fin.val ((S.1.orderEmbOfFin S.2).injective e)
    exact Fin.ext (by omega)
theorem exists_core : ∃ c : CoreCircuit onNine, c.holders = 5 ∧ c.Ok 10 10 ∧ c.Counted := circuitsCounted.2.2 onNine 10 10 5 onNine_ok.1 (by decide)
def core : CoreCircuit onNine := exists_core.choose
theorem core_holders : core.holders = 5 := exists_core.choose_spec.1
abbrev Small := GaloisField 2 4
abbrev Big := GaloisField 2 256
theorem exists_small : ∃ s : Spots (Fin 9) (Fin 1) Small, s.x (.inr 0) = 0 := exists_spots Small (by rw [GaloisField.card 2 4 (by norm_num)]; simp) 0
def small : Spots (Fin 9) (Fin 1) Small := exists_small.choose
def counted (r : ℕ) [Fact r.Prime] (h : 10 ≤ r) : Spots (Fin 9) (Fin 1) (ZMod r) := primeSpots r 9 1 h
def embed : Small →+* Big := (exists_embedding 2 4 256 (by norm_num)).some
def words (n : ℕ) : Words (Fin 9) (Fin 1) n := (exists_words small embed Nine.fifteen n).choose
theorem words_residues (n : ℕ) : residues (words n).check.Λ = 2 ^ 256 := (exists_words small embed Nine.fifteen n).choose_spec.1.trans Nine.card_big
abbrev Keys := (Fin 24 → Big) × (Fin 256 → GaloisField Common.q 11)
def topWeight (χ : Keys) (e : Place × Fin 4) : Big := ∑ g, χ.1 g * bitGroups 256 le_rfl g e
def lowWeight (χ : Keys) (i : Place) : GaloisField Common.q 11 := ∑ g, χ.2 g * Tagged.lowSum g i
/-- The frame, before levels and pairs are sized. -/
@[reducible] def frame : Frame printed where
  e := onNine
  core := core
  nonce := nonceCircuit_small.choose
  kit := (kitCircuit_small (k := 384) (.inr (.inl rfl))).choose
  most := 256
  turns := 4
  wait := Bool.toNat
  named := id
  coins := id
  home g := ⟨g.val / 256, by have : g.val < 512 := g.2; show _ < 2; omega⟩
  preparers _ := univ
  dealer S τ _ _ := ⟨order' S τ, order_injective S τ⟩
  holder c _ := (Fin.castLEEmb core_holders.le).trans (firstSigners printed_ok c)
  Position := Fin 1
  groupSlot _ _ := 0
  nonceSlot _ := 0
  kitSlot _ := 0
  Bundle := Empty
  carrier := nofun
  family := ∅
  E := Small
  ptsE := small.points
  slotE := small.slots.a
  isSlotE := small.slots.slot
  prE := first 2 4
  oneE := by simpa using first_up 2 4 1
  K := checkOf (small.map embed) (Nine.fifteen.trans (Nine.card_big.trans (residues_galoisField 2 256).symm).le)
  F := checkOf ((counted Common.q (by norm_num)).map (algebraMap _ (GaloisField Common.q 11))) (by rw [residues_galoisField]; norm_num)
  embE := embed
  prK := first 2 256
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  ptsQ := (counted Common.q (by norm_num)).points
  slotQ := (counted Common.q (by norm_num)).slots.a
  isSlotQ := (counted Common.q (by norm_num)).slots.slot
  embQ := algebraMap _ (GaloisField Common.q 11)
  prF := first Common.q 11
  ptsP := (counted prime (by norm_num)).points
  slotP := (counted prime (by norm_num)).slots.a
  isSlotP := (counted prime (by norm_num)).slots.slot
  L := GaloisField prime 6
  embP := algebraMap _ _
  prL := first prime 6
  ptsL := ((counted prime (by norm_num)).map (algebraMap _ _)).points
  slotL := ((counted prime (by norm_num)).map (algebraMap _ _)).slots.a
  short := words 16
  long := words 40
  Weights := Keys
  weighTop := topWeight
  weighLow := lowWeight
  keeper := firstSigners printed_ok
  sums := 9
  θ := Witness.frame.θ
  w := (exists_generator 256).choose
  star := units 256
  deep := 22
  top := 0
  tagged := true
  lowKeys := 256
  topKeys := 24
  keyLow := (·.2)
  keyTop := (·.1)
  sumLow := Tagged.lowSum
  sumTop := bitGroups 256 le_rfl
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Str := ℕ
  A := Unit
  B := Unit
variable (t a : ℕ)
theorem frame_ok : (resize frame t a).Ok where
  engine := ⟨onNine_ok.1, le_rfl, fun i => Fin.ext (by show i.val / 768 = (i.val / 768 * 256 + i.val % 256) / 256; omega)⟩
  circuits := ⟨exists_core.choose_spec.2.1, nonceCircuit_small.choose_spec.1, (kitCircuit_small (k := 384) (.inr (.inl rfl))).choose_spec.1⟩
  coins _ _ := (PMF.map_id _).symm
  lift := ontoLate_lift onNine base
  roles c := ⟨subset_univ _, (by decide : 2 * 4 + 1 ≤ #(univ : Finset (Fin 9))), fun _ _ _ _ => mem_univ _,
    fun _ _ => (printed.signers c).orderEmbOfFin_mem (printed_ok.sizes.2.2 c) _⟩
  holders := core_holders.ge
  points := ⟨fun _ => rfl, fun _ => rfl⟩
  slots := ⟨fun _ => rfl, fun _ => rfl⟩
  sizes := ⟨(by decide : (9 : ℕ).choose 4 ≤ 2 ^ 23), (by norm_num : 256 * 512 ≤ 2 ^ 20)⟩
  tags _ := ⟨fun χ i => show lowWeight χ i = ∑ g : Fin 256, χ.2 g * Tagged.lowSum g i from rfl,
    fun χ e => show topWeight χ e = ∑ g : Fin 24, χ.1 g * bitGroups 256 le_rfl g e from rfl⟩
instance (C : Finset printed.Party) (C' : Sets printed.Party printed.f) : ((resize frame t a).setting C C').Chosen := ⟨C'⟩
theorem rings_ok : Wire.First.Ok (resize frame t a).rings (fun _ => univ) (bits 252) := by
  have big := large_field 2 256 (Nat.pow_le_pow_right two_pos (by norm_num))
  have up (d : ZMod 2) : (d.val : Big) = algebraMap _ _ d := by rw [← map_natCast (algebraMap (ZMod 2) Big), ZMod.natCast_zmod_val]
  have wide : 1 / (Fintype.card Big : ℝ) ≤ bits 252 := one_div_le ((Nine.pow_le (by norm_num)).trans_eq (card_field 2 256).symm)
  have tags := regroup_tags (R := (resize frame t a).rings) big (large_field Common.q 11 (by norm_num))
    (a := bitGroups 256 le_rfl) (b := Tagged.lowSum) ⟨fun d d' ne => (bitGroups_parts 256 le_rfl d d' ne).imp fun g h => by
      simpa only [← up] using h, Tagged.lowSum_parts⟩
  exact {
    panels := fun _ => ⟨subset_univ _, (by decide : 2 * 4 + 1 ≤ #(univ : Finset (Fin 9)))⟩
    slots := fun
      | .top | .pass => frame.K.isSlot | .low => frame.F.isSlot
      | .mask => ((counted prime (by norm_num)).map (algebraMap _ (GaloisField prime 6))).slots.slot
    split := (Witness.rings_ok t a).split
    back := ⟨fun d => by rw [show (resize frame t a).rings.upTop d = algebraMap _ Big d from up d]; exact first_up 2 256 d, first_up Common.q 11, first_up prime 6⟩
    fields := ⟨Field.toIsField (GaloisField prime 6), Field.toIsField Big⟩
    large := fun
      | .top | .pass => wide
      | .low => one_div_le (le_of_le_of_eq (by norm_num) (card_field Common.q 11).symm)
      | .mask => one_div_le (le_of_le_of_eq (by norm_num) (card_field prime 6).symm)
    top := tags.1
    low := tags.2 }

/-! ## The claims -/
/-- **The premises of `First.DeployedBound` hold on this row,** for each way to read replies, and with tags before the check a written coordinator with no corrupt party can sign on the
functionality, at zero tag keys, as in `First.Honest.SignsOnRuns`. -/
theorem runs : chains.Serve printed ⟨2 ^ 67, 2 ^ 65⟩ ∧ ∃ t a, Wire.First.Ok (resize frame t a).rings (fun _ => univ) (bits 252) ∧ ∀ read, ∃ plan,
    let D : (resize frame t a).Deployment := ⟨plan, read⟩
    D.Ok (Common.q ^ 11) ∧ ∀ C', ∃ χ a₀ g, ∀ c msg, let X := Run.Beside.placed (D.rules ∅ C') false
      0 < (func X.profile X.matching).Pr (First.Honest.signing (fun _ => univ) X c ⟨1, 1⟩ χ a₀ g msg) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize frame t a) := ⟨_, _, roomy_resize frame (by norm_num : 256 * 512 * 23 + 9 * 66 ≤ 2 ^ 22)⟩
  obtain ⟨e⟩ : Nonempty ((resize frame t a).Row ↪ _ × _) :=
    Embedding.nonempty_of_card_le (Plain.card_rows.trans (room.pairs.trans_eq (Fintype.card_prod _ _).symm))
  have small : Common.q ^ 11 ≤ 2 ^ 256 := by norm_num
  have z := Witness.sized t a ∅ Tagged.eightOf
  obtain ⟨g⟩ : Nonempty (Fin 3 ↪ (resize frame t a).Dg) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, show Fintype.card (resize frame t a).Dg = _ from z.1.digest]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  refine ⟨⟨printed_ok, (Main.rows.1 _ _ _ by_rule).1, rfl, le_rfl, le_rfl⟩, t, a, rings_ok t a, fun read => ⟨Plain.plan e (fun _ => none, fun _ _ => default), ?_⟩⟩
  intro D
  have fine : D.Ok (Common.q ^ 11) := by
    refine ⟨printed_ok, frame_ok t a, ⟨by decide, by decide⟩, ⟨Field.toIsField Big, inferInstanceAs (CharP Big 2), (exists_generator 256).choose_spec,
      (Witness.setting_ok t a (C := ∅) (C' := Tagged.eightOf) (empty_subset _)).free ()⟩, fun o _ => Plain.plan_ok (frame_ok t a) room e _ o nofun,
      by norm_num, fun c => ?_⟩
    rcases c with _ | _ | _ | _
    · exact le_of_le_of_eq small (residues_galoisField 2 256).symm
    · obtain ⟨m, ⟨-, h⟩, -⟩ := z.1.odd
      exact le_of_eq h.symm
    · exact le_of_le_of_eq small (words_residues 16).symm
    · exact le_of_le_of_eq small (words_residues 40).symm
  exact ⟨fine, fun C' => ⟨(0, 0), ⟨0, (by norm_num : 0 < 256)⟩, g, fun c msg => First.signsOnRuns _ _ _ C' _ c _ _ _ _ _ g msg
    ⟨Run.Beside.joined ((deploys _ _ D _ fine).1 ∅ C' (empty_subset _)) false, rfl, fun _ => Subset.rfl⟩ (fun _ => rfl) (rings_ok t a) ⟨rfl, rfl⟩ rfl le_rfl
    le_rfl inside⟩⟩

/-- The engine's error on this frame. -/
theorem error_le {W : ℕ} (hW : W ≤ 2 ^ 192) : (resize frame t a).error (Common.q ^ 11) W (2 ^ 114) (2 ^ 62) ≤ 1.1 / 2 ^ 125 + W * (43 / 2 ^ 256) := by
  have z := Witness.sized t a ∅ Tagged.eightOf
  have form (F : Frame printed) (e₁ : Fintype.card F.Dg = 2 ^ 512) (e₂ : Fintype.card F.Mac = 2 ^ 256) (e₃ : residues F.K.Λ = 2 ^ 256)
      (e₄ : residues F.short.check.Λ = 2 ^ 256) (e₅ : residues F.long.check.Λ = 2 ^ 256) (e₆ : F.star = 2 ^ 256 - 1) (e₇ : F.most = 256) (e₈ : F.deep = 22)
      (e₉ : F.sums = 9) : F.error (Common.q ^ 11) W (2 ^ 114) (2 ^ 62) ≤ 1.1 / 2 ^ 125 + W * (43 / 2 ^ 256) := by
    have s := Printed.small (W := W) (Nat.cast_nonneg _) (by exact_mod_cast hW) (c := 524) (d := 524 * (2532 * 2 ^ 114) + 2 ^ 114) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have s0 := sq_nonneg ((524 : ℝ) * W + (524 * (2532 * 2 ^ 114) + 2 ^ 114))
    have w0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have e : ((((9 + 256 * 2 + 3) * (W + (2 + (9 + 1) * parts 22) * 2 ^ 114) + 2 ^ 114 : ℕ) : ℝ)) = 524 * W + (524 * (2532 * 2 ^ 114) + 2 ^ 114) := by
      rw [show parts 22 = 253 from rfl]; push_cast; ring
    rw [Frame.error, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, show printed.N = 9 from rfl, show printed.slots = 2 from rfl, e, show parts 22 = 253 from rfl]
    generalize ((524 : ℝ) * W + (524 * (2532 * 2 ^ 114) + 2 ^ 114)) ^ 2 = y at s s0
    norm_num [Common.q] at s ⊢
    linarith
  exact form _ z.1.digest z.1.mac (residues_galoisField 2 256) (words_residues 16) (words_residues 40) rfl rfl rfl rfl
/-- **The bound on this row, in numbers,** at the counts of `Printed.bound`, for each corrupt set of at most four holders. -/
theorem bound (D : (resize frame t a).Deployment) (hD : D.Ok (Common.q ^ 11)) (C : Finset printed.Party) (C' : Sets printed.Party printed.f) (hC : #C ≤ 4)
    (e : C'.1 = Run.widen printed C) (N : MoulinCores.Counts) (P : Opened → First.MailPlayer (resize frame t a) C C' (Bytes × Sig)) (W : ℕ) (E : End)
    (hQ : N.tries ≤ 2 ^ 67) (hT : N.tests ≤ 2 ^ 65) (hW : W ≤ 2 ^ 192) (hP : ∀ w, First.MailCalls (P w) W W W (2 ^ 114) ∧ First.Names (P w) (2 ^ 62)) (hE : E.Ok) :
    let X := D.rules C C'
    First.onMessages (fun _ => univ) N chains.draw X opened P ≤ bits 124 + W * bits 250 + 1.005 * N.tests * bits 166 + 1.315 * E.advantage (forger N C
      (Wire.First.translate (fun _ => univ) C C'.1 N (Wire.First.moving roundings (feigning fun w => First.translate (fun _ => univ) N X (First.through X (P w)))))) := by
  intro X
  refine (Main.endsOnEngineFirst _ _ _ D N chains _ _ E hD rfl (fun _ => Subset.rfl) ⟨printed_ok, (Main.rows.1 _ _ _ by_rule).1, rfl, hQ, hT⟩ (rings_ok t a)
    (Join.bits_pos _).le hE C C' hC e P _ _ _ _ _ (fun w => (hP w).1) fun w => (hP w).2).trans ((add_le_add_left (error_le t a hW) _).trans ?_)
  have s := Printed.small (W := W) (Nat.cast_nonneg _) (by exact_mod_cast hW) (c := 1) (d := 4 * 2 ^ 114 + 68 * (1026 * 2 ^ 114) + 64) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have s0 := sq_nonneg ((1 : ℝ) * W + (4 * 2 ^ 114 + 68 * (1026 * 2 ^ 114) + 64))
  have w0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have e : ((W + 4 * 2 ^ 114 + 68 * (1026 * 2 ^ 114) + 64 : ℕ) : ℝ) = 1 * W + (4 * 2 ^ 114 + 68 * (1026 * 2 ^ 114) + 64) := by push_cast; ring
  rw [endBound, show (resize frame t a).perMove = 1026 from rfl, e, Join.bits_ofNat 124, Join.bits_ofNat 250, Join.bits_ofNat 252, Join.bits_ofNat 198,
    Join.bits_ofNat 511, mul_assoc 1.005]
  generalize (N.tests : ℝ) * bits 166 = x, E.advantage _ = y, ((1 : ℝ) * W + (4 * 2 ^ 114 + 68 * (1026 * 2 ^ 114) + 64)) ^ 2 = u at s s0 ⊢
  norm_num at s ⊢
  linarith

/-- **The size of a batch.** One cap serves attempts, nonces and kits. It is 256 on both rows, the size of the pools that proofs/serac.md prices. On a frame in bounds it is at most
`2^20/1536` for each line of the chain, so a row with one line takes at most 682 items, and neither such a row nor the frame at 17 of 25 takes the 1,024 kits of the largest specified pool. -/
theorem pools (n : ℕ) : (Printed.sized t a n).most = 256 ∧ (resize frame t a).most = 256 ∧
    (∀ (p : Profile) (F : Frame p), F.Ok → F.most * 1536 ≤ 2 ^ 20 * F.e.lines) ∧
    ∀ F : Frame Printed.printed, F.Ok → F.e = Printed.twenty → F.most ≤ 682 := by
  refine ⟨rfl, rfl, fun p F h => ?_, fun F h e => ?_⟩
  · have c : 1536 ≤ F.e.groups * F.e.lines := by simpa using Fintype.card_le_of_embedding F.e.seat
    calc F.most * 1536 ≤ F.most * F.e.groups * F.e.lines := by rw [mul_assoc]; gcongr
      _ ≤ 2 ^ 20 * F.e.lines := by gcongr; exact h.sizes.2
  · have := h.sizes.2
    rw [e, show Printed.twenty.groups = 1536 from rfl] at this
    omega

end MoulinCores.Run.PrintedFirst
