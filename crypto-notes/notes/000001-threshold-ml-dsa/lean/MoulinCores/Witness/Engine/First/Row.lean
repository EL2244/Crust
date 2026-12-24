import MoulinCores.Witness.Engine.Cheap
import MoulinCores.Witness.Wire.Tags
import MoulinCores.Witness.Engine.Chained
import MoulinCores.Statement.Engine.First.Translator

/-! # The premises of the first kind are met on the row 13 of 25 beside 12

All 25 holders prepare, deal in turn and form the panel, and all 13 signers hold dithers. There is one slot, at 0. A tag key has 256 elements of
the field with `q^11` elements, one for each root of `X^256 + 1`, and 24 of the field with `2^260` elements, one for 256 bits of the top. -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness
attribute [-instance] Slots.primeQ
namespace Tagged
/-- The chains of the row. -/
abbrev chains : Chains := ⟨(11, 183952503), (3, 81)⟩
/-- The row at the widths `v`, with the engine's rule for the lift. -/
abbrev row (v : ℝ × ℝ) : Profile := { ontoLate twelve alone with dev := v }
theorem late_ok : (ontoLate twelve alone).Ok := lateFits _ _ engines_ok.1 alone_ok
theorem exists_core : ∃ c : CoreCircuit twelve, c.holders = 13 ∧ c.Ok 11 10 ∧ c.Counted := circuitsCounted.2.2 twelve 11 10 13 engines_ok.1 (by decide)
def core : CoreCircuit twelve := exists_core.choose
theorem core_holders : core.holders = 13 := exists_core.choose_spec.1

abbrev Keys := (Fin 24 → Big) × (Fin 256 → GaloisField Common.q 11)
def topWeight (χ : Keys) (e : Place × Fin 4) : Big := ∑ g, χ.1 g * bitGroups 260 (by norm_num) g e
/-- At each root, the values of the six polynomials form one element. This is `atRoots`, for each proof that `q` is prime. -/
def rootSum (h : Fact Common.q.Prime) (g : Fin 256) (i : Place) : GaloisField Common.q 11 :=
  start Common.q 11 6 (by norm_num) i.divNat * algebraMap Fq _ (Slots.rt g ^ i.modNat.val)
theorem rootSum_parts (h : Fact Common.q.Prime) (δ : Vec 6 Fq) (ne : δ ≠ 0) : ∃ g, ∑ i, rootSum h g i * algebraMap Fq _ (δ i) ≠ 0 := by
  obtain rfl : h = primeModulus := rfl
  exact atRoots_parts δ ne
def lowSum : Fin 256 → Place → GaloisField Common.q 11 := rootSum _
def lowWeight (χ : Keys) (i : Place) : GaloisField Common.q 11 := ∑ g, χ.2 g * lowSum g i
theorem lowSum_parts (δ : Vec 6 Fq) (ne : δ ≠ 0) : ∃ g, ∑ i, lowSum g i * algebraMap Fq (GaloisField Common.q 11) (δ i) ≠ 0 := rootSum_parts _ δ ne
def eightOf : Sets seventeen.Party seventeen.f := ⟨(Iio 8 : Finset (Fin 25)), by decide⟩

/-- The frame, before levels and pairs are sized. -/
@[reducible] def base : Frame (ontoLate twelve alone) where
  e := twelve
  core := core
  nonce := nonceCircuit_small.choose
  kit := (kitCircuit_small (k := 320) (.inl rfl)).choose
  most := 128
  turns := 24
  wait _ := 0
  named := id
  coins := id
  home g := if g.val < 154 then (0 : Fin 2) else (1 : Fin 2)
  preparers _ := univ
  dealer _ t a g := (Equiv.addRight (Fin.ofNat 25 (t + a + g))).toEmbedding
  holder c _ := (Fin.castLEEmb core_holders.le).trans (firstSigners late_ok c)
  Position := Fin 1
  groupSlot _ _ := 0
  nonceSlot _ := 0
  kitSlot _ := 0
  Bundle := Empty
  carrier := nofun
  family := ∅
  E := Small
  ptsE := Witness.frame.ptsE
  slotE := Witness.frame.slotE
  isSlotE := Witness.frame.isSlotE
  prE := first 2 5
  oneE := Witness.frame.oneE
  K := Witness.frame.K
  F := Witness.frame.F
  embE := embed
  prK := first 2 260
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  ptsQ := Witness.frame.ptsQ
  slotQ := Witness.frame.slotQ
  isSlotQ := Witness.frame.isSlotQ
  embQ := algebraMap _ (GaloisField Common.q 11)
  prF := first Common.q 11
  ptsP := Witness.frame.ptsP
  slotP := Witness.frame.slotP
  isSlotP := Witness.frame.isSlotP
  L := GaloisField prime 6
  embP := algebraMap _ _
  prL := first prime 6
  ptsL := Witness.frame.ptsL
  slotL := Witness.frame.slotL
  short := words 16
  long := words 40
  Weights := Keys
  weighTop := topWeight
  weighLow := lowWeight
  keeper := firstSigners (p := ontoLate twelve alone) late_ok
  sums := 9
  θ := Witness.frame.θ
  w := Witness.frame.w
  star := units 260
  deep := 20
  top := 0
  tagged := true
  lowKeys := 256
  topKeys := 24
  keyLow := (·.2)
  keyTop := (·.1)
  sumLow := lowSum
  sumTop := bitGroups 260 (by norm_num)
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Str := ℕ
  A := Unit
  B := Unit
/-- The frame at the widths `v`. -/
abbrev frame (v : ℝ × ℝ) : Frame (row v) := widen base v

theorem seeds : (25 : ℕ).choose 12 ≤ 2 ^ 23 := by decide +kernel
variable (v : ℝ × ℝ) (t a : ℕ)
theorem base_ok : (resize base t a).Ok where
  engine := ⟨engines_ok.1, le_rfl, fun i => by
    show (if i.val < 768 then (0 : Fin 2) else 1) = if i.val / 768 * 154 + i.val % 768 % 154 < 154 then 0 else 1
    exact if_congr (by omega) rfl rfl⟩
  circuits := ⟨exists_core.choose_spec.2.1, nonceCircuit_small.choose_spec.1, (kitCircuit_small (k := 320) (.inl rfl)).choose_spec.1⟩
  coins _ _ := (PMF.map_id _).symm
  lift := ontoLate_lift twelve alone
  roles c := ⟨subset_univ _, (by decide : 2 * 12 + 1 ≤ #(univ : Finset (Fin 25))), fun _ _ _ _ => mem_univ _,
    fun _ _ => ((ontoLate twelve alone).signers c).orderEmbOfFin_mem (late_ok.sizes.2.2 c) _⟩
  holders := core_holders.ge
  points := ⟨fun _ => rfl, fun _ => rfl⟩
  slots := ⟨fun _ => rfl, fun _ => rfl⟩
  sizes := ⟨seeds, (by norm_num : 128 * 308 ≤ 2 ^ 20)⟩
  tags _ := ⟨fun χ i => show lowWeight χ i = ∑ g : Fin 256, χ.2 g * lowSum g i from rfl,
    fun χ e => show topWeight χ e = ∑ g : Fin 24, χ.1 g * bitGroups 260 (by norm_num) g e from rfl⟩
theorem frame_ok : (resize (frame v) t a).Ok := widen_ok (base_ok t a)
instance (C : Finset (row v).Party) (C' : Sets (row v).Party (row v).f) : ((resize (frame v) t a).setting C C').Chosen := ⟨C'⟩
theorem setting_ok {C : Finset (row v).Party} {C' : Sets (row v).Party (row v).f} (h : C ⊆ C'.1) : ((resize (frame v) t a).setting C C').Ok where
  one := (by norm_num : 1 ≤ 12)
  within := h
  field := Field.toIsField Big
  char := inferInstanceAs (CharP Big 2)
  order := (exists_generator 260).choose_spec
  pointE _ := rfl
  slotE _ := rfl
  pointQ _ _ := rfl
  slotQ _ _ := rfl
  sizes _ := Proof.largeFits _
  free := (Witness.setting_ok t a (C := ∅) (C' := eightOf) (empty_subset _)).free
theorem rings_ok : Wire.First.Ok (resize (frame v) t a).rings (fun _ => univ) (bits 252) := by
  have big := large_field 2 260 (Nat.pow_le_pow_right two_pos (by norm_num))
  have up (d : ZMod 2) : (d.val : Big) = algebraMap _ _ d := by rw [← map_natCast (algebraMap (ZMod 2) Big), ZMod.natCast_zmod_val]
  have wide : 1 / (Fintype.card Big : ℝ) ≤ bits 252 := one_div_le ((pow_le (by norm_num)).trans_eq (card_field 2 260).symm)
  have tags := regroup_tags (R := (resize (frame v) t a).rings) big (large_field Common.q 11 (by norm_num))
    (a := bitGroups 260 (by norm_num)) (b := lowSum) ⟨fun d d' ne => (bitGroups_parts 260 (by norm_num) d d' ne).imp fun g h => by
      simpa only [← up] using h, lowSum_parts⟩
  exact {
    panels := fun _ => ⟨subset_univ _, (by decide : 2 * 12 + 1 ≤ #(univ : Finset (Fin 25)))⟩
    slots := (Witness.rings_ok t a).slots
    split := (Witness.rings_ok t a).split
    back := (Witness.rings_ok t a).back
    fields := ⟨Field.toIsField (GaloisField prime 6), Field.toIsField Big⟩
    large := fun
      | .top | .pass => wide
      | .low => one_div_le (le_of_le_of_eq (by norm_num) (card_field Common.q 11).symm)
      | .mask => one_div_le (le_of_le_of_eq (by norm_num) (card_field prime 6).symm)
    top := tags.1
    low := tags.2 }
theorem sized (C C') : ((resize (frame v) t a).setting C C').Sized 260 ∧ ∀ b, residues (((resize (frame v) t a).setting C C').more b).Λ = 2 ^ 260 :=
  have h := Witness.sized t a ∅ eightOf
  ⟨⟨h.1.two, ⟨(), ⟨rfl, residues_galoisField Common.q 11⟩, fun _ => rfl⟩, h.1.star, h.1.digest, h.1.mac⟩, h.2⟩

theorem core_sizes : core.kept = 18 ∧ core.make.Within 766 25 1 52 ∧ core.carry.Within 19 5 14 38 := by
  obtain ⟨a, -, b, -, d, -⟩ := exists_core.choose_spec.2.2
  have h : exists_core.choose.holders = 13 := core_holders
  exact ⟨a, within_mono b (by decide +kernel) (by decide) rfl (by decide +kernel), within_mono d (by rw [h]; rfl) rfl (by rw [h]) (by rw [h]; rfl)⟩
theorem rows_frame : rows (frame v) ≤ 9000 * 9000 := by
  obtain ⟨-, ⟨a, -⟩, b, -⟩ := core_sizes
  obtain ⟨-, ⟨c, -⟩, -⟩ := nonceCircuit_small.choose_spec.2
  obtain ⟨-, ⟨d, -⟩, -, ⟨e, -⟩, -⟩ := (kitCircuit_small (k := 320) (.inl rfl)).choose_spec.2
  rw [rows_eq]
  exact le_trans (b := 128 * (308 * (25 * 29 + 766) + 258 + 3 * 25 + 1536 * 19 + 1280 * (86 + 11) + 678 + 41 + 137) + (2 + 25 * (210 + 1)))
    (Nat.add_le_add (Nat.mul_le_mul_left _ (by gcongr <;> exact le_rfl)) (by decide : 2 + 25 * (parts 20 + 1) ≤ _)) (by norm_num)
theorem products_frame : products (frame v) ≤ 1310 := by
  have up {ι : Type} [Fintype ι] {g : ι → ℕ} {n} (h : ∀ i, g i ≤ n) : univ.sup g ≤ n := Finset.sup_le fun i _ => h i
  obtain ⟨-, ⟨-, -, a⟩, -, -, b⟩ := core_sizes
  obtain ⟨-, ⟨-, -, c⟩, c'⟩ := nonceCircuit_small.choose_spec.2
  obtain ⟨-, ⟨-, -, d⟩, -, ⟨-, -, e⟩, -⟩ := (kitCircuit_small (k := 320) (.inl rfl)).choose_spec.2
  have := up fun i => (a i).1; have := up fun i => (b i).1; have := up fun i => (exists_core.choose_spec.2.2.2.1 i).1
  have := up fun i => (c i).1; have := up fun i => (c' i).1; have := up fun i => (d i).1; have := up fun i => (e i).1
  exact le_trans (by unfold products; gcongr <;> assumption) (by norm_num : 1280 + 1 + 14 + 2 + 1 + 1 + 1 + 1 ≤ 1310)
theorem products_resize {p : Profile} (F : Frame p) : products (resize F t a) = products F := rfl
theorem widen_all {p : Profile} {F : Frame p} (h : ∀ c, F.preparers c = univ) (c) : univ ⊆ (resize (widen F v) t a).preparers c := (h c).ge
theorem roomy_of (h₁ : 9000 * 9000 ≤ a * a) (h₂ : 9000 * 9000 * 1310 < 8 ^ t) : Roomy (resize (frame v) t a) := by
  refine ⟨(by norm_num : 128 * 308 * 23 + 9 * 66 ≤ 2 ^ 20), ?_, ?_⟩ <;> rw [rows_resize]
  · have : Fintype.card (resize (frame v) t a).A = a := Fintype.card_fin _
    exact (rows_frame v).trans (h₁.trans_eq (congrArg₂ (· * ·) this this).symm)
  · rw [products_resize]; exact (Nat.mul_le_mul (rows_frame v) (products_frame v)).trans_lt h₂
theorem roomy : Roomy (resize (frame v) 13 9000) := roomy_of v 13 9000 le_rfl (by norm_num)
theorem tagged_of (room : Roomy (resize (frame v) t a)) (ok : (row v).Ok) {C C'} (h : C ⊆ C'.1) (read) : ∃ layout,
    First.Tagged (F := resize (frame v) t a) (fun _ => univ) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) := by
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  obtain ⟨layout, lay⟩ := layouts_exist (frame_ok v _ _) room C C' read
  refine ⟨layout, ⟨ok, frame_ok _ _ _, setting_ok _ _ _ h, lay, by norm_num, fun c => ?_⟩, rfl,
    widen_all v t a (F := base) fun _ => rfl⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small (sized _ _ _ C C').1.two.symm
  · exact (residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small ((sized _ _ _ C C').2 b).symm
theorem tagged (ok : (row v).Ok) {C C'} (h : C ⊆ C'.1) (read) : ∃ layout,
    First.Tagged (F := resize (frame v) 13 9000) (fun _ => univ) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) :=
  tagged_of v 13 9000 (roomy v) ok h read
theorem late_own {e : Engine} {p : Profile} (h : (ontoLate e p).Ok) : Profile.Ok { ontoLate e p with dev := p.dev } := h
theorem met : chains.Fit ∧ (row chains.dev).Ok :=
  have met := chains_met (alone, chains) (.head _)
  ⟨met.1, late_widen (e := twelve) (p := alone) late_ok met.2⟩
end Tagged
open Tagged

/-- What the row shows at the widths `v`. -/
def TaggedRow (v : ℝ × ℝ) : Prop := ∃ F : Frame (row v), F.nonce.Counted ∧ F.kit.Counted ∧ F.core.Counted ∧
  (F.most = 128 ∧ F.turns = 24 ∧ F.deep = 20 ∧ F.top = 13 ∧ Fintype.card F.A = 9000 ∧ Fintype.card F.B = 9000) ∧
  (F.lowKeys = 256 ∧ F.topKeys = 24 ∧ Fintype.card F.Position = 1 ∧ Bijective fun χ => (F.keyLow χ, F.keyTop χ)) ∧
  Wire.First.Ok F.rings (fun _ => univ) (bits 252) ∧ Nonempty (F.Str ≃ ℕ) ∧ F.perMove = 514 ∧
  ∀ (C : Finset (row v).Party) (C' : Sets (row v).Party (row v).f), C ⊆ C'.1 → (F.setting C C').Sized 260 ∧
    (∀ b, residues ((F.setting C C').more b).Λ = 2 ^ 260) ∧ ∀ read, ∃ layout,
      First.Tagged (F := F) (fun _ => univ) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) ∧
      Capped (F := F) (C := C) (C' := C') ⟨layout, read⟩ (2 ^ 127) (2 ^ 114) ∧ 2 ^ 127 + 4 * (F.perMove * 2 ^ 114) ≤ 2 ^ 128
theorem taggedRow (v) (ok : (row v).Ok) : TaggedRow v :=
  ⟨resize (Tagged.frame v) 13 9000, nonceCircuit_small.choose_spec.2, (kitCircuit_small (k := 320) (.inl rfl)).choose_spec.2,
    Tagged.exists_core.choose_spec.2.2, ⟨rfl, rfl, rfl, rfl, Fintype.card_fin _, Fintype.card_fin _⟩,
    ⟨rfl, rfl, Fintype.card_fin 1, (Equiv.prodComm _ _).bijective⟩, Tagged.rings_ok _ _ _, ⟨.refl _⟩, rfl, fun C C' h =>
    ⟨(Tagged.sized _ _ _ C C').1, (Tagged.sized _ _ _ C C').2, fun read => (tagged v ok h read).imp fun _ t => ⟨t,
      ⟨by show 2 ^ 127 + (2 + (Fintype.card (Fin 25) + 1) * parts 20) * 2 ^ 114 ≤ _; rw [Fintype.card_fin]; norm_num [parts], by norm_num,
        (by norm_num : 25 + 128 * 2 + 2 ≤ 2 ^ 32)⟩, (by norm_num : 2 ^ 127 + 4 * ((128 * (2 + 2) + 2) * 2 ^ 114) ≤ 2 ^ 128)⟩⟩⟩
/-- **The premises of the first kind hold together** on the row 13 of 25 beside 12, with exact noise and at the widths of the chains. All 25 holders
form the panel. Circuits are counted, tag keys have the sizes of section 2 of proofs/cores.md, and `2^127` calls of each hash with `2^114` moves meet the caps. -/
theorem first_row : TaggedRow alone.dev ∧ Tagged.chains.Serve (row Tagged.chains.dev) ⟨2 ^ 67, 2 ^ 65⟩ ∧ TaggedRow Tagged.chains.dev :=
  ⟨taggedRow _ (late_own late_ok), ⟨Tagged.met.2, Tagged.met.1, rfl, le_rfl, le_rfl⟩, taggedRow _ Tagged.met.2⟩

end MoulinCores.Run.Witness
