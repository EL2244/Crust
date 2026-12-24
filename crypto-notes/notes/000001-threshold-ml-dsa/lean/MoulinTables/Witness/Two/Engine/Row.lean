import MoulinTables.Witness.Two.Engine.Layouts
import MoulinTables.Witness.Two.Wire.Rings
import MoulinTables.Witness.Two.Rows
import MoulinCores.Witness.Engine.Nine

/-! # Frames in two rounds

All holders prepare. Bits have points in the field with 256 elements, and values modulo powers of 2 in a Galois ring of degree 8 modulo `2^22`. Both
checks run in degree 256, and residues modulo `P` are checked in the field with `P^6` elements. A batch has up to 128 attempts and coins. Garblers and the
panel of the rows turn with the index of the attempt. The file specs/frazil.md takes these sizes at 17 of 25. At 7 of 10 proofs/frazil.md prices a field of 260
bits, and specs/seed-engine.md takes points in the
field with 16 elements. The map of coins, the nodes and the circuits come by choice, so these frames are not shown to be cheap. -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinCores.Run (Words)
open MoulinCores.Run.Witness (Packer Tower exists_tower)
open MoulinCores.Run.Witness.Nine (Small Big card_small card_big embed fifteen)
open MoulinCores.Wire.Witness (first first_up)
open MoulinTables.Witness (turned card_turned)
open MoulinTables.Wire.Witness (inv_card)
open MoulinTables.Two.Wire.Witness (AsInText primes_facts inv_clog)
open MoulinTables.Run (PlaceCircuit)

/-! ## Points modulo a smaller power of 2 -/
section Cut
variable {H σ : Type} (w : Words H σ 21) (m : ℕ)
/-- The ring of points modulo `2^m`. -/
abbrev Cut := w.R ⧸ Ideal.span {(2 : w.R) ^ m}
def down : w.R →+* Cut w m := Ideal.Quotient.mk _
theorem two_pow : (2 : Cut w m) ^ m = 0 := by
  rw [← map_ofNat (down w m) 2, ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
def upCut : ZMod (2 ^ m) →+* Cut w m := ZMod.castHom (ringChar.dvd (by exact_mod_cast two_pow w m)) _
variable {m} (h : m ≤ 22)
def prCut : Cut w m →+ ZMod (2 ^ m) :=
  QuotientAddGroup.lift (Ideal.span {(2 : w.R) ^ m}).toAddSubgroup ((ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m))).toAddMonoidHom.comp w.pr) fun y hy => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (show y ∈ Ideal.span {(2 : w.R) ^ m} from hy)
    change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (w.pr _) = 0
    rw [← map_ofNat w.alg 2, ← map_pow, w.linear, map_mul, map_pow, map_ofNat]
    exact mul_eq_zero_of_left (by have := ZMod.natCast_self (2 ^ m); rwa [Nat.cast_pow, Nat.cast_ofNat] at this) _
theorem prCut_linear (c y) : prCut w h (upCut w m c * y) = c * prCut w h y := by
  rw [← ZMod.natCast_zmod_val c, map_natCast, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
theorem prCut_one : prCut w h 1 = 1 := by
  change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (w.pr 1) = 1
  rw [w.one, map_one]
end Cut

/-! ## The rings, on `κ + 1` slots -/
/-- A profile in bounds in which at most 30 holders all prepare, with at most nine slots. -/
structure Site (p : Profile) (κ : ℕ) : Prop where
  (ok : p.Ok) (all : p.preparers = univ) (one : 1 ≤ p.f) (majority : 2 * p.f + 1 ≤ p.T) (sizes : p.T ≤ p.N ∧ p.N ≤ 30 ∧ κ ≤ 8)
  (prime : p.digit.Prime) (seeds : p.seeds + 1 = p.N.choose p.f)
variable {p : Profile} {κ : ℕ} (h : Site p κ)
include h in
theorem Site.many : 2 * p.f + 1 ≤ #p.preparers := by
  rw [h.all, card_univ, Fintype.card_fin]; exact h.majority.trans h.sizes.1
include h in
theorem Site.pos : p.N - 1 + 1 = p.N := by have := h.majority; have := h.sizes; omega
/-- The `c` holders from number `s` on, around the circle of all holders. -/
def arc (c s : ℕ) : Finset p.Party := (turned (p.N - 1) c s).map (finCongr h.pos).toEmbedding
theorem card_arc {c : ℕ} (hc : c ≤ p.N) (s) : #(arc h c s) = c := by rw [arc, card_map, card_turned (h.pos.symm ▸ hc)]
theorem arc_mono {c c' : ℕ} (hc : c ≤ c') (s) : arc h c s ⊆ arc h c' s :=
  map_subset_map.2 (map_subset_map.2 fun _ hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.trans_le hc⟩)
include h in
theorem exists_small : ∃ s : Spots p.Party (Fin (κ + 1)) Small, s.x (.inr 0) = 0 :=
  exists_spots Small (by have := h.sizes; rw [card_small]; simp; omega) 0
/-- Points and slots of bits. The first slot is 0. -/
def small : Spots p.Party (Fin (κ + 1)) Small := (exists_small h).choose
def tower : Tower 21 Small Big := (exists_tower embed 21).some
@[reducible] def words : Words p.Party (Fin (κ + 1)) 21 := tower.words (small h) fifteen
/-- The points of this ring, modulo `2^m`. -/
def cut (m : ℕ) : Spots p.Party (Fin (κ + 1)) (Cut (words h) m) := (tower.low.spots (small h)).map (down (words h) m)
theorem cardK : Fintype.card Big = 2 ^ 256 := Nat.card_eq_fintype_card.symm.trans card_big
def enc : Toss ≃ Big × Big := (Fintype.card_eq.1 (by
  rw [Fintype.card_prod, cardK, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  exact (pow_mul 2 8 64).symm)).some
instance (m : ℕ) (i : Fin 5) : Fact (primes m i).Prime := ⟨(primes_facts m i).1⟩
/-- Modulo each prime holder `j` stands at `j + 1`, and modulo `q` lane `s` stands at `-(s + 1)`. -/
def spotsQ : Spots p.Party (Fin (p.T - p.f + 1)) Fq :=
  primeSpots Common.q p.N _ (by have := h.sizes; rw [show Common.q = 8380417 from rfl]; omega)
@[inherit_doc spotsQ] def spotsP (i : Fin 5) : Spots p.Party (Fin 1) (Wire.Res p i) :=
  primeSpots (primes p.seeds i) p.N 1 (by have := h.sizes; have := (primes_facts p.seeds i).2; omega)
@[inherit_doc spotsQ] def spotsL : Spots p.Party (Fin 1) (GaloisField prime 6) :=
  (primeSpots prime p.N 1 (le_trans (by have := h.sizes; omega) (by norm_num : 31 ≤ prime))).map (algebraMap _ _)
theorem zeroQ : (spotsQ h).slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod Common.q))
theorem zeroP (i) : (spotsP h i).slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod (primes p.seeds i)))
theorem zeroL : (spotsL h).slots.a 0 = 0 :=
  (congrArg (algebraMap (ZMod prime) _) ((congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod prime)))).trans (map_zero _)
theorem zeroK : ((small h).map embed).slots.a 0 = 0 := (congrArg embed (exists_small h).choose_spec).trans (map_zero _)
theorem zeroCut (m) : (cut h m).slots.a 0 = 0 :=
  (congrArg (down (words h) m) ((congrArg tower.low.lift (exists_small h).choose_spec).trans (sub_self _))).trans (map_zero _)
theorem n_le (r : Row) : r.n ≤ 22 := by cases r <;> decide
@[reducible] def rings : Wire.Rings p where
  K := Big
  R₁ := Cut (words h) p.row.n
  R₂ := Cut (words h) (p.row.n - 1)
  Slot := Fin (κ + 1)
  slots := ⟨0⟩
  digit := ⟨h.prime.ne_zero⟩
  ptsK := ((small h).map embed).points
  ptsQ := (spotsQ h).points
  pts₁ := (cut h _).points
  pts₂ := (cut h _).points
  pts i := (spotsP h i).points
  slotK := ((small h).map embed).slots.a
  slot₁ := (cut h _).slots.a
  slot₂ := (cut h _).slots.a
  lanes := ⟨fun t => (spotsQ h).slots.a t.succ, fun _ _ e => (spotsQ h).slots.apart _ _ ((Fin.succ_injective _).ne e)⟩
  up₁ := upCut _ _
  pr₁ := prCut _ (n_le _)
  up₂ := upCut _ _
  pr₂ := prCut _ ((Nat.sub_le _ _).trans (n_le _))
  enc := enc
  len i := Nat.clog (primes p.seeds i) (2 ^ 256)
  len' := Nat.clog p.digit (2 ^ 256)
  batch a := a / 128
  garblers a := arc h (p.f + 1) (a % 128 * (p.f + 1))
  panel a := arc h (2 * p.f + 1) (a % 128 * (p.f + 1))
theorem cardL : Fintype.card (GaloisField prime 6) = prime ^ 6 := by rw [← Nat.card_eq_fintype_card, GaloisField.card prime 6 (by norm_num)]
theorem roles (a) : #((rings h).garblers a) = p.f + 1 ∧ #((rings h).panel a) = 2 * p.f + 1 :=
  have := h.majority; have := h.sizes
  ⟨card_arc h (by omega) _, card_arc h (by omega) _⟩
theorem rings_ok : (rings h).Ok (bits 256) :=
  ⟨h.majority, fun a => ⟨(roles h a).1.ge, arc_mono h (by omega) _, (roles h a).2.ge⟩,
    ⟨zeroK h ▸ ((small h).map embed).slots.slot 0, zeroQ h ▸ (spotsQ h).slots.slot 0, fun i => zeroP h i ▸ (spotsP h i).slots.slot 0⟩,
    fun t => ⟨((small h).map embed).slots.slot t, (cut h _).slots.slot t, (cut h _).slots.slot t⟩, fun t => (spotsQ h).slots.slot t.succ,
    ⟨prCut_linear (words h) (n_le _), prCut_one (words h) (n_le _), prCut_linear (words h) ((Nat.sub_le _ _).trans (n_le _)),
      prCut_one (words h) ((Nat.sub_le _ _).trans (n_le _))⟩, enc.injective, h.prime, inv_card cardK.ge,
    fun i => inv_clog (primes_facts _ i).1.one_lt, inv_clog h.prime.one_lt⟩
theorem rings_text : AsInText (rings h) 256 (κ + 1) :=
  ⟨cardK, ⟨by simp, fun a b e => ⟨((small h).map embed).slots.apart a b e, (cut h _).slots.apart a b e, (cut h _).slots.apart a b e⟩⟩,
    ⟨zeroK h, zeroCut h _, zeroCut h _⟩,
    fun t e => ((spotsQ h).slots.apart t.succ 0 t.succ_ne_zero).ne_zero (by rw [zeroQ, sub_zero]; exact e),
    ⟨fun _ => rfl, fun _ => enc.surjective⟩, ⟨fun _ => rfl, rfl⟩, fun a => ⟨(roles h a).1, (roles h a).2, h.all ▸ subset_univ _⟩⟩

/-! ## The frame -/
/-- Circuits that meet their premises. -/
structure Gates (r : Row) where
  (wide : PlaceCircuit 4) (narrow : PlaceCircuit 5) (kit : KitCircuit r)
  ok : wide.Draws (Row.signed r.wideMasses) ∧ narrow.Draws (Row.signed r.narrowMasses) ∧ kit.Ok
theorem nodes : 15 ≤ residues Big := fifteen.trans (card_big.trans (residues_galoisField 2 256).symm).le
theorem nodesL : 15 ≤ residues (GaloisField prime 6) := by rw [residues_galoisField]; norm_num
/-- The frame with the keys for covers `Φ`, before bundles, levels and pairs are sized. -/
@[reducible] def frame (Φ : Finset (Finset p.Party)) (g : Gates p.row) : Frame p where
  wide := g.wide
  narrow := g.narrow
  kit := g.kit
  most := 128
  R := rings h
  slots := inferInstanceAs (Fintype (Fin (κ + 1)))
  slot a := Fin.ofNat (κ + 1) a
  apart := ⟨(rings_ok h).zero, fun s => ((rings_ok h).slots s).1, (rings_ok h).lanes⟩
  node := (exists_nodes Big nodes).choose
  nodes := (exists_nodes Big nodes).choose_spec.1
  E := Small
  ptsE := (small h).points
  slotE := (small h).slots.a
  isSlotE := (small h).slots.slot
  prE := first 2 8
  oneE := by simpa using first_up 2 8 1
  embE := embed
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  words := words h
  down₁ := down _ _
  down₂ := down _ _
  L := GaloisField prime 6
  ptsL := (spotsL h).points
  zeroL := zeroL h ▸ (spotsL h).slots.slot 0
  up := algebraMap _ _
  pr := first prime 6
  back := first_up prime 6
  nodeL := (exists_nodes _ nodesL).choose
  nodesL := (exists_nodes _ nodesL).choose_spec.1
  Bundle := Empty
  carrier := nofun
  family := Φ
  top := 0
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Str := ℕ
  A := Unit
  B := Unit

variable (Φ : Finset (Finset p.Party)) (g : Gates p.row) (t a : ℕ)
theorem frame_ok : (resize (frame h Φ g) t a).Ok where
  circuits := g.ok
  preparers := h.many
  seeds := h.seeds
  panels _ := h.all ▸ ⟨fun _ => subset_univ _, fun _ => subset_univ _, subset_univ _⟩
  down₁ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  down₂ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  coin := enc.bijective
  batch _ := rfl
/-- The sizes: batches of up to 128, digests of 64 bytes, MACs of 32, residue fields of `2^256` and `P^6` elements, strings that are numbers, and the
rings and roles of the steps after a pass on `κ` slots. -/
structure Sized {p : Profile} (F : Frame p) (κ : ℕ) : Prop where
  most : F.most = 128
  hash : Fintype.card F.Dg = 2 ^ 512 ∧ Fintype.card F.Mac = 2 ^ 256
  fields : Fintype.card F.R.K = 2 ^ 256 ∧ residues F.words.check.Λ = 2 ^ 256 ∧ Fintype.card F.L = prime ^ 6
  strings : Nonempty (F.Str ≃ ℕ)
  text : AsInText F.R 256 κ
  slots : Fintype.card F.R.Slot = κ ∧ ∀ s, ∃ a < F.most, F.slot a = s
theorem sized : Sized (resize (frame h Φ g) t a) (κ + 1) := by
  refine ⟨rfl, ⟨Nat.card_eq_fintype_card.symm.trans ?_, Nat.card_eq_fintype_card.symm.trans ?_⟩,
    ⟨cardK, tower.high.residues_eq.trans card_big, cardL⟩, ⟨.refl _⟩, rings_text h, Fintype.card_fin _,
    fun s : Fin (κ + 1) => ⟨s, by have := h.sizes; show s.val < 128; omega, Fin.ext (Nat.mod_eq_of_lt s.2)⟩⟩
  · change Nat.card (Fin 512 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · change Nat.card (Fin 256 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
theorem Sized.large {p : Profile} {F : Frame p} {κ} (z : Sized F κ) :
    1 ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ Fintype.card F.R.K ∧ 2 ^ 256 ≤ residues F.words.check.Λ ∧ 2 ^ 256 ≤ Fintype.card F.L :=
  ⟨Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2 ▸ by norm_num⟩

/-! ## Packed places -/
variable (n : ℕ)
/-- Eight bits share a slot, along a basis of the field. -/
theorem bits_packs : ∃ P : Packer (resize (frame h Φ g) t a).bits 8, P.Reads := by
  let θ := Module.finBasisOfFinrankEq (ZMod 2) Small (GaloisField.finrank 2 (by norm_num))
  refine ⟨⟨⟨Small, (small h).points, (small h).slots⟩, fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c),
    fun c => (θ.coord c).toAddMonoidHom⟩, fun c c' v => ?_⟩
  · rintro _ ⟨v, rfl⟩ e
    rw [show v = 0 from ((frame h Φ g).bits.pr_up v).symm.trans e, map_zero]
    rfl
  · change θ.repr (θ c' * ZMod.castHom (dvd_refl 2) Small v) c = _
    rw [show ZMod.castHom (dvd_refl 2) Small = algebraMap (ZMod 2) Small from Subsingleton.elim _ _, mul_comm, ← Algebra.smul_def, map_smul,
      θ.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases z : c = c'
    · simp [z]
    · simp [z, Ne.symm z]
/-- The ways into bundles, for bits and for values modulo powers of 2. -/
def packer : ∀ s, Packer ((resize (frame h Φ g) t a).kind s) 8
  | .bit => (bits_packs h Φ g t a).choose
  | .ring m => (tower.packs (small h) fifteen card_small m).choose
  | .zero | .lane _ | .wide | .small _ | .key | .toss => ⟨⟨Small, (small h).points, (small h).slots⟩, fun _ => default, 0⟩
/-- The frame with its sizes and bundles. -/
abbrev packed := repack (resize (frame h Φ g) t a) (packer h Φ g t a) n
theorem packed_ok : (packed h Φ g t a n).Ok :=
  have z := frame_ok h Φ g t a
  ⟨z.circuits, z.preparers, z.seeds, z.panels, z.down₁, z.down₂, z.coin, z.batch⟩
theorem packed_sized : Sized (packed h Φ g t a n) (κ + 1) :=
  have z := sized h Φ g t a
  ⟨z.most, z.hash, z.fields, z.strings, z.text, z.slots⟩

end MoulinTables.Two.Run.Witness
