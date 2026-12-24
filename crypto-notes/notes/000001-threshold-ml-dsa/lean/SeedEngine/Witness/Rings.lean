import SeedEngine.Witness.Galois
import SeedEngine.Statement.Sharing
import SeedEngine.Statement.Slots
import Mathlib.Tactic.NormNum.Prime

/-! # The rings of the table exist

Each row of the table of rings gives a kind of values and a check ring with fifteen nodes: bits with points in a field of
characteristic 2, values modulo `2ⁿ` with points in a Galois ring, and residues modulo a prime. The public maps between them are
values of `Kind.Map`. Fields and rings are fixed up to isomorphism only, and no modulus is named. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Module

/-- Points for holders and slots in one ring. All differences are units. -/
structure Spots (H σ R : Type) [CommRing R] where
  x : H ⊕ σ → R
  apart : ∀ u v, u ≠ v → IsUnit (x u - x v)

namespace Spots
variable {H σ R R' : Type} [CommRing R] [CommRing R'] (s : Spots H σ R)

/-- The points of the holders. -/
def points : Points H R := ⟨fun j => s.x (.inl j), fun _ _ h => s.apart _ _ (Sum.inl_injective.ne h)⟩

/-- The slots. -/
def slots : Slots s.points σ :=
  ⟨fun t => s.x (.inr t), fun _ _ => s.apart _ _ Sum.inr_ne_inl, fun _ _ h => s.apart _ _ (Sum.inr_injective.ne h)⟩

/-- The images under a map of rings. -/
def map (φ : R →+* R') : Spots H σ R' := ⟨fun u => φ (s.x u), fun u v h => map_sub φ _ _ ▸ (s.apart u v h).map φ⟩

/-- Distinct elements of a field. -/
def ofField {K : Type} [Field K] (e : H ⊕ σ ↪ K) : Spots H σ K :=
  ⟨e, fun _ _ h => (sub_ne_zero.2 (e.injective.ne h)).isUnit⟩
end Spots

variable {H σ : Type}

/-- A finite field with enough elements has points and slots, with one chosen slot at zero. -/
theorem exists_spots [Finite H] [Finite σ] (K : Type) [Field K] [Finite K] (h : Nat.card H + Nat.card σ ≤ Nat.card K) (s₀ : σ) :
    ∃ s : Spots H σ K, s.x (.inr s₀) = 0 := by
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (H ⊕ σ)
  obtain ⟨e⟩ : Nonempty (H ⊕ σ ↪ K) := Embedding.nonempty_of_card_le (by
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_sum])
  exact ⟨.ofField (e.trans (Equiv.subRight (e (.inr s₀))).toEmbedding), sub_self _⟩

/-! ## Kinds -/

/-- **Whole values.** An element of a finite ring is a value with points in that ring. Residues are of this form too. -/
def whole {Λ : Type} [CommRing Λ] [Fintype Λ] (s : Spots H σ Λ) : Kind H σ where
  V := Λ
  P := Λ
  pts := s.points
  slot := s.slots.a
  isSlot := s.slots.slot
  W := ⊤
  pr := .id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- The powers of a generator of the field with `2 ^ m` elements, a basis that begins with 1. -/
def powers (m : ℕ) : PowerBasis (ZMod 2) (GaloisField 2 m) := Field.powerBasisOfFiniteOfSeparable _ _

theorem powers_first (m : ℕ) : (powers m).basis ⟨0, (powers m).dim_pos⟩ = 1 := by simp

/-- **Bits,** with points in the field with `2 ^ m` elements. The map `pr` takes coordinate 0. -/
def bits {m : ℕ} (s : Spots H σ (GaloisField 2 m)) : Kind H σ where
  V := ZMod 2
  P := GaloisField 2 m
  pts := s.points
  slot := s.slots.a
  isSlot := s.slots.slot
  W := (algebraMap (ZMod 2) _).range
  pr := ((powers m).basis.coord ⟨0, (powers m).dim_pos⟩).toAddMonoidHom
  up := algebraMap _ _
  up_mem v := ⟨v, rfl⟩
  pr_up := repr_algebraMap _ (powers_first m)

theorem pow_dvd_sixteen {n : ℕ} (hn : n ≤ 4) : 2 ^ n ∣ 16 := pow_dvd_pow 2 hn

variable {d n : ℕ} [NeZero d] (G : Galois d)

/-- **Values modulo `2ⁿ`** for `n ≤ 4`, with points in a Galois ring. Wires hold integers modulo 16, and `pr` takes coordinate 0
modulo `2ⁿ`. -/
def words (hn : n ≤ 4) (t : Spots H σ G.R) : Kind H σ where
  V := ZMod (2 ^ n)
  P := G.R
  pts := t.points
  slot := t.slots.a
  isSlot := t.slots.slot
  W := (algebraMap (ZMod 16) _).range
  pr := (ZMod.castHom (pow_dvd_sixteen hn) (ZMod (2 ^ n))).toAddMonoidHom.comp (G.basis.coord 0).toAddMonoidHom
  up v := (v.val : G.R)
  up_mem v := ⟨v.val, map_natCast _ _⟩
  pr_up v := by
    change ZMod.castHom (pow_dvd_sixteen hn) (ZMod (2 ^ n)) (G.basis.repr _ 0) = v
    rw [← map_natCast (algebraMap (ZMod 16) G.R), repr_algebraMap _ G.first, map_natCast, ZMod.natCast_zmod_val]

theorem words_pr (hn : n ≤ 4) (t : Spots H σ G.R) (y : G.R) :
    (words G hn t).pr y = ((G.basis.repr y 0).val : ZMod (2 ^ n)) := by
  change ZMod.castHom (pow_dvd_sixteen hn) (ZMod (2 ^ n)) (G.basis.repr y 0) = _
  rw [ZMod.castHom_apply, ZMod.natCast_val]

theorem Galois.algebraMap_injective : Injective (algebraMap (ZMod 16) G.R) :=
  LeftInverse.injective (g := fun y => G.basis.repr y 0) (repr_algebraMap _ G.first)

/-- **The factor `2⁴⁻ⁿ` tests a value.** On the values of wires, `2⁴⁻ⁿ w` is zero exactly if `pr` reads zero. -/
theorem words_zero (hn : n ≤ 4) (t : Spots H σ G.R) :
    ∀ w ∈ (words G hn t).W, 2 ^ (4 - n) * w = 0 ↔ (words G hn t).pr w = 0 := by
  rintro _ ⟨c, rfl⟩
  change (2 : G.R) ^ (4 - n) * algebraMap (ZMod 16) G.R c = 0 ↔ _
  rw [words_pr, repr_algebraMap _ G.first, ← map_ofNat (algebraMap (ZMod 16) G.R) 2, ← map_pow, ← map_mul,
    map_eq_zero_iff _ G.algebraMap_injective]
  change _ ↔ (_ : ZMod (2 ^ n)) = 0
  revert c
  interval_cases n <;> decide

/-- Holder `j` stands at `j + 1` and slot `s` at `-s`, modulo a prime `p ≥ N + κ`. -/
def primeSpots (p N κ : ℕ) [Fact p.Prime] (h : N + κ ≤ p) : Spots (Fin N) (Fin κ) (ZMod p) :=
  .ofField ⟨Sum.elim (fun j => (j : ℕ) + 1) fun s => -(s : ℕ), by
    have key : ∀ a b : ℕ, a < p → b < p → (a : ZMod p) = b → a = b := fun a b ha hb e => by
      simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using (ZMod.natCast_eq_natCast_iff' a b p).1 e
    have mix : ∀ (j : Fin N) (s : Fin κ), ((j : ℕ) : ZMod p) + 1 ≠ -((s : ℕ) : ZMod p) := fun j s e =>
      absurd (key (j + 1 + s) 0 (by omega) (Fact.out : p.Prime).pos (by push_cast; linear_combination e)) (by omega)
    rintro (j | s) (l | t) e
    · exact congrArg _ (Fin.ext (key _ _ (by omega) (by omega) (add_right_cancel e)))
    · exact absurd e (mix _ _)
    · exact absurd e.symm (mix _ _)
    · exact congrArg _ (Fin.ext (key _ _ (by omega) (by omega) (neg_injective e)))⟩

/-- **Residues modulo a prime `p > N`** are whole values, with the points `1, …, N` and the slot 0. -/
theorem prime_row (p N : ℕ) [Fact p.Prime] (h : N < p) :
    (∀ j, (whole (primeSpots p N 1 h)).pts.x j = ((j.val + 1 : ℕ) : ZMod p)) ∧ (whole (primeSpots p N 1 h)).slot 0 = 0 :=
  ⟨fun _ => (Nat.cast_succ _).symm, (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod p))⟩

/-- **Bits for `N < 2 ^ m` holders,** with the slot 0. -/
theorem bit_row (m N : ℕ) [NeZero m] (h : N < 2 ^ m) : ∃ s : Spots (Fin N) Unit (GaloisField 2 m), (bits s).slot () = 0 :=
  exists_spots _ (by rw [GaloisField.card 2 m (NeZero.ne m)]; simpa using h) ()

/-! ## Public maps -/

/-- A map of rings that keeps points, slots and values is a public map. -/
def mapOfHom {k k' : Kind H σ} (φ : k.P →+* k'.P) (point : ∀ j, φ (k.pts.x j) = k'.pts.x j) (slot : ∀ s, φ (k.slot s) = k'.slot s)
    (value : ∀ y ∈ k.W, φ y ∈ k'.W) : k.Map k' :=
  ⟨φ, fun j y => (map_mul φ _ y).trans (point j ▸ rfl), fun s y => (map_mul φ _ y).trans (slot s ▸ rfl), value⟩

/-- A public map, then a public coefficient. -/
def mapScale {k k' : Kind H σ} (h : k.Map k') (c : k'.P) (hc : c ∈ k'.W) : k.Map k' :=
  ⟨(AddMonoidHom.mulLeft c).comp h.map, fun j y => (congrArg (c * ·) (h.point j y)).trans (mul_left_comm _ _ _),
    fun s y => (congrArg (c * ·) (h.slot s y)).trans (mul_left_comm _ _ _), fun y hy => k'.W.mul_mem hc (h.value y hy)⟩

/-- **Times `2⁴⁻ⁿ`,** from values modulo `2ⁿ` to values modulo 16. -/
def raise (hn : n ≤ 4) (t : Spots H σ G.R) : (words G hn t).Map (words G le_rfl t) :=
  mapScale (mapOfHom (.id G.R) (fun _ => rfl) (fun _ => rfl) fun _ h => h) ((2 : G.R) ^ (4 - n)) ⟨2 ^ (4 - n), by simp [map_ofNat]⟩

/-- The raised point reads as `2⁴⁻ⁿ` times the value. -/
theorem raise_pr (hn : n ≤ 4) (t : Spots H σ G.R) (y : G.R) : (words G le_rfl t).pr ((raise G hn t).map y) =
    (2 ^ (4 - n) * ZMod.val (n := 2 ^ n) ((words G hn t).pr y) : ZMod (2 ^ 4)) := by
  have : (raise G hn t).map y = ((2 : ZMod 16) ^ (4 - n)) • y := by
    rw [Algebra.smul_def, map_pow, map_ofNat]; rfl
  rw [this, words_pr, words_pr, map_smul, Finsupp.smul_apply]
  generalize G.basis.repr y 0 = c
  change (((2 : ZMod 16) ^ (4 - n) • c).val : ZMod (2 ^ 4)) = 2 ^ (4 - n) * ((c.val : ZMod (2 ^ n))).val
  revert c
  interval_cases n <;> decide

variable {G}

/-- A lift of each element of the residue field. Zero lifts to zero. -/
def Galois.lift (G : Galois d) (z : GaloisField 2 d) : G.R := surjInv G.onto z - surjInv G.onto 0

theorem Galois.red_lift (z : GaloisField 2 d) : G.red (G.lift z) = z := by simp [Galois.lift, surjInv_eq]

theorem Galois.eight_congr {a b : G.R} (h : G.red a = G.red b) : 8 * a = 8 * b := by
  obtain ⟨c, hc⟩ := (G.ker (a - b)).1 (by rw [map_sub, h, sub_self])
  linear_combination 8 * hc + c * G.sixteen

/-- Points and slots lift from the residue field to the Galois ring. -/
def Spots.lift (s : Spots H σ (GaloisField 2 d)) (G : Galois d) : Spots H σ G.R :=
  ⟨fun u => G.lift (s.x u), fun u v h => (G.isUnit_iff _).2 (by
    rw [map_sub, G.red_lift, G.red_lift]; exact (s.apart u v h).ne_zero)⟩

variable {s : Spots H σ (GaloisField 2 d)} {t : Spots H σ G.R} (lifts : ∀ u, G.red (t.x u) = s.x u)

theorem Galois.red_algebraMap (c : ZMod 16) :
    G.red (algebraMap (ZMod 16) G.R c) = algebraMap (ZMod 2) _ (c.val : ZMod 2) := by
  rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, ZMod.natCast_zmod_val, map_natCast]

/-- **Modulo 2,** from values modulo `2ⁿ` to bits. -/
def halve (hn : n ≤ 4) : (words G hn t).Map (bits s) :=
  mapOfHom G.red (fun _ => lifts _) (fun _ => lifts _) (by rintro _ ⟨c, rfl⟩; exact ⟨_, (Galois.red_algebraMap c).symm⟩)

/-- A value modulo 2 reads as its parity. -/
theorem halve_pr (hn : n + 1 ≤ 4) : ∀ w ∈ (words G hn t).W,
    (bits s).pr ((halve lifts hn).map w) = parity ((words G hn t).pr w) := by
  rintro _ ⟨c, rfl⟩
  rw [words_pr, repr_algebraMap _ G.first]
  refine ((congrArg (bits s).pr (Galois.red_algebraMap c)).trans ((bits s).pr_up _)).trans ?_
  change (c.val : ZMod 2) = parity (c.val : ZMod (2 ^ (n + 1)))
  revert c
  have : n ≤ 3 := by omega
  interval_cases n <;> decide

/-- Eight times a lift does not depend on the lift. -/
def Galois.eightfold (G : Galois d) : GaloisField 2 d →+ G.R :=
  .mk' (fun z => 8 * G.lift z) fun _ _ => (G.eight_congr (by simp only [map_add, G.red_lift])).trans (mul_add _ _ _)

theorem Galois.eightfold_red (y : G.R) : G.eightfold (G.red y) = 8 * y := G.eight_congr (G.red_lift _)

theorem Galois.eightfold_mul (y : G.R) (z : GaloisField 2 d) : G.eightfold (G.red y * z) = y * G.eightfold z :=
  (G.eight_congr (by simp only [map_mul, G.red_lift])).trans (mul_left_comm _ _ _)

theorem Galois.eightfold_bit (c : ZMod 2) :
    G.eightfold (algebraMap (ZMod 2) _ c) = algebraMap (ZMod 16) G.R (8 * c.val) := by
  rw [map_mul, map_ofNat, map_natCast, ← G.eightfold_red, map_natCast, ← map_natCast (algebraMap (ZMod 2) _),
    ZMod.natCast_zmod_val]

/-- **Times 8,** from bits to values modulo 16. -/
def eight : (bits s).Map (words G le_rfl t) where
  map := G.eightfold
  point _ (y : GaloisField 2 d) := (congrArg (fun z => G.eightfold (z * y)) (lifts _).symm).trans (G.eightfold_mul _ y)
  slot _ (y : GaloisField 2 d) := (congrArg (fun z => G.eightfold (z * y)) (lifts _).symm).trans (G.eightfold_mul _ y)
  value := by rintro _ ⟨c, rfl⟩; exact ⟨_, (G.eightfold_bit c).symm⟩

/-- A bit times 8 reads as 0 or 8. -/
theorem eight_pr : ∀ w ∈ (bits s).W,
    (words G le_rfl t).pr ((eight lifts).map w) = (8 * ZMod.val (n := 2) ((bits s).pr w) : ZMod (2 ^ 4)) := by
  rintro _ ⟨c, rfl⟩
  refine ((congrArg _ (G.eightfold_bit c)).trans (words_pr G le_rfl t _)).trans ?_
  rw [repr_algebraMap _ G.first, show (bits s).pr (algebraMap (ZMod 2) (GaloisField 2 d) c) = c from (bits s).pr_up c]
  change (((8 * c.val : ZMod 16).val : ℕ) : ZMod (2 ^ 4)) = 8 * c.val
  revert c
  decide

/-! ## The rows -/

/-- `Λ` is a check ring for the kind `k`: it has `r` residues and fifteen nodes, and an embedding of rings is a public map from `k` to
whole values in `Λ`. -/
def Checks (k : Kind H σ) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (r : ℕ) : Prop :=
  residues Λ = r ∧ (∃ ν : ℕ → Λ, Nodes ν) ∧
    ∃ (φ : k.P →+* Λ) (u : Spots H σ Λ) (h : k.Map (whole u)), Injective φ ∧ ∀ y, h.map y = φ y

instance fintypeGaloisField (p m : ℕ) [Fact p.Prime] : Fintype (GaloisField p m) := Fintype.ofFinite _

/-- A finite field counts as its own residue field. -/
theorem residues_galoisField (p m : ℕ) [Fact p.Prime] [NeZero m] : residues (GaloisField p m) = p ^ m :=
  (residues_of_onto (.id _) surjective_id).trans (GaloisField.card p m (NeZero.ne m))

theorem nodes_of_four {A : Type} [CommRing A] [IsLocalRing A] {l : ℕ} (h : residues A = 2 ^ l) (hl : 4 ≤ l) :
    ∃ ν : ℕ → A, Nodes ν :=
  (exists_nodes A (h ▸ le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hl))).imp fun _ => And.left

/-- Bits are checked in each larger field of 16 or more elements into which their points embed. -/
theorem checks_bits {m l : ℕ} [NeZero l] (hl : 4 ≤ l) (ι : GaloisField 2 m →+* GaloisField 2 l) (s : Spots H σ (GaloisField 2 m)) :
    Checks (bits s) (GaloisField 2 l) (2 ^ l) :=
  ⟨residues_galoisField 2 l, nodes_of_four (residues_galoisField 2 l) hl, ι, s.map ι,
    mapOfHom ι (fun _ => rfl) (fun _ => rfl) fun _ _ => trivial, ι.injective, fun _ => rfl⟩

/-- Values modulo `2ⁿ` are checked in each Galois ring of degree 4 or more into which their points embed. -/
theorem checks_words {l : ℕ} [NeZero l] (hl : 4 ≤ l) (G' : Galois l) (φ : G.R →+* G'.R) (inj : Injective φ) (hn : n ≤ 4)
    (t : Spots H σ G.R) : Checks (words G hn t) G'.R (2 ^ l) :=
  ⟨G'.residues_eq, nodes_of_four G'.residues_eq hl, φ, t.map φ,
    mapOfHom φ (fun _ => rfl) (fun _ => rfl) fun _ _ => trivial, inj, fun _ => rfl⟩

/-- **The rows of bits and of values modulo `2ⁿ`.** Let holders and slots number at most `2 ^ m`, and let `m` divide `l` and `l'`,
both at least 4. There are points in the field with `2 ^ m` elements, with lifts in a Galois ring of degree `m` and one slot at zero
in both. Bits have a check field with `2 ^ l` elements, and values modulo `2ⁿ` have a check ring with `2 ^ l'` residues. -/
theorem binary_rows [Finite H] [Finite σ] (s₀ : σ) (m l l' : ℕ) [NeZero m] [NeZero l] [NeZero l']
    (h : Nat.card H + Nat.card σ ≤ 2 ^ m) (hl : m ∣ l ∧ 4 ≤ l) (hl' : m ∣ l' ∧ 4 ≤ l') :
    ∃ (s : Spots H σ (GaloisField 2 m)) (G : Galois m) (t : Spots H σ G.R) (G' : Galois l'),
      s.x (.inr s₀) = 0 ∧ t.x (.inr s₀) = 0 ∧ (∀ u, G.red (t.x u) = s.x u) ∧ Checks (bits s) (GaloisField 2 l) (2 ^ l) ∧
      ∀ n (hn : n ≤ 4), Checks (words G hn t) G'.R (2 ^ l') := by
  obtain ⟨s, hs⟩ := exists_spots (GaloisField 2 m) (h.trans_eq (GaloisField.card 2 m (NeZero.ne m)).symm) s₀
  obtain ⟨G⟩ := exists_galois m
  obtain ⟨ι⟩ := exists_embedding 2 m l hl.1
  obtain ⟨ι'⟩ := exists_embedding 2 m l' hl'.1
  obtain ⟨G', φ, inj, -⟩ := G.exists_extension l' ι'
  exact ⟨s, G, s.lift G, G', hs, (congrArg G.lift hs).trans (sub_self _), fun _ => G.red_lift _, checks_bits hl.2 ι s,
    fun n hn => checks_words hl'.2 G' φ inj hn _⟩

instance primeModulus : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- **The row of residues.** Modulo `q = 8380417`, holder `j` stands at `j + 1` and slot `s` at `-s`. The check field has `q¹¹`
elements. -/
theorem residue_row (N κ : ℕ) (h : N + κ ≤ 8380417) :
    Checks (whole (primeSpots 8380417 N κ h)) (GaloisField 8380417 11) (8380417 ^ 11) :=
  ⟨residues_galoisField _ _, (exists_nodes _ (by rw [residues_galoisField]; norm_num)).imp fun _ => And.left,
    algebraMap (ZMod 8380417) _, (primeSpots 8380417 N κ h).map (algebraMap _ _),
    mapOfHom _ (fun _ => rfl) (fun _ => rfl) fun _ _ => trivial, (algebraMap (ZMod 8380417) _).injective, fun _ => rfl⟩

/-- Both rows exist for `N` holders, `κ` slots, points in degree `m` and checks in degree `l`. -/
def BinaryRows (N κ m l : ℕ) [NeZero m] [NeZero l] : Prop :=
  ∃ (s : Spots (Fin N) (Fin κ) (GaloisField 2 m)) (G : Galois m) (t : Spots _ _ G.R) (G' : Galois l),
    (∀ u, G.red (t.x u) = s.x u) ∧ Checks (bits s) (GaloisField 2 l) (2 ^ l) ∧ ∀ n (hn : n ≤ 4), Checks (words G hn t) G'.R (2 ^ l)

/-- **The sizes in use.** With one slot, 31 holders fit the field with 32 elements, and both checks run in degree 260. With nine
slots, 247 holders fit the field with 256 elements, and both checks run in degree 256. -/
theorem rings_table : BinaryRows 31 1 5 260 ∧ BinaryRows 247 9 8 256 :=
  let ⟨s, G, t, G', _, _, h⟩ := binary_rows (H := Fin 31) (0 : Fin 1) 5 260 260 (by simp) (by norm_num) (by norm_num)
  let ⟨s', F, t', F', _, _, h'⟩ := binary_rows (H := Fin 247) (0 : Fin 9) 8 256 256 (by simp) (by norm_num) (by norm_num)
  ⟨⟨s, G, t, G', h⟩, s', F, t', F', h'⟩

/-! ## Controls -/

/-- Elements with unit differences are distinct in the residue field. -/
theorem card_le_residues {A ι : Type} [CommRing A] [IsLocalRing A] [Finite A] (x : ι → A) (h : ∀ u v, u ≠ v → IsUnit (x u - x v)) :
    Nat.card ι ≤ residues A := by
  have := Finite.of_surjective _ (IsLocalRing.residue_surjective (R := A))
  refine Nat.card_le_card_of_injective (fun u => IsLocalRing.residue A (x u)) fun u v e => by_contra fun ne => ?_
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (h u v ne) (by rw [map_sub, sub_eq_zero]; exact e)

/-- **The count of points is sharp.** A Galois ring of degree `d` has no more than `2 ^ d` points and slots. In degree 1, two
holders leave no slot. -/
theorem spots_bound [Finite H] [Finite σ] (t : Spots H σ G.R) : Nat.card H + Nat.card σ ≤ 2 ^ d :=
  Nat.card_sum.symm.trans_le ((card_le_residues t.x t.apart).trans_eq G.residues_eq)

/-- **Nodes need degree 4.** A Galois ring of degree under 4 has no fifteen nodes. -/
theorem nodes_bound {ν : ℕ → G.R} (h : Nodes ν) : 4 ≤ d := by
  have := (card_le_residues (fun m : Fin 15 => ν m) fun m m' ne => h m m.2 m' m'.2 (Fin.val_ne_of_ne ne)).trans_eq G.residues_eq
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  by_contra lt
  exact absurd (this.trans (Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ (not_le.1 lt)))) (by norm_num)

/-- **The factor `2⁴⁻ⁿ` tests values of wires only.** From degree 2 on and for `n ≥ 1`, some point has `pr y = 0` and
`2⁴⁻ⁿ y ≠ 0`. -/
theorem words_zero_sharp (hd : 2 ≤ d) (h1 : 1 ≤ n) (hn : n ≤ 4) (t : Spots H σ G.R) :
    ∃ y, (words G hn t).pr y = 0 ∧ 2 ^ (4 - n) * y ≠ 0 := by
  refine ⟨G.basis ⟨1, hd⟩, ?_, fun e => ?_⟩
  · rw [words_pr, G.basis.repr_self, Finsupp.single_eq_of_ne (by simp [Fin.ext_iff])]
    exact Nat.cast_zero (R := ZMod (2 ^ n))
  · have e' : ((2 : ZMod 16) ^ (4 - n)) • G.basis ⟨1, hd⟩ = 0 := by rw [Algebra.smul_def, map_pow, map_ofNat]; exact e
    have := congrArg (G.basis.repr · ⟨1, hd⟩) e'
    simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero,
      Finsupp.zero_apply] at this
    revert this
    interval_cases n <;> decide

end SeedEngine.Witness
