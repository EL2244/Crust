import Refine.OutsideTables.Proof.Fitting.Rows
import Refine.OutsideTables.Proof.Fitting.Forms
import Refine.OutsideTables.Proof.Values.Field
import Refine.OutsideTables.Statement.Model
import Refine.Frazil.Proof.Commit.Chains
import OutsideTables.Witness.Rings
/-! # Each row is a profile of the model -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Finset Model Polynomial
open Refine.Frazil (squares spreadOf ceilDiv rowOf scaleOf ringBits)
open Refine.Frazil.Proof (picked spread_bounds place_of ceilDiv_le chainTo_eq)
open _root_.OutsideTables.Wire (Rings Kind)
open _root_.OutsideTables.Wire.Witness (grid grid_apart)
open _root_.MoulinTables (ChainsFit)
open _root_.MoulinCores (Picked)
open _root_.SeedEngine.Witness (primeSpots exists_spots)

theorem chains_fit {p : Profile} (h : Row p) : let r := MoulinTables.Row.three
    ChainsFit ⟨chainOf p 0, chainOf p 1⟩ ∧ MoulinCores.Picked (2 ^ r.n * √((r.smooth₁ + 32 * 1183 ^ 2) / (makers p 0 - p.h.val : ℕ))) (chainOf p 0) ∧
    MoulinCores.Picked (2 ^ (r.n - 1) * √((r.smooth₂ + 1200 ^ 2) / (makers p 1 - p.h.val : ℕ))) (chainOf p 1) := by
  intro r
  have z := sizes h
  obtain ⟨b1, b2, b3, b4⟩ := spread_bounds p.inner
  have row : p.inner.row = .Three := by have := h.base.1.kind; rw [if_pos h.base.2.1] at this; exact congrArg Prod.fst this
  rw [if_neg (by rw [row]; nofun), mul_one] at b2
  rw [mul_one] at b4
  have hf := h.base.1.bare.half
  have go (x k m : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 25) (lo : 17424 * 25 < x) (hi : x ≤ 17424 * squares (m + 1)) :
      ∃ i, 1 ≤ i ∧ i ≤ m ∧ squares i < ceilDiv x (17424 * k) ∧ ceilDiv x (17424 * k) ≤ squares (i + 1) :=
    place_of (not_le.1 fun c => by rw [ceilDiv_le (by omega)] at c; omega)
      ((ceilDiv_le (by omega)).2 (hi.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1))))
  obtain ⟨i, i1, i2, i3, i4⟩ := go _ (makers p 0 - p.h.val) 11 (by omega) (by omega) b1 b2
  obtain ⟨j, j1, j2, j3, j4⟩ := go _ (makers p 1 - p.h.val) 10 (by omega) (by omega) b3 b4
  have root (n : ℕ) (V : ℝ) : 2 ^ n * √V = √((2 ^ n) ^ 2 * V) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have p0 : MoulinCores.Picked (2 ^ r.n * √((r.smooth₁ + 32 * 1183 ^ 2) / (makers p 0 - p.h.val : ℕ))) (chainOf p 0) := by
    refine picked (by omega) (root _ _) ?_ (by omega) i3 i4
    have : ((makers p 0 - p.h.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    simp [r, spreadOf, scaleOf, ringBits, rowOf, row, hf, MoulinTables.Row.k₁, MoulinTables.Row.k₂, MoulinTables.Row.n,
      MoulinTables.Row.smooth₁, MoulinTables.Row.step₁, q]
    norm_num
  have p1 : MoulinCores.Picked (2 ^ (r.n - 1) * √((r.smooth₂ + 1200 ^ 2) / (makers p 1 - p.h.val : ℕ))) (chainOf p 1) := by
    refine picked (by omega) (root _ _) ?_ (by omega) j3 j4
    have : ((makers p 1 - p.h.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    simp [r, spreadOf, scaleOf, ringBits, rowOf, row, hf, MoulinTables.Row.k₂, MoulinTables.Row.n,
      MoulinTables.Row.smooth₂, MoulinTables.Row.step₂, q]
    norm_num
  have e0 : (chainOf p 0).1 = i := by rw [chainOf, chainTo_eq (by omega) i3 i4]
  have e1 : (chainOf p 1).1 = j := by rw [chainOf, chainTo_eq (by omega) j3 j4]
  exact ⟨⟨⟨e0 ▸ i1, e0 ▸ i2, (MoulinCores.ChainRows.Picked.le p0).1⟩, e1 ▸ j1, e1 ▸ j2, (MoulinCores.ChainRows.Picked.le p1).1⟩, p0, p1⟩

/-- The members of an arc. -/
def onArc (p : Profile) (x c : ℕ) : Finset (Fin p.m.val) := univ.filter (·.val ∈ arc p x c)
theorem mem_onArc {p : Profile} {x c : ℕ} {j : Fin p.m.val} : j ∈ onArc p x c ↔ j.val ∈ arc p x c := by simp [onArc]
theorem card_onArc {p : Profile} (hm : 0 < p.m.val) (x : ℕ) {c : ℕ} (hc : c ≤ p.m.val) : #(onArc p x c) = c := by
  refine (card_map Fin.valEmbedding).symm.trans (Eq.trans (congrArg _ ?_) ((List.toFinset_card_of_nodup (Rows.arc_nodup x c hc)).trans (arc_length ..)))
  ext a
  simp only [onArc, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, List.mem_toFinset]
  exact ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun ha => ⟨⟨a, arc_lt hm ha⟩, ha, rfl⟩⟩
/-- The profile of a row. -/
def profileOf (p : Profile) (hm : 0 < p.m.val) (start : ℕ → ℕ) : OutsideTables.Profile where
  M := p.m.val
  h := p.h.val
  N := p.n.val
  T := p.t.val
  T₁ := makers p 0
  T₂ := makers p 1
  seeds := p.m.val.choose p.h.val - 1
  most := 512
  wide a := onArc p (start a) (makers p 0)
  narrow a := onArc p (start a) (makers p 1)
  keeper y t := ⟨(start (OutsideTables.named y) + t) % p.m.val, Nat.mod_lt _ hm⟩
  dev := MoulinTables.devs 17 ⟨chainOf p 0, chainOf p 1⟩
  rank := Moulin.ranked
theorem wide_enough {x : ℝ} {d : ℕ × ℕ} {n k : ℕ} (hx : 0 ≤ x) (hk : 0 < k) (h : MoulinCores.Picked (2 ^ n * √(x / k)) d) :
    0 ≤ MoulinCores.width d / 2 ^ n ∧ x ≤ k * (MoulinCores.width d / 2 ^ n) ^ 2 := by
  have a : √(x / k) ≤ MoulinCores.width d / 2 ^ n := by rw [le_div_iff₀ (by positivity), mul_comm]; exact h.2.2.1
  refine ⟨(Real.sqrt_nonneg _).trans a, ?_⟩
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
  rwa [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity), mul_comm] at this
theorem profile_ok {p : Profile} (h : Row p) (hm start) : (profileOf p hm start).Ok := by
  have z := sizes h
  obtain ⟨-, c0, c1⟩ := chains_fit h
  have s1 : 0 ≤ MoulinTables.Row.three.smooth₁ := by unfold MoulinTables.Row.smooth₁; positivity
  have s2 : 0 ≤ MoulinTables.Row.three.smooth₂ := by unfold MoulinTables.Row.smooth₂; positivity
  have w0 := wide_enough (by positivity) (by omega) c0
  have w1 := wide_enough (by positivity) (by omega) c1
  have c := OutsideTables.Witness.choose_le p.m.val (by omega) p.h.val (by omega)
  have c' := Nat.choose_pos (show p.h.val ≤ p.m.val by omega)
  refine ⟨⟨show #(univ : Finset (Fin p.m.val)) + p.h.val < 2 * p.m.val by rw [card_univ, Fintype.card_fin]; omega,
    ⟨by simp only [profileOf]; omega, by simp only [profileOf]; omega, by simp only [profileOf]; omega, by simp only [profileOf]; omega⟩,
    fun _ => ⟨fun _ => card_onArc hm _ (by omega), fun _ => card_onArc hm _ (by omega)⟩, ⟨w0.1, w1.1, w0.2, w1.2⟩,
    MoulinTables.Honest.ranked_injective⟩, fun a j hj => ?_, fun y t t' e => ?_, fun a t => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 (mem_onArc.1 hj)
    exact mem_onArc.2 (List.mem_map.2 ⟨i, List.mem_range.2 (by have := List.mem_range.1 hi; omega), e⟩)
  · have a := t.isLt; have b := t'.isLt
    simp only [profileOf] at a b
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ (congrArg Fin.val e)).eq_of_lt_of_lt (by omega) (by omega))
  · have := t.isLt
    simp only [profileOf] at this
    exact mem_filter.2 ⟨mem_univ _, List.mem_map.2 ⟨t.val, List.mem_range.2 (by omega), rfl⟩⟩

/-! ## The rings -/
instance : Fact (Irreducible (X ^ 4 - C 31 : Fp[X])) := ⟨irreducible_four⟩
theorem card_four : Nat.card Four = P ^ 4 := field4_all.2.1
theorem coords_mul (a b : Four) : ∀ i < 4, coords4 (a * b) i = times4 (coords4 a) (coords4 b) i :=
  inFour_inj (by rw [inFour_times, inFour_coords, inFour_coords, inFour_coords])
/-- The first six of the eight coordinates. -/
def six : Four × Four →ₗ[Fp] Fin 6 → Fp := LinearMap.pi fun c =>
  if c.val < 4 then LinearMap.proj c.val ∘ₗ coords4 ∘ₗ LinearMap.fst .. else LinearMap.proj (c.val - 4) ∘ₗ coords4 ∘ₗ LinearMap.snd ..
theorem six_apply (x : Four × Four) (c : Fin 6) : six x c = if c.val < 4 then coords4 x.1 c else coords4 x.2 (c - 4) := by
  simp only [six, LinearMap.pi_apply]; split <;> rfl
def circle : Four × Four →ₗ[Fp] Four →ₗ[Fp] Fin 6 → Fp := LinearMap.mk₂ Fp (fun f y => six (f.1 * y, f.2 * y))
  (fun f g y => by rw [← map_add]; simp [add_mul]) (fun c f y => by rw [← map_smul]; simp) (fun f x y => by rw [← map_add]; simp [mul_add])
  fun c f y => by rw [← map_smul]; simp
/-- Six values, and zeros after them. -/
def widen : (Fin 6 → Fp) →ₗ[Fp] ℕ → Fp := LinearMap.pi fun c => if h : c < 6 then LinearMap.proj ⟨c, h⟩ else 0
theorem widen_apply (x : Fin 6 → Fp) {c : ℕ} (h : c < 6) : widen x c = x ⟨c, h⟩ := by simp [widen, h]
theorem circle_onto (y : Four) (hy : y ≠ 0) : Function.Surjective (circle · y) := fun t => by
  refine ⟨(inFour (widen t) * y⁻¹, inFour (fun i => widen t (4 + i)) * y⁻¹), funext fun c => ?_⟩
  have back (a : ℕ → Fp) : ∀ i < 4, coords4 (inFour a) i = a i := inFour_inj (inFour_coords _)
  simp only [circle, LinearMap.mk₂_apply, mul_assoc, inv_mul_cancel₀ hy, mul_one, six_apply]
  have := c.isLt
  split
  · rw [back _ _ ‹_›, widen_apply _ this]
  · rw [back _ _ (by omega), show 4 + (c.val - 4) = c.val by omega, widen_apply _ this]
theorem rowed_all : Rowed := by
  intro p h r
  have z := sizes h
  have hm : 0 < p.m.val := by omega
  refine ⟨chains_fit h, fun start => ⟨profileOf p hm start, profile_ok h hm start, rfl, rfl, rfl, fun a j => ?_, fun y t => ?_, fun first => ?_⟩⟩
  · exact ⟨mem_onArc, mem_onArc⟩
  · have : t.val < keepers p := t.isLt
    simp [profileOf, arc, this]
  have sl : slots p = p.m.val - 2 * p.h.val := rfl
  have : NeZero (slots p) := ⟨by omega⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [Rings.card_K]; positivity)
  have : Finite Four := Nat.finite_of_card_ne_zero (by rw [card_four]; have := P_pos; positivity)
  have c8 : Nat.card (GaloisField 2 8) = 2 ^ 8 := GaloisField.card 2 8 (by norm_num)
  obtain ⟨s, -⟩ := exists_spots (H := Fin p.m.val) (σ := Fin (slots p)) (GaloisField 2 8) (by rw [c8]; simp; omega) 0
  obtain ⟨G₁, -⟩ := (MoulinCores.Run.Witness.Cover.base 16).exists_over (GaloisField 2 8) (ZMod.castHom (dvd_refl 2) _)
  obtain ⟨G₂, -⟩ := (MoulinCores.Run.Witness.Cover.base 15).exists_over (GaloisField 2 8) (ZMod.castHom (dvd_refl 2) _)
  have unit {a b : ℕ} (ha : a < 64) (hb : b < 64) (ne : a ≠ b) : IsUnit ((a : Fq) - b) := (sub_ne_zero.2 fun e => ne (by
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ha.trans (by decide)), Nat.mod_eq_of_lt (hb.trans (by decide))] at e)).isUnit
  have hP : p.m.val + slots p ≤ MoulinTables.prime := by rw [show MoulinTables.prime = 506115506930881 by norm_num]; omega
  let R : Rings (profileOf p hm start) :=
    { K := K, L := Four, Tok := Fin 6 → Fp, fieldK := isField_K.toField, finK := .ofFinite _, two := (inferInstance : CharP K 2), finL := .ofFinite _
      G₁ := G₁.R, G₂ := G₂.R, κ := slots p
      gridQ := ⟨⟨fun a => pointQ a, fun (a b : Fin p.m.val) ne => unit (a := a + 1) (b := b + 1) (by omega) (by omega) fun e => ne (Fin.ext (by omega))⟩,
        ⟨fun s => -pointQ s, fun a b ne => by
          simpa only [pointQ, sub_neg_eq_add, neg_add_eq_sub] using unit (a := b + 1) (b := a + 1) (by omega) (by omega) fun e => ne (Fin.ext (by omega))⟩⟩
      gridP := grid (primeSpots _ p.m.val (slots p) hP)
      gridK := ⟨⟨fun a => pointE (deg p.inner) a, fun a b ne => (points_apart h a.isLt b.isLt fun e => ne (Fin.ext e)).2⟩,
        ⟨fun s => slotK p.inner s, fun a b ne => (slots_apart h a.isLt b.isLt fun e => ne (Fin.ext e)).2⟩⟩
      grid₁ := grid (G₁.spots s), grid₂ := grid (G₂.spots s)
      pr₁ := (G₁.basis.coord G₁.first).toAddMonoidHom, pr₂ := (G₂.basis.coord G₂.first).toAddMonoidHom, circ := circle
      senders z k := onArc p (first z k) (sendersFor p k) }
  have cK : @Fintype.card R.K R.finK = 2 ^ 256 := (@Nat.card_eq_fintype_card _ R.finK).symm.trans Rings.card_K
  have cL : @Fintype.card R.L R.finL = P ^ 4 := (@Nat.card_eq_fintype_card _ R.finL).symm.trans card_four
  have cT : Fintype.card R.Tok = P ^ 6 := Nat.card_eq_fintype_card.symm.trans (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin])
  refine ⟨R, ⟨.id _, coords4, widen⟩, ⟨⟨rfl, rfl, rfl, rfl, Nat.sub_add_cancel (Nat.choose_pos (show p.h.val ≤ p.m.val by omega)), rfl⟩,
    fun a => ⟨(Nat.cast_succ _).symm, rfl⟩, fun s => ⟨rfl, rfl⟩, fun f y c hc => ?_⟩,
    ⟨fun z k => ?_, ⟨fun s a => ?_, grid_apart _, fun s a => ?_, grid_apart _, grid_apart _⟩,
      ⟨MoulinTables.Wire.Witness.coord_one G₁, MoulinTables.Wire.Witness.coord_one G₂⟩, (algebraMap Fp Four).injective, circle_onto,
      by rw [cK, Nat.cast_pow, Nat.cast_ofNat], ?_, le_rfl, by rw [cL]; simp⟩, fun z k j => mem_onArc, ⟨fun a => rfl, congrArg Neg.neg Nat.cast_one⟩,
    Function.bijective_id, fun a e => (inFour_coords a).symm.trans e, fun a b => (inFour_coords _).trans (congrArg₂ _ (inFour_coords a) (inFour_coords b)).symm, fun x e => funext fun c => ?_⟩
  · refine (widen_apply _ hc).trans ((six_apply ..).trans ?_)
    unfold circ
    dsimp only
    split
    · exact (coords_mul _ _ _ ‹_›).trans (times4_congr (fun i hi => (if_pos hi).symm) (fun _ _ => rfl) _)
    · refine (coords_mul _ _ _ (by omega)).trans (times4_congr (fun i hi => ?_) (fun _ _ => rfl) _)
      rw [Reading.pair, if_neg (by omega), Nat.add_sub_cancel_left]
  · have le : sendersFor p k ≤ p.m.val := by cases k <;> simp [sendersFor, Kind.degree, Kind.group] <;> omega
    refine le_of_eq ((congrArg _ ?_).trans (card_onArc hm _ le).symm)
    unfold Kind.slots
    split
    · exact card_singleton _
    · exact (card_univ.trans (Fintype.card_fin _))
  · have la : a.val < p.m.val := a.isLt
    have ls : s.val < slots p := s.isLt
    have := (unit (a := a + 1 + (s + 1)) (b := 0) (by omega) (by omega) (by omega)).neg
    rw [Nat.cast_add, Nat.cast_zero, sub_zero, neg_add_rev, ← sub_eq_add_neg] at this
    exact this
  · have := a.isLt; have := s.isLt
    refine unit_E h ?_ (show a.val + 1 < _ by simp only [profileOf] at *; omega) ?_ <;>
      simp only [Frazil.slotAt, (inner_n h).1, R, profileOf] at * <;> split_ifs <;> omega
  · rw [cT]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by decide : 2 ^ 256 ≤ P ^ 6))
  · exact (widen_apply x c.isLt).symm.trans (e c c.isLt)

end Refine.OutsideTables.Proof
