import Refine.Frazil.Proof.Honest.Lifts
import Refine.Frazil.Proof.Honest.Mirrors
import Refine.Frazil.Proof.Keygen.Compare
import Refine.Frazil.Proof.Keygen.Values
/-! # The values of key generation in the clear, and the stored shares -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Keygen Finset
open Refine.SeedEngine hiding Fp pointP
open Common (Bytes Pair Vec size)
open Common.Negacyclic (mul conj)
open Refine.SeedEngine.Large (P Fp pointP)
open _root_.MoulinTables (gram KeyTest cross testBit)
open _root_.MoulinCores (sideSquares trit fromTrits)

namespace Clearly
theorem at_range {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h), List.getElem_map, List.getElem_range]
theorem coefficient_low (s : Pair) (i : Fin (5 * 256)) : coefficient s i.val = s.1 i := by
  rw [coefficient, getElem!_pos _ _ (by rw [List.length_append, List.length_ofFn]; omega),
    List.getElem_append_left (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
theorem coefficient_high (s : Pair) (i : Fin (6 * 256)) : coefficient s (1280 + i.val) = s.2 i := by
  rw [coefficient, getElem!_pos _ _ (by rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega),
    List.getElem_append_right (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  exact congrArg s.2 (Fin.ext (by simp only [List.length_ofFn]; omega))
theorem size_le {n : ℕ} {v : Fin n → ℤ} {b : ℕ} : size v ≤ b ↔ ∀ i, |v i| ≤ b := by
  simp only [Common.size, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun i => by rw [← Int.natCast_natAbs, Nat.cast_le]
theorem coefficient_abs {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) {i : ℕ} (hi : i < 2816) : |coefficient s i| ≤ 4 := by
  by_cases c : i < 1280
  · exact coefficient_low s ⟨i, c⟩ ▸ size_le.1 h1 _
  · rw [show i = 1280 + (⟨i - 1280, by omega⟩ : Fin (6 * 256)).val by simp only []; omega, coefficient_high]
    exact size_le.1 h2 _
/-- One polynomial of a star is a coefficient of x times the conjugate of s. -/
theorem one_star {R : Type} [CommRing R] (x s : Fin 256 → R) (i : Fin 256) :
    ∑ b : Fin 256, (if b.val + i.val < 256 then 1 else -1) * x (b + i) * s b = mul x (conj s) i := by
  rw [mul, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.neg_apply, conj, show -e + i = i - e from neg_add_eq_sub e i]
  have := e.2; have := i.2
  by_cases z : e = 0
  · subst z; simp
  · have nz : e.val ≠ 0 := fun c => z (Fin.ext c)
    have v : (-e).val = 256 - e.val := by rw [Fin.neg_def]; exact Nat.mod_eq_of_lt (by omega)
    rw [if_neg z, v]
    by_cases c : e ≤ i
    · rw [if_pos c, if_neg (by have := Fin.le_def.1 c; omega)]; ring
    · rw [if_neg c, if_pos (by have := Fin.le_def.not.1 c; omega)]; ring
/-- n polynomials from place 256 a on. -/
theorem star_part {n : ℕ} (a : ℕ) (x s : ℕ → Fp) (c : Fp) (v : Vec n ℤ) (hx : ∀ k : Fin (n * 256), x (256 * a + k.val) = c * v k ∧ s (256 * a + k.val) = v k)
    (i : Fin 256) : ∑ l ∈ range n, ∑ b ∈ range 256, (if b + i.val < 256 then 1 else -1) * x (256 * (a + l) + (b + i.val) % 256) * s (256 * (a + l) + b) =
      c * (cross v v i : ℤ) := by
  rw [cross, Finset.sum_apply, Int.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range fun l => ∑ b ∈ range 256,
    (if b + i.val < 256 then 1 else -1) * x (256 * (a + l) + (b + i.val) % 256) * s (256 * (a + l) + b)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← one_star, Int.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range fun b =>
    (if b + i.val < 256 then 1 else -1) * x (256 * (a + l.val) + (b + i.val) % 256) * s (256 * (a + l.val) + b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e1 := (hx (finProdFinEquiv (l, b + i))).1
  have e2 := (hx (finProdFinEquiv (l, b))).2
  simp only [finProdFinEquiv_apply_val, Fin.val_add] at e1 e2
  rw [show 256 * (a + l.val) + (b.val + i.val) % 256 = 256 * a + ((b.val + i.val) % 256 + 256 * l.val) by ring,
    show 256 * (a + l.val) + b.val = 256 * a + (b.val + 256 * l.val) by ring, e1, e2]
  simp only [Common.Negacyclic.elt]
  push_cast
  ring
theorem flat_length (s : Pair) : (flat s).length = 2816 := by rw [flat, List.length_map, List.length_range]
theorem flat_get (s : Pair) {i : ℕ} (h : i < 2816) : (flat s)[i]! = coefficient s i := at_range _ h
theorem weighted_at (l : List Fp) {i : ℕ} (h : i < l.length) : (weighted l)[i]! = (if i < 1280 then 1 else 12) * l[i]! := by
  rw [weighted, getElem!_pos _ i (by rwa [List.length_mapIdx]), List.getElem_mapIdx, getElem!_pos l i h, mul_comm]
theorem weighted_get (s : Pair) {i : ℕ} (h : i < 2816) : (weighted (flat s))[i]! = (if i < 1280 then 1 else 12) * coefficient s i := by
  rw [weighted_at _ ((flat_length s).symm ▸ h), flat_get s h]
theorem star_gram (s : Pair) (i : Fin 256) : star (weighted (flat s)) (flat s) i.val = gram s i := by
  rw [star, flat_length, show 2816 / 256 = 5 + 6 by norm_num, starAt, Finset.sum_range_add]
  have a := star_part 0 ((weighted (flat s))[·]!) ((flat s)[·]!) 1 s.1 (fun k => by
    have := k.2
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [weighted_get s (by omega), flat_get s (by omega), if_pos (by omega), coefficient_low]; exact ⟨rfl, rfl⟩) i
  have b := star_part 5 ((weighted (flat s))[·]!) ((flat s)[·]!) 12 s.2 (fun k => by
    have := k.2
    rw [show 256 * 5 = 1280 from rfl, weighted_get s (by omega), flat_get s (by omega), if_neg (by omega), coefficient_high]; exact ⟨rfl, rfl⟩) i
  simp only [Nat.zero_add, Nat.mul_zero] at a b ⊢
  rw [a, b, gram, Pi.add_apply, Pi.mul_apply, Int.cast_add, Int.cast_mul, one_mul]
  rfl
theorem bit_cast {Y y R Y' y' R' : Fp} : ((testBit Y y R : ℤ) : Fp) * (testBit Y' y' R' : ℤ) = 1 ↔ testBit Y y R * testBit Y' y' R' = 1 := by
  have r : ∀ Y y R : Fp, -1 ≤ testBit Y y R ∧ testBit Y y R ≤ 2 := fun Y y R => by unfold testBit; split_ifs <;> omega
  obtain ⟨a1, a2⟩ := r Y y R
  obtain ⟨b1, b2⟩ := r Y' y' R'
  generalize testBit Y y R = a at *
  generalize testBit Y' y' R' = b at *
  rw [← Int.cast_mul, ← Int.cast_one (R := Fp), ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨fun h => ?_, fun h => by rw [h]; simp⟩
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; norm_num [P, q]; constructor <;> nlinarith)
  omega
theorem tested_eq (i : ℕ) (Y R : Fp) : tested i Y R = (testBit Y (cap i) R : ℤ) := by
  have v : ((cap i : ℕ) : Fp).val = cap i := ZMod.val_cast_of_lt (by unfold cap; split <;> norm_num [P, q])
  have := Keygen.Proof.compares_holds.2.2 Y (cap i) R
  rwa [v] at this
theorem ring_read (σ : Source) {m w l a i : ℕ} (hm : σ.deg = m) (d : Degree m) (h1 : 1 ≤ w) (hz : slotG σ.keys.terms w l = inG σ.deg w a)
    {v : List U64} {e : ℕ → ℤ} (h : nats v = planes 2816 fun i => (e i : GR σ.deg w) - σ.overG w l (σ.moving i)) (hi : i < 2816) :
    laneG m w 2816 v i = e i - σ.form (pointG m w) (inG m w a) 0 fun b => σ.moving i b := by
  subst hm
  rw [lane_planes d h1 h hi, Source.overG, hz]
theorem ring_at {σ h γ k fresh sh p} (e : sh.group.profile = p) (S : IsShare σ h γ k fresh sh) (row : Listed p) (hs : Serves σ.keys.terms p)
    {l i : ℕ} (hl : l < p.slots.val) (hi : i < 2816) : laneG (deg p) (heldBits p) 2816 (sh.ring.val[l]!).val i =
      h.opened i - σ.form (pointG (deg p) (heldBits p)) (inG (deg p) (heldBits p) (slotAt p l)) 0 fun a => σ.moving i a := by
  subst e
  have a := congrArg (·[l]!) S.ring
  have hl' : l < sh.ring.val.length := by rw [S.fit.1.vectors.ring.1]; exact hl
  rw [at_range _ hl, getElem!_pos _ l (by simpa using hl'), List.getElem_map] at a
  have b := ringBits_le sh.group.profile
  have c := heldBits_le sh.group.profile
  rw [getElem!_pos _ l hl']
  refine ring_read (e := h.opened) σ hs.deg row.degree.1 (by omega) ?_ a hi
  rw [slotG, slotAt, hs.1]
  split
  · exact (by simp [inG, digits] : (0 : GR σ.deg _) = inG σ.deg _ 0)
  · rfl
end Clearly
open Clearly

theorem keyValues_holds : KeyValues := by
  refine ⟨fun a ha nz => ?_, fun s => ?_⟩
  · intro y
    have each : ∀ i, ∃ e : Fin 3, i < 5632 → (trit e : Fp) = y[i]! := fun i => by
      by_cases hi : i < 5632
      · have hi' : i < a.length := ha ▸ hi
        have e : y[i]! = tritPoint a[i] (a[i] ^ 2) (a[i] ^ 3) := by
          rw [show y = (List.range 5632).map _ by simp only [y, tritPoints, List.length_map, ha]; rfl, at_range _ hi,
            getElem!_pos a i hi', getElem!_pos _ i (by simpa using hi'), getElem!_pos _ i (by simpa using hi'), List.getElem_map, List.getElem_map]
        rcases (Keygen.Proof.digits_holds a[i] (nz _ (List.getElem_mem _))).2.2.2.2 with c | c | c
        · exact ⟨0, fun _ => by rw [e, c]; simp [trit]⟩
        · exact ⟨1, fun _ => by rw [e, c]; simp [trit]⟩
        · exact ⟨2, fun _ => by rw [e, show tritPoint _ _ _ = 1 from c]; norm_num [trit]⟩
      · exact ⟨0, fun c => absurd c hi⟩
    choose e he using each
    let place (x : (Fin (5 * 256) ⊕ Fin (6 * 256)) × Fin 2) : ℕ := 2816 * (1 - x.2.val) + x.1.elim (·.val) (1280 + ·.val)
    have small : ∀ a b : Fin 3, |3 * trit a + trit b| ≤ (4 : ℕ) := by decide
    refine ⟨fun x => e (place x), ?_, size_le.2 fun i => small _ _, size_le.2 fun i => small _ _, fun x => ⟨fun i => ?_, fun i => ?_⟩⟩
    · refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      by_cases c : i < 1280
      · rw [show coefficient _ i = _ from coefficient_low _ ⟨i, c⟩, ← he i (by omega), ← he (2816 + i) (by omega)]
        simp [fromTrits, place]
      · obtain ⟨k, rfl⟩ : ∃ k : Fin (6 * 256), i = 1280 + k.val := ⟨⟨i - 1280, by omega⟩, by simp only []; omega⟩
        rw [coefficient_high, ← he _ (by omega), ← he (2816 + _) (by omega)]
        simp [fromTrits, place]
    · have := i.2; have := x.2
      exact he _ (by simp only [place, Sum.elim_inl]; omega)
    · have : i.val < 6 * 256 := i.2
      have := x.2
      rw [Nat.add_assoc]
      exact he _ (by simp only [place, Sum.elim_inr]; omega)
  · intro Γ rest
    have hΓ : ∀ i : Fin 256, i.val < 128 → Γ[i.val]! = gram s i := fun i hi => (at_range _ hi).trans (star_gram s i)
    have len : Γ.length = 128 := by simp only [Γ, List.length_map, List.length_range]
    have hr : ∀ b : Fin 256, rest[b.val]! = if 1 ≤ b.val ∧ b.val ≤ 127 then (gram s b : Fp) else 0 := fun b => by
      have := b.2
      have lt : (0 :: Γ.tail).length = 128 := by rw [List.length_cons, List.length_tail, len]
      rw [getElem!_pos rest _ (by simp only [rest, List.length_append, lt, List.length_replicate]; omega)]
      by_cases c : b.val < 128
      · rw [List.getElem_append_left (by omega)]
        by_cases z : b.val = 0
        · simp [z]
        · rw [if_pos (by omega), ← hΓ b c, getElem!_pos Γ _ (by omega), List.getElem_cons, dif_neg z, List.getElem_tail]
          congr 1; omega
      · rw [List.getElem_append_right (by omega), List.getElem_replicate, if_neg (by omega)]
    have sq : star rest rest 0 = sideSquares (gram s) := by
      have l : rest.length = 256 := by simp only [rest, List.length_append, List.length_cons, List.length_tail, len, List.length_replicate]
      rw [star, l, starAt, show 256 / 256 = 1 from rfl, Finset.sum_range_one, sideSquares, Int.cast_sum, Finset.sum_filter,
        ← Fin.sum_univ_eq_sum_range fun b => (if b + 0 < 256 then 1 else -1) * rest[256 * (1 * 0 + 0) + (b + 0) % 256]! * rest[256 * 0 + b]!]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := b.2
      simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt this, if_pos this, hr]
      split <;> simp [sq]
    refine ⟨hΓ, sq, fun h1 h2 R₁ R₂ => ?_, fun A => ?_⟩
    · rw [tested_eq, tested_eq, bit_cast, sq, show Γ[0]! = gram s 0 from hΓ 0 (by norm_num)]
      simpa [cap] using MoulinTables.maskedTest s R₁ R₂ h1 h2
    · rw [Mirror.image_eq]
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [coefficient_low, coefficient_high]
      rfl

theorem keyHeld_holds : KeyHeld := by
  intro aes all k p rid s h γ Γ fresh sh D row fit h1 h2 hγ τ H
  have mv := fun i => moves_holds aes all k p rid i D row fit
  refine ⟨fun l hl i => ?_, fun l hl i hi => ?_, fun i hi => ?_⟩
  · have hi : i.val < 1280 := i.2
    have := ((mv i.val).2 (coefficient s i.val) (coefficient_abs h1 h2 (by omega))).1 (l + 1) hl
    refine this.congr (fun j hj => ?_) (by rw [coefficient_low])
    obtain ⟨e, S, o⟩ := H j (Mirror.lt_of hj)
    have a := congrArg (·[l]!) S.lanes
    simp only [e] at a
    have hl' : l < (sh j).lanes.val.length := by rw [S.fit.1.vectors.lane.1, e, row.stored]; exact hl
    rw [at_range _ hl, getElem!_pos _ l (by simpa using hl'), List.getElem_map] at a
    rw [lanePoints, getElem!_pos _ l hl', a, Frazil.residues, at_range _ hi, ZMod.natCast_zmod_val, o _ (by omega)]
  · intro m w
    have := ((mv i).2 (coefficient s i) (coefficient_abs h1 h2 hi)).2 l hl w
    refine this.congr (fun j hj => ?_) rfl
    have jn := Mirror.lt_of hj
    obtain ⟨e, S, o⟩ := H j jn
    obtain ⟨-, t, -⟩ := D.held j (by rw [fit.1]; exact jn)
    have hs : Serves (ofMove aes (k j) rid).keys.terms p := by show Serves (k j).terms p; rw [t]; exact fit
    have a := ring_at e S row hs hl hi
    rw [o i hi] at a
    exact a.symm
  · refine ((Mirror.atP_get hγ i).mul_right _).congr (fun j hj => ?_) rfl
    obtain ⟨e, S, -⟩ := H j (Mirror.lt_of hj)
    have a : nats (sh j).gamma.val = _ := S.gamma
    have n : (γ j).length = 128 := by
      have := congrArg List.length a
      rw [nats_length, S.fit.1.vectors.gamma.1, List.length_map, List.length_map] at this
      exact this.symm
    dsimp only
    rw [a, e, List.map_map, getElem!_pos (List.map _ _) i (by rw [List.length_map]; omega), List.getElem_map, getElem!_pos (γ j) i (by omega), Function.comp_apply,
      ZMod.natCast_zmod_val]

end Refine.Frazil.Honest
