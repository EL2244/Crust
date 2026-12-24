import Graupel.Proof.Delivery.IdealSpec
import Graupel.Proof.Delivery.RoundsBase
import Graupel.Proof.Signer.COneKey
open Common
/-! # Graupel: within their room in the clear, z and the second part meet the tests of FIPS 204 -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live

theorem keyed_range {s : Pair} (hs : s ∈ testedKey.support) : ∀ i, |s.1 i| ≤ 4 := by
  have h : s ∈ Stock.key.support := by
    simp only [testedKey, testedKey, given] at hs
    split_ifs at hs with h
    · rw [PMF.support_filter] at hs; exact hs.2
    · exact hs
  have h' : s ∈ ((boxInt 5 (-4) 8).bind fun a => (boxInt 6 (-4) 8).map (Prod.mk a)).support := h
  obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 h'
  obtain ⟨b, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  subst e
  intro i
  simp only [boxInt, PMF.monad_map_eq_map] at ha
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  have := (v i).isLt
  simp only
  rw [abs_le]; constructor <;> omega
theorem single_modq {n : ℕ} (i : Fin (n * 256)) : (Pi.single i 1 : Vec n Fq) = modq (Pi.single i 1) := by
  funext j
  simp only [modq, Pi.single_apply]
  split_ifs <;> simp
theorem rot_modq {n : ℕ} (g : ZMod 512) (v : Vec n ℤ) : rot g (modq v) = modq (rot g v) :=
  scale_modq _ v
theorem abs_rot_single {n : ℕ} (g : ZMod 512) (i : Fin (n * 256)) (j : Fin (n * 256)) :
    |rot g (Pi.single i (1 : ℤ)) j| ≤ 2 := by
  have h : ∀ m, |(Pi.single i (1 : ℤ) : Vec n ℤ) m| ≤ 1 := fun m => by
    simp only [Pi.single_apply]; split_ifs <;> simp
  have := abs_scale_le (fun k : Fin 256 => if g.val = k.val then (1 : ℤ) else if g.val = k.val + 256 then -1 else 0) _ h j
  exact this.trans (by rw [mul_one]; exact mono_sum g)
/-- The offset as the image of an integer vector. -/
def offsetInt (k : Fin 8192) : Vec 5 ℤ :=
  rot (k.val : ZMod 512) (Pi.single 0 1) + rot ((k.val / 512 : ℕ) : ZMod 512) (Pi.single 256 1)
theorem offset_eq (k : Fin 8192) : offset k = modq (offsetInt k) := by
  rw [offset, offsetInt, modq_add, ← rot_modq, ← rot_modq, ← single_modq, ← single_modq]
theorem abs_offset (k : Fin 8192) (j : Fin (5 * 256)) : |offsetInt k j| ≤ 4 := by
  simp only [offsetInt, Pi.add_apply]
  have a := abs_rot_single (n := 5) (k.val : ZMod 512) 0 j
  have b := abs_rot_single (n := 5) ((k.val / 512 : ℕ) : ZMod 512) 256 j
  exact (abs_add_le _ _).trans (by linarith)
theorem sum_modq {n : ℕ} (S : Finset Party) (f : Party → Vec n ℤ) :
    ∑ j ∈ S, modq (f j) = modq (fun i => ∑ j ∈ S, f j i) := by
  funext i; simp only [modq, Finset.sum_apply]; push_cast; rfl
/-- An integer vector whose coefficients have size at most m has size at most m. -/
theorem size_of_abs {n : ℕ} {v : Fin n → ℤ} {m : ℕ} (h : ∀ i, |v i| ≤ m) : size v ≤ m :=
  (Proof.Signer.One.size_le (m := m)).2 h

theorem rounds : Rounds := by
  intro S k d jc hS hn hs hc hz hN
  obtain ⟨⟨o, ho⟩, -⟩ := hc
  have csum : ∑ m, |jc.2 m| ≤ 49 := ho ▸ sampleInBall_sum o
  set x := nonce (plainBlock d.φ) k
  set y := sharesClear S x d.u d.u'
  have half : (#S : ℝ) / 2 ≤ 64 := by
    have : (#S : ℝ) ≤ 128 := by exact_mod_cast hn
    linarith
  have tiny (b : ℕ) : (1 : ℝ) / 2 ^ (b + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  constructor
  · -- the first part
    set Y : Vec 5 ℤ := fun i => ∑ j ∈ S, (y j).1 i
    have zY : (d.response S k jc.1 jc.2).z = modq (Y + scale jc.2 d.s.1 + offsetInt
        (rankedOffset d.A (wClear S d.A y d.P) jc.1)) := by
      show ∑ j ∈ S, modq (y j).1 + scale jc.2 (modq d.s.1) + offset _ = _
      rw [sum_modq, scale_modq, offset_eq, modq_add, modq_add]
    have bY (i : Fin (5 * 256)) : |(Y i : ℝ)| ≤ 523315 := by
      have e := sum_rounded hS Noise.wide.bits ((scaledNonce x).1 i) (fun j => Noise.wide.value (d.u j i))
      have yz : (Y i : ℝ) = ∑ j ∈ S, (roundGrid Noise.wide.bits (if IsLeast (S : Set Party) j then
          round (2 ^ Noise.wide.bits * (scaledNonce x).1 i) else 0) (Noise.wide.value (d.u j i)) : ℝ) := by
        simp only [Y]; push_cast; rfl
      have zc : |zClear S x d.u i| ≤ 523250 := hz i
      rw [← yz] at e
      have := abs_sub_abs_le_abs_sub (Y i : ℝ) (zClear S x d.u i)
      unfold zClear at zc this
      linarith [tiny Noise.wide.bits]
    have bY' (i : Fin (5 * 256)) : |Y i| ≤ 523315 := by exact_mod_cast bY i
    have bs (i : Fin (5 * 256)) : |scale jc.2 d.s.1 i| ≤ 196 :=
      (abs_scale_le _ _ (keyed_range hs) i).trans (by linarith [csum])
    have each (i : Fin (5 * 256)) : |(Y + scale jc.2 d.s.1 + offsetInt (rankedOffset d.A (wClear S d.A y d.P) jc.1)) i| ≤
        ((524054 : ℕ) : ℤ) := by
      simp only [Pi.add_apply]
      have := abs_offset (rankedOffset d.A (wClear S d.A y d.P) jc.1) i
      have := bY' i; have := bs i
      have := abs_add_le (Y i + scale jc.2 d.s.1 i) (offsetInt (rankedOffset d.A (wClear S d.A y d.P) jc.1) i)
      have := abs_add_le (Y i) (scale jc.2 d.s.1 i)
      push_cast; linarith
    have sz := size_of_abs each
    rw [zY, centred_modq _ (sz.trans (by norm_num [_root_.Common.q]))]
    exact lt_of_le_of_lt sz (by norm_num)
  · -- the second part
    set Y : Vec 6 ℤ := fun i => ∑ j ∈ S, (y j).2 i
    set B : Vec 6 Fq := scale jc.2 (modq d.s.2) - scale jc.2 (_root_.Common.image d.A d.s - fun k =>
      ((high (_root_.Common.image d.A d.s) k).val * 2 ^ 13 : Fq))
    have nY : (d.response S k jc.1 jc.2).narrow = modq (Y + centred B) := by
      show ∑ j ∈ S, modq (y j).2 + scale jc.2 (modq d.s.2) - _ = _
      rw [add_sub_assoc, sum_modq, modq_add, modq_centred]
    have each (i : Fin (6 * 256)) : |(Y + centred B) i| ≤ ((227965 : ℕ) : ℤ) := by
      have e := sum_rounded hS Noise.narrow.bits ((scaledNonce x).2 i) (fun j => Noise.narrow.value (d.u' j i))
      have yz : (Y i : ℝ) = ∑ j ∈ S, (roundGrid Noise.narrow.bits (if IsLeast (S : Set Party) j then
          round (2 ^ Noise.narrow.bits * (scaledNonce x).2 i) else 0) (Noise.narrow.value (d.u' j i)) : ℝ) := by
        simp only [Y]; push_cast; rfl
      have nc : |(scaledNonce x).2 i + ∑ j ∈ S, (Noise.narrow.value (d.u' j i) : ℝ) / 2 ^ Noise.narrow.bits +
          (centred B i : ℝ)| ≤ 227900 := hN i
      rw [← yz] at e
      have r : |((Y + centred B) i : ℝ)| ≤ 227965 := by
        simp only [Pi.add_apply, Int.cast_add]
        have := abs_sub_abs_le_abs_sub ((Y i : ℝ) + (centred B i : ℝ))
          ((scaledNonce x).2 i + ∑ j ∈ S, (Noise.narrow.value (d.u' j i) : ℝ) / 2 ^ Noise.narrow.bits + (centred B i : ℝ))
        have q : (Y i : ℝ) + (centred B i : ℝ) - ((scaledNonce x).2 i + ∑ j ∈ S, (Noise.narrow.value (d.u' j i) : ℝ) /
            2 ^ Noise.narrow.bits + (centred B i : ℝ)) = (Y i : ℝ) - ((scaledNonce x).2 i + ∑ j ∈ S,
            (Noise.narrow.value (d.u' j i) : ℝ) / 2 ^ Noise.narrow.bits) := by ring
        rw [q] at this
        linarith [tiny Noise.narrow.bits]
      push_cast; exact_mod_cast r
    have sz := size_of_abs each
    rw [nY, centred_modq _ (sz.trans (by norm_num [_root_.Common.q]))]
    exact sz.trans (by norm_num)
end Graupel.Luck.Ideal
