import Refine.MoulinHelped.Core.Proof.Field.Words
import Refine.MoulinHelped.Proof.Key.Tz
open Common Moulin
/-! # The opened image of the key, slot by slot as the code forms it -/
noncomputable section
namespace Refine.Helped
open Finset Shared.Games Moulin.Proof MoulinHelped

/-- Coefficient i of the entry (j, c) of A, centred and read mod P, and slot k of that entry. -/
def centredAt (A : Mat) (j : Fin 6) (c : Fin 5) (i : ℕ) : Fp := if h : i < 256 then ((A j c ⟨i, h⟩).valMinAbs : Fp) else 0
def slotA (A : Mat) (j : Fin 6) (c : Fin 5) (k : ℕ) : Fp := ntt (fun i : Fin 256 => centredAt A j c i) (.ofNat 256 k)
def slotN (A : Mat) (j c k : ℕ) : Fp := if h : j < 6 ∧ c < 5 then slotA A ⟨j, h.1⟩ ⟨c, h.2⟩ k else 0

def zRow (A : Mat) (g : ℕ → Fp) (x : ℕ) : Fp :=
  ∑ c ∈ range 5, slotN A (x / 256) c (x % 256) * g (256 * c + x % 256)

theorem polyOf_at (v : Fin (5 * 256) → Fp) (e : Fin 5) (i : Fin 256) :
    polyOf v e i = v ⟨256 * e.val + i.val, by omega⟩ := by
  unfold polyOf
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv]
  ring

theorem slotN_eq (A : Mat) (j : Fin 6) (e : Fin 5) (k : Fin 256) :
    slotN A j.val e.val k.val = ntt (fun i => ((A j e i).valMinAbs : Fp)) k := by
  unfold slotN slotA
  rw [dif_pos ⟨j.isLt, e.isLt⟩]
  have ek : (Fin.ofNat 256 k.val) = k := Fin.ext (by simp)
  rw [ek]
  refine congrArg (fun F => ntt F k) (funext fun i => ?_)
  simp only [centredAt, dif_pos i.isLt]

theorem slots_at (o : OutputShares) (s1v : ℕ → Fp) (h1 : ∀ k < 1280, s1v k = (o .key k).1) (e : Fin 5) (k : Fin 256) :
    Mapping.slots.apply 1280 s1v (256 * e.val + k.val) = ntt (polyOf (fun k => (o .key k).1) e) k := by
  have hg : 256 * e.val + k.val < 1280 := by omega
  have d3 : (256 * e.val + k.val) / 256 = e.val := by omega
  have d4 : (256 * e.val + k.val) % 256 = k.val := by omega
  simp only [Mapping.apply, show (1280 : ℕ) % 256 = 0 from rfl, Nat.sub_zero, if_pos hg, Mapping.whole, Mapping.size,
    slot, d3, d4]
  have ek : (Fin.ofNat 256 k.val) = k := Fin.ext (by simp)
  rw [ek]
  refine congrArg (fun F => ntt F k) (funext fun i => ?_)
  rw [polyOf_at, h1 _ (by omega)]
  simp

theorem tz_value (A : Mat) (o : OutputShares) (s1v s2v qmv : ℕ → Fp) (h1 : ∀ k < 1280, s1v k = (o .key k).1)
    (h2 : ∀ c < 1536, s2v c = (o .key (1280 + c)).1) (h3 : ∀ c < 1536, qmv c = (o .quotient c).1) (c : Fin (6 * 256)) :
    Mapping.coefficients.apply 1536 (zRow A (Mapping.slots.apply 1280 s1v)) c + s2v c + (q : Fp) * qmv c =
      (publicVectorShares A o c).1 := by
  have hc : c.val < 1536 := c.isLt
  rw [tzPoints_slotwise, h2 c hc, h3 c hc]
  refine congrArg (fun a => a + (o .key (1280 + c.val)).1 + (q : Fp) * (o .quotient c.val).1) ?_
  simp only [Mapping.apply, Mapping.size, show (1536 : ℕ) % 256 = 0 from rfl, Nat.sub_zero, if_pos hc, Mapping.whole]
  have eo : Fin.ofNat 256 (c.val % 256) = c.modNat := Fin.ext (by simp [Fin.coe_modNat])
  rw [eo]
  refine congrArg (fun F => intt F c.modNat) (funext fun k => ?_)
  have d1 : (256 * (c.val / 256) + k.val) / 256 = c.divNat.val := by simp [Fin.coe_divNat]; omega
  have d2 : (256 * (c.val / 256) + k.val) % 256 = k.val := by omega
  rw [zRow, d1, d2, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun e _ => ?_
  rw [slotN_eq A c.divNat e k, slots_at o s1v h1 e k]

end Refine.Helped
