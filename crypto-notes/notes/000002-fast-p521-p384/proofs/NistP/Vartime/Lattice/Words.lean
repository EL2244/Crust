import NistP.Vartime.Lattice.Reduce
import NistP.Protocol.SlotCheckExec
import Isa.Word
import Mathlib.Data.Nat.Log
/-! # The steps of the lattice reduction on 64-bit words -/
namespace NistP.Vartime.Lattice
open Isa

theorem ofInt_sub (a b : ℤ) : BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem ofInt_shl (a : ℤ) {n : ℕ} (h : n < 64) : BitVec.ofInt 64 a <<< n = BitVec.ofInt 64 (2 ^ n * a) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, BitVec.mul_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, show (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) by simp, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

theorem ofInt_congr {a b : ℤ} (h : a % 2 ^ 64 = b % 2 ^ 64) : BitVec.ofInt 64 a = BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  exact congrArg Int.toNat h

theorem nat_ofInt (a : ℤ) : ((BitVec.ofInt 64 a).toNat : ℤ) = a % 2 ^ 64 := by
  rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

theorem ofInt_nat (a : W) : BitVec.ofInt 64 (a.toNat : ℤ) = a := by simp

theorem turned (v : W) (b : Bool) : (v ^^^ mask b) - mask b = if b then -v else v := by
  cases b
  · simp [mask]
  · simp only [mask, ite_true, BitVec.xor_allOnes, BitVec.neg_eq_not_add]
    rw [BitVec.sub_eq_add_neg]; rfl

def lz (v : W) : W := Op.lzcnt.eval v 0 0

theorem lz_zero : lz 0 = 64 := by decide

theorem top_lz {v : W} (h : v ≠ 0) : Top v.toNat (63 - (lz v).toNat) ∧ (lz v).toNat ≤ 63 := by
  have h0 : v.toNat ≠ 0 := fun c => h (BitVec.eq_of_toNat_eq c)
  have lt : v.toNat.log2 < 64 := (Nat.log2_lt h0).2 v.isLt
  have e : (lz v).toNat = 63 - v.toNat.log2 := by
    simp only [lz, Op.eval, h, ite_false, BitVec.toNat_ofNat]; omega
  rw [e, show 63 - (63 - v.toNat.log2) = v.toNat.log2 by omega]
  refine ⟨⟨by exact_mod_cast Nat.log2_self_le h0, ?_⟩, by omega⟩
  have := Nat.lt_log2_self (n := v.toNat)
  rw [pow_succ'] at this
  exact_mod_cast this

theorem Top.unique {v : ℤ} {j k : ℕ} (a : Top v j) (b : Top v k) : j = k := le_antisymm (b.le_of a.1) (a.le_of b.1)

theorem Top.pos {v : ℤ} {k : ℕ} (h : Top v k) : 0 < v := lt_of_lt_of_le (by positivity) h.1

theorem lz_top {v : W} {k : ℕ} (h : Top v.toNat k) : (lz v).toNat + k = 63 := by
  obtain ⟨a, b⟩ := top_lz (v := v) (by rintro rfl; exact absurd h.pos (by simp))
  have := a.unique h
  omega

theorem Top.mul {v : ℤ} {k : ℕ} (h : Top v k) (j : ℕ) : Top (v * 2 ^ j) (k + j) := by
  have : (0 : ℤ) < 2 ^ j := by positivity
  rw [Top, pow_add]
  exact ⟨by gcongr; exact h.1, by rw [← mul_assoc]; gcongr; exact h.2⟩

theorem shl_nat {v : W} {V : ℤ} {n : ℕ} (e : (v.toNat : ℤ) = V) (h : V * 2 ^ n < 2 ^ 64) : ((v <<< n).toNat : ℤ) = V * 2 ^ n := by
  subst e
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by exact_mod_cast h)]; simp

theorem Top.norm {v : ℤ} {k : ℕ} (h : Top v k) (hk : k ≤ 63) : v * 2 ^ (63 - k) < 2 ^ 64 := by
  have := (h.mul (63 - k)).2
  rwa [show k + (63 - k) = 63 by omega] at this

def pack (p q : ℤ) : W := .ofInt 64 (p + 2 ^ 32 * q)

theorem pack10 : 1 = pack 1 0 := by decide
theorem pack01 : 0x100000000 = pack 0 1 := by decide

/-- The words of a state; `sum` is the sum of the two shifts. -/
structure Rep (z : St) (l g pl pg e : W) (sum : ℕ) : Prop where
  pl : pl = pack z.u1 z.u2
  pg : pg = pack z.w1 z.w2
  go : z.G ≠ 0 → (l.toNat : ℤ) = z.L * 2 ^ (63 - z.kL) ∧ (g.toNat : ℤ) = z.G * 2 ^ (63 - z.kG) ∧ e.toNat + z.kG = z.kL ∧ sum + z.kL + z.kG = 126
  stop : z.G = 0 → 62 ≤ sum + e.toNat
  small : sum ≤ 190 ∧ e.toNat ≤ 64

theorem start_words {x y : W} (h : 2 ^ 63 ≤ max (x.toNat : ℤ) y.toNat) :
    let o := (lz y).ult (lz x)
    let x' := x <<< ((lz x).toNat % 64)
    let y' := y <<< ((lz y).toNat % 64)
    ∃ z, Start x.toNat y.toNat z ∧ Rep z (if o then y' else x') (if o then x' else y') (if o then 0x100000000 else 1) (if o then 1 else 0x100000000)
      (if o then lz x - lz y else lz y - lz x) ((lz x).toNat + (lz y).toNat) := by
  intro o x' y'
  have big {v : W} (hv : 2 ^ 63 ≤ (v.toNat : ℤ)) : lz v = 0 := by
    have := lz_top (v := v) (k := 63) ⟨hv, by exact_mod_cast v.isLt⟩
    exact BitVec.eq_of_toNat_eq (by simpa using this)
  have other (v : W) : ∃ k ≤ 63, ((v.toNat : ℤ) = 0 ∨ Top v.toNat k) ∧ (lz v).toNat ≤ 64 ∧ ((v.toNat : ℤ) = 0 → (lz v).toNat = 64 ∧ k = 0) ∧
      ((v.toNat : ℤ) ≠ 0 → ((v <<< ((lz v).toNat % 64)).toNat : ℤ) = v.toNat * 2 ^ (63 - k) ∧ (lz v).toNat + k = 63) := by
    by_cases z : v = 0
    · subst z; exact ⟨0, by omega, .inl rfl, by decide, fun _ => ⟨by decide, rfl⟩, fun c => absurd rfl c⟩
    · obtain ⟨a, b⟩ := top_lz z
      refine ⟨_, by omega, .inr a, by omega, fun c => absurd c a.pos.ne', fun _ => ⟨?_, by omega⟩⟩
      have := a.norm (by omega)
      rw [show 63 - (63 - (lz v).toNat) = (lz v).toNat by omega] at this ⊢
      rw [Nat.mod_eq_of_lt (by omega)]
      exact shl_nat rfl this
  rcases le_or_gt (2 ^ 63) (x.toNat : ℤ) with hx | hx
  · obtain ⟨k, k1, k2, k3, k4, k5⟩ := other y
    have ho : o = false := by simp [o, big hx, BitVec.ult]
    simp only [ho, x', big hx, Bool.false_eq_true, ite_false, BitVec.sub_zero]
    exact ⟨_, .first k hx k1 k2, pack10, pack01, fun c => ⟨by simp, (k5 c).1, by simpa using (k5 c).2, by have := (k5 c).2; simp; omega⟩,
      fun c => by have := (k4 c).1; simp; omega, by simp; omega⟩
  · have hy : 2 ^ 63 ≤ (y.toNat : ℤ) := (le_max_iff.1 h).resolve_left (not_le.2 hx)
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := other x
    have k63 : k < 63 ∧ 0 < (lz x).toNat := by
      rcases k2 with k2 | k2
      · have := k4 k2; omega
      · have := k2.lt_of hx; have := (k5 k2.pos.ne').2; omega
    have ho : o = true := by simp [o, big hy, BitVec.ult, k63.2]
    simp only [ho, y', big hy, ite_true, BitVec.sub_zero]
    exact ⟨_, .second k hy k63.1 k2, pack01, pack10, fun c => ⟨by simp, (k5 c).1, by simpa using (k5 c).2, by have := (k5 c).2; simp; omega⟩,
      fun c => by have := (k4 c).1; simp; omega, by simp; omega⟩

theorem Rep.more {x y z l g pl pg e sum} {lim : ℕ} (r : Rep z l g pl pg e sum) (i : Inv x y z) (l1 : 1 ≤ lim) (hl : lim ≤ 31) :
    sum + e.toNat < 2 * lim ↔ 2 ^ (64 - lim) ≤ z.G := by
  rcases i.topG with c | c
  · have := r.stop c
    rw [c]
    exact iff_of_false (by omega) (not_le.2 (by positivity))
  · obtain ⟨-, -, a, b⟩ := r.go c.pos.ne'
    exact ⟨fun k => (pow_le_pow_right₀ (by norm_num) (by omega)).trans c.1, fun k => by have := c.le_of k; omega⟩

theorem step_words {x y z l g pl pg e sum} (r : Rep z l g pl pg e sum) (i : Inv x y z) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hG : 2 ^ 33 ≤ z.G) {c : W} :
    let d := if l.ult g then g - l else l - g
    let w := if l.ult g then pg <<< (e.toNat % 64) - pl else pl - pg <<< (e.toNat % 64)
    let o := e.ult c
    let d' := d <<< (c.toNat % 64)
    (d ≠ 0 → c = lz d) → (d = 0 → c = 63 ∨ c = 64) →
    ∃ z', Step z z' ∧ Rep z' (if o then g else d') (if o then d' else g) (if o then pg else w) (if o then w else pg)
      (if o then c - e else e - c) (sum + c.toNat) := by
  intro d w o d' c1 c0
  have top : Top z.G z.kG := i.topG.resolve_left (by intro k; rw [k] at hG; norm_num at hG)
  obtain ⟨el, eg, ee, es⟩ := r.go top.pos.ne'
  have kL : z.kL < 64 := i.topL.lt_of (i.maxL.trans_lt (max_lt hx hy))
  have kG : 33 ≤ z.kG := top.le_of hG
  have le := i.le
  have eE : z.E = 2 ^ e.toNat := by rw [St.E]; congr 1; omega
  have eg' : (g.toNat : ℤ) = z.E * z.G * 2 ^ (63 - z.kL) := by
    rw [eg, eE, show 63 - z.kG = e.toNat + (63 - z.kL) by omega, pow_add]; ring
  have sh : pg <<< (e.toNat % 64) = pack (z.E * z.w1) (z.E * z.w2) := by
    rw [r.pg, pack, Nat.mod_eq_of_lt (by omega), ofInt_shl _ (by omega), eE, pack]; congr 1; ring
  obtain ⟨σ, hσ, ed, ew⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (d.toNat : ℤ) = σ * (z.L - z.E * z.G) * 2 ^ (63 - z.kL) ∧
      w = pack (σ * (z.u1 - z.E * z.w1)) (σ * (z.u2 - z.E * z.w2)) := by
    have := l.isLt
    have := g.isLt
    by_cases b : l.ult g
    · refine ⟨-1, .inr rfl, ?_, ?_⟩
      · have b' : l.toNat < g.toNat := by simpa [BitVec.ult] using b
        have : (d.toNat : ℤ) = g.toNat - l.toNat := by simp only [d, b, ite_true, BitVec.toNat_sub]; omega
        rw [this, el, eg']; ring
      · simp only [w, b, ite_true, sh, r.pl, pack, ← ofInt_sub]; congr 1; ring
    · refine ⟨1, .inl rfl, ?_, ?_⟩
      · have b' : ¬ l.toNat < g.toNat := by simpa [BitVec.ult] using b
        have : (d.toNat : ℤ) = l.toNat - g.toNat := by simp only [d, b, Bool.false_eq_true, ite_false, BitVec.toNat_sub]; omega
        rw [this, el, eg']; ring
      · simp only [w, b, Bool.false_eq_true, ite_false, sh, r.pl, pack, ← ofInt_sub]; congr 1; ring
  generalize hD : σ * (z.L - z.E * z.G) = D at ed
  have p : (0 : ℤ) < 2 ^ (63 - z.kL) := by positivity
  by_cases d0 : d = 0
  · have : D = 0 := by rw [d0] at ed; exact (mul_eq_zero.1 ed.symm).resolve_right p.ne'
    have hc : c.toNat = 63 ∨ c.toNat = 64 := (c0 d0).imp (by rintro rfl; rfl) (by rintro rfl; rfl)
    have ho : o = true := by simp only [o, BitVec.ult, decide_eq_true_eq]; omega
    have : (c - e).toNat = c.toNat - e.toNat := by rw [BitVec.toNat_sub]; omega
    simp only [ho, ite_true]
    exact ⟨_, .swap σ D 0 hσ hD.symm (by rw [‹D = 0›]; positivity) (by omega) (.inl ‹_›), r.pg, ew, fun k => absurd ‹D = 0› k,
      fun _ => by omega, by omega⟩
  · obtain ⟨a, b⟩ := top_lz d0
    rw [← c1 d0, ed] at a
    rw [← c1 d0] at b
    have D0 : 0 < D := (mul_pos_iff_of_pos_right p).1 a.pos
    have DL := i.dist top hσ hD.symm
    obtain ⟨k, tk⟩ : ∃ k, Top D k := ⟨D.toNat.log2, by
      have h0 : D.toNat ≠ 0 := by omega
      have a := Nat.log2_self_le h0
      have b := Nat.lt_log2_self (n := D.toNat)
      rw [pow_succ'] at b
      zify at a b
      rw [Int.toNat_of_nonneg D0.le] at a b
      exact ⟨a, b⟩⟩
    have kk := tk.lt_of DL
    have ec := a.unique (tk.mul _)
    have ed' : (d'.toNat : ℤ) = D * 2 ^ (63 - k) := by
      have := tk.norm (by omega)
      rw [show 63 - k = 63 - z.kL + c.toNat by omega, pow_add, ← mul_assoc] at this ⊢
      rw [show d' = d <<< c.toNat by simp only [d', Nat.mod_eq_of_lt (show c.toNat < 64 by omega)]]
      exact shl_nat ed this
    by_cases ho : o
    · have lt : e.toNat < c.toNat := by simpa [o, BitVec.ult] using ho
      have : (c - e).toNat = c.toNat - e.toNat := by rw [BitVec.toNat_sub]; omega
      simp only [ho, ite_true]
      exact ⟨_, .swap σ D k hσ hD.symm (tk.2.trans_le (two_mul_pow_le (by omega))) (by omega) (.inr tk), r.pg, ew,
        fun _ => ⟨eg, ed', by simp only; omega, by simp only; omega⟩, fun k => absurd k D0.ne', by omega⟩
    · have lt : ¬ e.toNat < c.toNat := by simpa [o, BitVec.ult] using ho
      have : (e - c).toNat = e.toNat - c.toNat := by rw [BitVec.toNat_sub]; omega
      simp only [ho, Bool.false_eq_true, ite_false]
      exact ⟨_, .keep σ D k hσ hD.symm ((pow_le_pow_right₀ (by norm_num) (by omega)).trans tk.1) tk, ew, r.pg,
        fun _ => ⟨ed', eg, by simp only; omega, by simp only; omega⟩, fun k => absurd k top.pos.ne', by omega⟩

end NistP.Vartime.Lattice
