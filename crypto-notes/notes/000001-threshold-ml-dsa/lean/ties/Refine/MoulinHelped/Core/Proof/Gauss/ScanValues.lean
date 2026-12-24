import Refine.MoulinHelped.Core.Proof.Gauss.ScanSizesRows
import Refine.MoulinHelped.Core.Proof.Gauss.ScanStep
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

def carryAt (n : ℕ) (s : Bool) : ℕ → Bool
  | 0 => s
  | i + 1 => carryAt n s i && (n.testBit i ^^ s)
def signedOf (n : ℕ) (s : Bool) : ℕ := if s then 256 - n else 256 + n
theorem signed_bits : ∀ n ≤ 155, ∀ s : Bool, (∀ i < 8, ((n.testBit i ^^ s) ^^ carryAt n s i) = (signedOf n s).testBit i) ∧
    (!(s ^^ carryAt n s 8)) = (signedOf n s).testBit 8 ∧ (∀ i < 16, 8 < i → (signedOf n s).testBit i = false) ∧
    signedOf n s < 512 := by decide +kernel

theorem signed_spec (sign : U64) (s : Array (Array U64 4#usize) 8#usize) (j : Usize) (hj : j.val < 4) (n : ℕ → ℕ)
    (hn : ∀ d, n d ≤ 155) (hs : ∀ b < 8, ∀ d < 64, rowBit s b j.val d = (n d).testBit b) :
    scan.signed sign s j ⦃ r => ∀ i < 16, ∀ d < 64, bit r.val i d = (signedOf (n d) (sign.val.testBit d)).testBit i ⦄ := by
  have loop : scan.signed_loop ⟨0#usize, 8#usize⟩ sign s j (Array.repeat 16#usize 0#u64) sign ⦃ r => ∀ d < 64,
      r.2.val.testBit d = carryAt (n d) (sign.val.testBit d) 8 ∧ ∀ i < 16, bit r.1.val i d =
        if i < 8 then (signedOf (n d) (sign.val.testBit d)).testBit i else false ⦄ := by
    unfold scan.signed_loop
    refine span_loop _ (fun p (r : Array U64 16#usize × U64) => ∀ d < 64,
      r.2.val.testBit d = carryAt (n d) (sign.val.testBit d) p ∧ ∀ i < 16, bit r.1.val i d =
        if i < p then (signedOf (n d) (sign.val.testBit d)).testBit i else false) _ _ _ _ (by simp) ?_ ?_ ?_
    · intro d hd
      refine ⟨rfl, fun i hi => ?_⟩
      unfold bit
      rw [if_neg (by simp), Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]
      exact Nat.zero_testBit d
    · rintro p it it' ⟨w, c⟩ _ hp e I
      have hp : p.val < 8 := by simpa using hp
      simp only [scan.signed_loop.body, e, bind_tc_ok]
      step with at_spec as ⟨a, ea⟩
      step with at_spec as ⟨x, ex⟩
      step as ⟨f, ef⟩
      step as ⟨y, ey⟩
      step with set_spec as ⟨w', ew⟩
      step as ⟨c', ec⟩
      refine ⟨_, rfl, fun d hd => ?_⟩
      have hf : f.val.testBit d = ((n d).testBit p.val ^^ sign.val.testBit d) := by
        rw [ef, ← hs _ hp d hd, rowBit, bit, ← ea, ← ex]; simp [Nat.testBit_xor]
      obtain ⟨I1, I2⟩ := I d hd
      dsimp only at I1 I2 ⊢
      refine ⟨by rw [ec, carryAt, ← I1, ← hf]; simp [Nat.testBit_and], fun i hi => ?_⟩
      unfold bit
      rw [ew]
      split
      · subst i
        rw [if_pos (by omega), ← (signed_bits _ (hn d) _).1 _ hp, ← I1, ← hf, ey]; simp [Nat.testBit_xor]
      · exact (I2 i hi).trans (if_congr (by omega) rfl rfl)
    · rintro it it' ⟨w, c⟩ e I
      simp only [scan.signed_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  unfold scan.signed
  step with loop as ⟨w, c, h⟩
  step as ⟨y, ey⟩
  step as ⟨z, ez⟩
  refine spec_mono (set_spec _ _ _ (by simp)) fun r er i hi d hd => ?_
  obtain ⟨-, b8, b9, -⟩ := signed_bits _ (hn d) (sign.val.testBit d)
  unfold bit
  rw [er]
  split
  · subst i
    refine Eq.trans ?_ b8
    rw [← (h d hd).1, ← Nat.testBit_xor, ← UScalar.val_xor, ← ey, ez, tb, tb]
    simp [hd]
  · have := (h d hd).2 i hi
    unfold bit at this
    rw [this]
    split
    · rfl
    · exact (b9 i hi (by scalar_tac)).symm

def fromOf (G : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + G * (p.2 / G % 2) - G * (p.1 / G % 2), p.2 + G * (p.1 / G % 2) - G * (p.2 / G % 2))
theorem from_lt : ∀ G ∈ [1, 2, 4], ∀ i < 16, ∀ k < 64, (fromOf G (i, k)).1 < 16 ∧ (fromOf G (i, k)).2 < 64 := by decide +kernel
theorem from_all : ∀ i < 16, ∀ k < 64, fromOf 8 (fromOf 4 (fromOf 2 (fromOf 1 (i, k)))) = (k % 16, 16 * (k / 16) + i) := by
  decide +kernel
theorem turned {w0 w1 w2 w3 w4 : List U64}
    (h1 : ∀ i < 16, ∀ k < 64, bit w1 i k = bit w0 (fromOf 8 (i, k)).1 (fromOf 8 (i, k)).2)
    (h2 : ∀ i < 16, ∀ k < 64, bit w2 i k = bit w1 (fromOf 4 (i, k)).1 (fromOf 4 (i, k)).2)
    (h3 : ∀ i < 16, ∀ k < 64, bit w3 i k = bit w2 (fromOf 2 (i, k)).1 (fromOf 2 (i, k)).2)
    (h4 : ∀ i < 16, ∀ k < 64, bit w4 i k = bit w3 (fromOf 1 (i, k)).1 (fromOf 1 (i, k)).2) :
    ∀ i < 16, ∀ k < 64, bit w4 i k = bit w0 (k % 16) (16 * (k / 16) + i) := by
  intro i hi k hk
  have a := from_lt 1 (by simp) i hi k hk
  have b := from_lt 2 (by simp) _ a.1 _ a.2
  have c := from_lt 4 (by simp) _ b.1 _ b.2
  rw [h4 i hi k hk, h3 _ a.1 _ a.2, h2 _ b.1 _ b.2, h1 _ c.1 _ c.2]
  simp only [Prod.mk.eta]
  rw [from_all i hi k hk]
theorem field_eq {w v f : ℕ} (hv : v < 512) (h : ∀ t < 16, w.testBit (f * 16 + t) = v.testBit t) : w / 2 ^ (f * 16) % 512 = v := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [show 512 = 2 ^ 9 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : t < 9
  · rw [Nat.add_comm, h t (by omega)]; simp [c]
  · rw [Nat.testBit_lt_two_pow (x := v) (hv.trans_le (Nat.pow_le_pow_right (n := 2) (i := 9) (by decide) (by omega)))]; simp [c]
theorem biased_eq (tab : ℕ → ℕ) (x : ℕ) : biasedOn tab x = signedOf (sizeOn tab x) (x.testBit 0) := by
  unfold biasedOn signedOf; simp [Nat.testBit_zero]

theorem values_on (tab : ℕ → ℕ) {bits : Array U64 512#usize} {s : Array (Array U64 4#usize) 8#usize} {x : ℕ → ℕ → ℕ}
    (hs : ∀ b < 8, ∀ j < 4, ∀ d < 64, rowBit s b j d = (sizeOn tab (x j d)).testBit b)
    (hb : ∀ j < 4, ∀ d < 64, bit bits.val j d = (x j d).testBit 0) :
    scan.values bits s ⦃ r => ∀ j < 4, ∀ d < 64, (r.val[4 * (d % 16) + j]!).val / 2 ^ (d / 16 * 16) % 512 = biasedOn tab (x j d) ⦄ := by
  unfold scan.values scan.values_loop
  refine span_loop _ (fun p (r : Array U64 512#usize) =>
    (∀ j < p, ∀ d < 64, (r.val[4 * (d % 16) + j]!).val / 2 ^ (d / 16 * 16) % 512 = biasedOn tab (x j d)) ∧
      ∀ j < 4, p ≤ j → r.val[j]! = bits.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' r _ hp e I
    have hp : p.val < 4 := by simpa using hp
    simp only [scan.values_loop.body, e, bind_tc_ok]
    step with at_spec as ⟨g, eg⟩
    have sg (d) (hd : d < 64) : g.val.testBit d = (x p.val d).testBit 0 := by
      rw [eg, I.2 _ hp le_rfl]; exact hb _ hp d hd
    step with signed_spec g s p hp (fun d => sizeOn tab (x p.val d)) (fun d => sizeOn_le _ _) (fun b hb d hd => hs b hb _ hp d hd) as ⟨w0, h0⟩
    step with step_spec 8#usize 8#u32 w0 (by simp) as ⟨w1, h1⟩
    step with step_spec 4#usize 4#u32 w1 (by simp) as ⟨w2, h2⟩
    step with step_spec 2#usize 2#u32 w2 (by simp) as ⟨w3, h3⟩
    step with step_spec 1#usize 1#u32 w3 (by simp) as ⟨w4, h4⟩
    have t := turned (w0 := w0.val) (w1 := w1.val) (w2 := w2.val) (w3 := w3.val) (w4 := w4.val) h1 h2 h3 h4
    step with put_spec 4#usize r p w4 (by simp) (by simp; omega) as ⟨r', p1, p2⟩
    refine ⟨_, rfl, fun j hj d hd => ?_, fun j hj h => ?_⟩
    · by_cases c : j = p.val
      · subst c
        have := p1 (d % 16) (Nat.mod_lt _ (by decide))
        rw [show 4 * (d % 16) + p.val = p.val + 4 * (d % 16) by omega, show r'.val[p.val + 4 * (d % 16)]! = _ from this,
          biased_eq, ← sg d hd]
        refine field_eq (signed_bits _ (sizeOn_le _ _) _).2.2.2 fun u hu => ?_
        have := t (d % 16) (by omega) (d / 16 * 16 + u) (by omega)
        rw [show (d / 16 * 16 + u) % 16 = u by omega, show 16 * ((d / 16 * 16 + u) / 16) + d % 16 = d by omega, h0 u hu d hd] at this
        exact this
      · rw [p2 _ fun i _ => by simp; omega]
        exact I.1 j (by omega) d hd
    · rw [p2 _ fun i _ => by simp; omega]
      exact I.2 j hj (by omega)
  · intro it it' r e I
    simp only [scan.values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.1⟩
theorem values_spec {bits : Array U64 512#usize} {s : Array (Array U64 4#usize) 8#usize} {x : ℕ → ℕ → ℕ}
    (hs : ∀ b < 8, ∀ j < 4, ∀ d < 64, rowBit s b j d = (size (x j d)).testBit b)
    (hb : ∀ j < 4, ∀ d < 64, bit bits.val j d = (x j d).testBit 0) :
    scan.values bits s ⦃ r => ∀ j < 4, ∀ d < 64, (r.val[4 * (d % 16) + j]!).val / 2 ^ (d / 16 * 16) % 512 = biased (x j d) ⦄ :=
  values_on MoulinHelped.Run.gaTab hs hb
end Refine.Helped.Scan
