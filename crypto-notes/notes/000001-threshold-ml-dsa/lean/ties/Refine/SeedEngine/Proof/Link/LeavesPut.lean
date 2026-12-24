import Refine.SeedEngine.Proof.Link.Base
/-! # One word of leaves, and the words that a sink has taken -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Rust.Scalar (Mask)

theorem word_ext {a b : U64} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h
/-- One leaf from the masked words of its factor. -/
theorem leaf_words (w : k.K) (m a b c d e : U64) (t : Bool) (hm : Mask m (t = true)) (ha : a.val = (w.val[0]! &&& m).val)
    (he : e.val = (a ^^^ 1#u64).val) (hb : b.val = (w.val[1]! &&& m).val) (hc : c.val = (w.val[2]! &&& m).val)
    (hd : d.val = (w.val[3]! &&& m).val) (v : k.K) (hv : v.val = [e, b, c, d]) : elK v = 1 + bitK t * elK w := by
  rw [hm.and_right] at ha hb hc hd
  obtain ⟨x, y, z, u, hw⟩ := four w
  cases t with
  | false =>
    simp only [Bool.false_eq_true, if_false] at ha hb hc hd
    have : wide v.val = 1 := by simp [hv, wide_cons, he, UScalar.val_xor, ha, hb, hc, hd]
    simp [elK, this]
  | true =>
    simp only [if_true, hw] at ha hb hc hd
    rw [Groups.elK_flip w v e (by rw [he, UScalar.val_xor, ha, hw]; rfl)
      (by rw [hv, hw, word_ext hb, word_ext hc, word_ext hd]; rfl), bitK_true, one_mul, add_comm]

theorem put_leaves_spec (W : Words64) (out factors : Array k.K 64#usize) (bits : U64) :
    link.put_leaves out factors bits ⦃ r => ∀ a < 64, elK r.val[a]! = 1 + bitK (bits.val.testBit a) * elK factors.val[a]! ⦄ := by
  unfold link.put_leaves
  step with masks_spec W as ⟨mask, hm⟩
  unfold link.put_leaves_loop
  have la := lanes_val
  refine spec_mono (fill_loop _ (fun a v => elK v = 1 + bitK (bits.val.testBit a) * elK factors.val[a]!) _ _ _ (by simp) (by simp [la])
    ?_ ?_) fun r h a ha => h.1 a (by simp) (by omega)
  · intro i it it' x _ hi e _ _
    rw [la] at hi
    simp only [link.put_leaves_loop.body, e, bind_tc_ok]
    step with Residue.at_spec factors i (by simpa using hi) as ⟨w, hw⟩
    step with Residue.at_spec mask i (by simpa using hi) as ⟨m, hm'⟩
    step with Residue.at_spec w 0#usize (by simp) as ⟨w0, h0⟩
    step as ⟨a, ha⟩
    step as ⟨e, he⟩
    step with Residue.at_spec w 1#usize (by simp) as ⟨w1, h1⟩
    step as ⟨b, hb⟩
    step with Residue.at_spec w 2#usize (by simp) as ⟨w2, h2⟩
    step as ⟨c, hc⟩
    step with Residue.at_spec w 3#usize (by simp) as ⟨w3, h3⟩
    step as ⟨d, hd⟩
    step as ⟨y, hy⟩
    subst h0 h1 h2 h3
    refine ⟨_, ?_, by rw [hy]⟩
    rw [← hw]
    exact leaf_words w m a b c d e _ (hm' ▸ hm i.val hi) ha he hb hc hd _ rfl
  · intro it it' x e
    simp only [link.put_leaves_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

section Sink
variable {S : Type}
/-- The sink has taken the words that meet p. -/
def Got (I : Finset ℕ → S → Prop) (p : ℕ → Prop) (s : S) : Prop := ∃ D, I D s ∧ ∀ w, w ∈ D ↔ p w
/-- A new word with the leaves T keeps I. -/
def Eats (sink : link.tree.Sink S) (I : Finset ℕ → S → Prop) (n : ℕ) (T : ℕ → K) : Prop :=
  ∀ done s (w : Usize) (row : Array k.K 64#usize), w.val < n → w.val ∉ done → (∀ j < 64, elK row.val[j]! = T (64 * w.val + j)) →
    I done s → sink.word s w row ⦃ I (insert w.val done) ⦄
variable {I : Finset ℕ → S → Prop} {p p' : ℕ → Prop} {s : S}
theorem Got.congr (h : Got I p s) (e : ∀ w, p' w ↔ p w) : Got I p' s := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D, h1, fun w => (h2 w).trans (e w).symm⟩
theorem Got.word {sink : link.tree.Sink S} {n T} (hs : Eats sink I n T) (h : Got I p s) (w : Usize) (row : Array k.K 64#usize)
    (hw : w.val < n) (hn : ¬ p w.val) (hr : ∀ j < 64, elK row.val[j]! = T (64 * w.val + j)) (e : ∀ v, p' v ↔ v = w.val ∨ p v) :
    sink.word s w row ⦃ Got I p' ⦄ := by
  obtain ⟨D, h1, h2⟩ := h
  exact spec_mono (hs D s w row hw (fun c => hn ((h2 _).1 c)) hr h1) fun r hr => ⟨_, hr, fun v => by rw [mem_insert, h2, e]⟩
theorem Got.all {n : ℕ} (h : Got I (· < n) s) : I (range n) s := by
  obtain ⟨D, h1, h2⟩ := h
  rwa [show range n = D from Finset.ext fun w => by rw [mem_range, h2]]
end Sink

/-- The words before s, and among the b runs of n words from s on those with a place before w, or at w in a run before i. -/
def Seen (s b n w i v : ℕ) : Prop := v < s ∨ ∃ i' < b, ∃ w' < n, v = s + i' * n + w' ∧ (w' < w ∨ w' = w ∧ i' < i)
theorem seen_zero (s b n v : ℕ) : Seen s b n 0 0 v ↔ v < s := by simp [Seen]
theorem seen_next (s b n w v : ℕ) : Seen s b n (w + 1) 0 v ↔ Seen s b n w b v := by
  refine or_congr_right (exists_congr fun i => and_congr_right fun hi => exists_congr fun w' => ?_)
  omega
theorem seen_end (s b n v : ℕ) : v < s + n * b ↔ Seen s b n n 0 v := by
  constructor
  · intro h
    by_cases c : v < s
    · exact .inl c
    have hn : 0 < n := by rcases n with _ | n <;> omega
    have := Nat.div_add_mod' (v - s) n
    exact .inr ⟨(v - s) / n, (Nat.div_lt_iff_lt_mul hn).2 (by rw [Nat.mul_comm]; omega), (v - s) % n, Nat.mod_lt _ hn, by omega,
      .inl (Nat.mod_lt _ hn)⟩
  · rintro (h | ⟨i, hi, w, hw, rfl, -⟩)
    · omega
    · have : (i + 1) * n ≤ b * n := Nat.mul_le_mul_right _ hi
      nlinarith
theorem place_inj {n i w i' w' : ℕ} (hw : w < n) (hw' : w' < n) (e : i * n + w = i' * n + w') : i = i' ∧ w = w' := by
  have a := congrArg (· % n) e
  simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw'] at a
  subst a
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel e), rfl⟩
theorem seen_new {s b n w i : ℕ} (hw : w < n) : ¬ Seen s b n w i (s + i * n + w) := by
  rintro (h | ⟨i', -, w', hw', e, h⟩)
  · omega
  · have := place_inj (i := i) (i' := i') hw hw' (by omega)
    omega
theorem seen_step {s b n w i : ℕ} (hi : i < b) (hw : w < n) (v : ℕ) :
    Seen s b n w (i + 1) v ↔ v = s + i * n + w ∨ Seen s b n w i v := by
  constructor
  · rintro (h | ⟨i', hi', w', hw', e, h⟩)
    · exact .inr (.inl h)
    · by_cases c : w' = w ∧ i' = i
      · exact .inl (by rw [e, c.1, c.2])
      · exact .inr (.inr ⟨i', hi', w', hw', e, by omega⟩)
  · rintro (rfl | h | ⟨i', hi', w', hw', e, h⟩)
    · exact .inr ⟨i, hi, w, hw, rfl, by omega⟩
    · exact .inl h
    · exact .inr ⟨i', hi', w', hw', e, by omega⟩

end Refine.SeedEngine.Batch.Proof.Link
