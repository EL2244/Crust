import Refine.SeedEngine.Proof.Link.SumsLanes
import Refine.SeedEngine.Proof.Link.SumsFactors
/-! # The sums Z of a dealer -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {y : Linked} {s : store.Store} {x : Mem} {st : link.State} {d : Dealer}

/-- z holds the c numbers A, each cut at bit 40. -/
def Cut (c : ℕ) (z : Array (Array U64 2#usize) 20#usize) (A : ℕ → ℕ) : Prop :=
  ∀ t < c, ((z.val[t]!).val[0]!).val < 2 ^ 40 ∧ ((z.val[t]!).val[0]!).val + 2 ^ 40 * ((z.val[t]!).val[1]!).val = A t

theorem add_word_spec (nine : Usize) (z : Array (Array U64 2#usize) 20#usize) (v : Array U64 64#usize)
    (factors : Array (Array U32 64#usize) 20#usize) {A B : ℕ → ℕ} {c : ℕ} (h9 : nine.val = c) (hc : c ≤ 20) (hz : Cut c z A)
    (hf : ∀ t < c, ∀ a < 64, ((factors.val[t]!).val[a]!).val < 2 ^ 23) (hv : ∀ a < 64, (v.val[a]!).val < 2 ^ 23)
    (hB : ∀ t < c, B t = A t + ∑ a ∈ range 64, ((factors.val[t]!).val[a]!).val * (v.val[a]!).val) (hl : ∀ t < c, B t < 2 ^ 70) :
    link.State.totals_loop0_loop0_loop0 ⟨0#usize, nine⟩ z v factors ⦃ r => Cut c r B ⦄ := by
  unfold link.State.totals_loop0_loop0_loop0
  refine spec_mono (fill_loop _ (fun t (a : Array U64 2#usize) => (a.val[0]!).val < 2 ^ 40 ∧ (a.val[0]!).val + 2 ^ 40 * (a.val[1]!).val = B t)
    _ _ _ (by simp) (by rw [h9]; exact hc) ?_ ?_) fun r hr t ht => hr.1 t (by simp) (h9 ▸ ht)
  · intro t it it' o _ ht e _ g
    rw [h9] at ht
    have lt20 : t.val < (20#usize : Usize).val := by show t.val < 20; omega
    have eo := g _ (.inr le_rfl)
    obtain ⟨z0, z1⟩ := hz _ ht
    simp only [link.State.totals_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with Residue.at_spec o t lt20 as ⟨a, ha⟩
    step with Residue.at_spec a 0#usize (by simp) as ⟨i, hi⟩
    step with Residue.at_spec factors t lt20 as ⟨a1, h1⟩
    rw [eo] at ha
    have ei : i.val = ((z.val[t.val]!).val[0]!).val := by rw [hi, ha]
    step with weighed_sum_spec i a1 v (ei ▸ z0) (h1 ▸ hf _ ht) hv as ⟨sum, s1, s2⟩
    step as ⟨i1, hi1⟩
    have e1 : i1.val = 2 ^ 40 := by rw [hi1, Nat.shiftLeft_eq, U64.size_eq]; norm_num
    step as ⟨i2, hi2⟩
    step with Residue.at_spec o t lt20 as ⟨a2, h2⟩
    step with Residue.at_spec a2 1#usize (by simp) as ⟨i4, h4⟩
    rw [eo] at h2
    have e4 : i4.val = ((z.val[t.val]!).val[1]!).val := by rw [h4, h2]
    step as ⟨i5, h5⟩
    step as ⟨r, hr⟩
    have e3 : (sum &&& i2).val = sum.val % 2 ^ 40 := Scalar.and_low (by omega)
    have e6 : (core.num.U64.wrapping_add i4 i5).val = (i4.val + i5.val) % 18446744073709551616 := by
      rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, size64]
    suffices k : (sum &&& i2).val < 2 ^ 40 ∧ (sum &&& i2).val + 2 ^ 40 * (core.num.U64.wrapping_add i4 i5).val = B t.val from
      ⟨Array.make 2#usize [sum &&& i2, core.num.U64.wrapping_add i4 i5], by simpa only [Array.make_val, List.getElem!_cons_zero] using k.1,
        by simpa only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ] using k.2, congrArg (fun u => ControlFlow.cont (it', u)) hr⟩
    have b1 := hB _ ht
    have b2 := hl _ ht
    rw [← h1] at b1
    rw [e3, e6, h5, Nat.shiftRight_eq_div_pow]
    omega
  · intro it it' o e
    simp only [link.State.totals_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem sumN_words (h : LinkOk P) (hk : Known P st y) {n : ℕ} (hn : n < P.numbers.val.length) {t : ℕ}
    (ht : t < sumCount (numbersAt P n).modulus.val) :
    ∑ i ∈ range (64 * wordsN P n), factor P y n t i * numberAt P x n i = sumN P y x t n := by
  refine (sum_subset (range_subset_range.2 (by unfold wordsN; omega)) fun i _ hi => ?_).symm
  rw [factor_past h hk hn ht (by simpa using hi), zero_mul]

theorem add_vector_spec (h : Linking P s x) (hk : Known P st y) {n : ℕ} (hn : n < P.numbers.val.length) (words modulus : Usize)
    (z : Array (Array U64 2#usize) 20#usize) {A : ℕ → ℕ} (hm : modulus.val ≤ 1)
    (hw : words.val = if (numbersAt P n).modulus.val = modulus.val then wordsN P n else 0) (hz : Cut (sumCount modulus.val) z A)
    (t : ∀ i < bitsN P n, (x.values (wireN P n i)).There) (hl : ∀ t, A t + sumIn P y x modulus.val t n < 2 ^ 70) :
    link.State.totals_loop0_loop0 ⟨0#usize, words⟩ st modulus s z (numbersAt P n).owner (numbersAt P n).count (numbersAt P n).bits
      (numbersAt P n).factors (numbersAt P n).modulus ⦃ r => Cut (sumCount modulus.val) r fun t => A t + sumIn P y x modulus.val t n ⦄ := by
  unfold link.State.totals_loop0_loop0
  refine index_loop _ (fun w r => Cut (sumCount modulus.val) r fun t => A t + ∑ i ∈ range (64 * w), factor P y n t i * numberAt P x n i)
    _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro w it it' o hw' e g
    have em : (numbersAt P n).modulus.val = modulus.val := by by_contra c; rw [if_neg c] at hw; omega
    rw [if_pos em] at hw
    simp only [sumIn, if_pos em] at hl
    rw [hw] at hw'
    simp only [link.State.totals_loop0_loop0.body, e, bind_tc_ok]
    step with numbers_spec h hn w hw' t as ⟨v, hv⟩
    step with exponents_spec h.words h.link hk hn w hw' as ⟨f, hf⟩
    rw [em] at hf
    step with moduli_spec _ hm as ⟨m, _, _, m9, _, _⟩
    step with add_word_spec _ o v f (B := fun t => A t + ∑ i ∈ range (64 * (w.val + 1)), factor P y n t i * numberAt P x n i) m9 (sizes hm).2.1 g
      (fun t ht a ha => by rw [hf t ht a ha]; exact (factor_lt h.link hk.2.2.1 hn _ _).trans_le (em ▸ (sizes hm).2.2.2.2.2.2.2.1.trans (by norm_num)))
      (fun a ha => by rw [hv a ha]; exact numberAt_lt h.link hn _)
      (fun t ht => by
        rw [Nat.mul_succ, sum_range_add, add_assoc]
        exact congrArg _ (congrArg _ (sum_congr rfl fun a ha => by rw [hf t ht a (mem_range.1 ha), hv a (mem_range.1 ha)])))
      (fun t ht => by
        refine lt_of_le_of_lt (Nat.add_le_add_left ?_ _) (hl t)
        rw [← sumN_words h.link hk hn (em ▸ ht)]
        exact sum_le_sum_of_subset (range_subset_range.2 (by omega))) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' o e g
    simp only [link.State.totals_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun t ht => ?_⟩
    have := g t ht
    dsimp only at this ⊢
    unfold sumIn
    split <;> rename_i c
    · rwa [hw, if_pos c, sumN_words h.link hk hn (c ▸ ht)] at this
    · simpa [hw, c] using this

theorem totals_spec (h : Linking P s x) (hk : Known P st y) (hd : DealerOk P d) (modulus : Usize) (hm : modulus.val ≤ 1)
    (t : ∀ w ∈ numberWires P d, (x.values w).There) :
    link.State.totals st P d modulus s ⦃ r => Cut (sumCount modulus.val) r (sumZ P y x d modulus.val) ⦄ := by
  unfold link.State.totals link.State.totals_loop0
  refine index_loop _ (fun l r => Cut (sumCount modulus.val) r fun t => (((nats d.numbers.val).take l).map (sumIn P y x modulus.val t)).sum)
    _ _ _ _ (by simp)
    (fun t ht => ?_) ?_ ?_
  · have := (sizes hm).2.1
    rw [Array.repeat_val, getElem!_pos _ t (by simp; omega), List.getElem_replicate, Array.repeat_val]; simp
  · intro l it it' o hl e g
    have hl : l.val < d.numbers.val.length := by simpa using hl
    have hn := numAt_lt hd hl
    have up : ∀ t, (((nats d.numbers.val).take (l.val + 1)).map (sumIn P y x modulus.val t)).sum =
        (((nats d.numbers.val).take l.val).map (sumIn P y x modulus.val t)).sum + sumIn P y x modulus.val t (numAt d l.val) := fun t => by
      rw [sum_take_succ _ _ (by simpa using hl), nats_at hl]
    simp only [link.State.totals_loop0.body, e, bind_tc_ok]
    step with numAt_at l hl as ⟨i, hi⟩
    step with numbers_at i (hi ▸ hn) as ⟨n, en⟩
    rw [hi] at en
    subst en
    apply spec_bind (Pₘ := fun w : Usize => w.val =
      if (numbersAt P (numAt d l.val)).modulus.val = modulus.val then wordsN P (numAt d l.val) else 0)
    · split <;> rename_i c
      · rw [if_pos (congrArg UScalar.val c)]
        exact spec_mono (core.num.Usize.div_ceil_spec _ _ (by rw [lanes_val]; omega)) fun w hw => by rw [hw, lanes_val]; rfl
      · rw [if_neg fun z => c (UScalar.eq_of_val_eq z)]
        exact (spec_ok _).2 rfl
    intro w hw
    step with add_vector_spec h hk hn w modulus o hm hw g (fun i hi => t _ (wireN_mem hl hi)) (fun t => by
      have := sum_take_le (nats d.numbers.val) (sumIn P y x modulus.val t) (l.val + 1)
      have := sumZ_le (x := x) h.link hk.2.2.1 hd modulus.val t
      have : termMax modulus.val ≤ 8380416 * 8388607 := by unfold termMax; split <;> omega
      rw [sumZ_eq] at *
      rw [← up]; omega) as ⟨r, hr⟩
    exact ⟨_, rfl, by simpa only [up] using hr⟩
  · intro it it' o e g
    simp only [link.State.totals_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at g
    simpa only [← sumZ_eq] using g

end Refine.SeedEngine.Batch.Proof.Link
