import Refine.SeedEngine.Proof.Link.Base
import Refine.SeedEngine.Proof.Link.Slack
/-! # Where the factors of numbers stand -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {y : Linked} {st : link.State} {n : ℕ}

theorem nats3_get (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32))) {j : ℕ} (hj : j < v.val.length) :
    (nats3 v)[j]! = (v.val[j]).val.map (nats ·.val) := by
  rw [getElem!_pos _ j (by simpa [nats3] using hj)]; simp [nats3]
theorem nats_getD (l : List U32) (i : ℕ) : (nats l).getD i 0 = (l[i]!).val := by
  by_cases c : i < l.length <;> simp [nats, c]
/-- Vector j of v has n sums of c numbers under M each. -/
theorem source {v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32))} {j c n M : ℕ} (hj : j < (nats3 v).length)
    (h9 : ((nats3 v)[j]!).length = n) (hc : ∀ b ∈ (nats3 v)[j]!, b.length = c ∧ ∀ e ∈ b, e < M)
    {t : ℕ} (ht : t < n) : ∃ (h1 : j < v.val.length) (h2 : t < (v.val[j]).val.length),
      ((v.val[j]).val[t]).val.length = c ∧ (∀ z ∈ ((v.val[j]).val[t]).val, z.val < M) ∧
      ∀ i, (((nats3 v)[j]!)[t]!).getD i 0 = (((v.val[j]).val[t]).val[i]!).val := by
  have h1 : j < v.val.length := by simpa [nats3] using hj
  rw [nats3_get v h1] at h9 hc ⊢
  have h2 : t < (v.val[j]).val.length := by rw [List.length_map] at h9; omega
  have hb : nats ((v.val[j]).val[t]).val ∈ (v.val[j]).val.map (nats ·.val) := List.mem_map.2 ⟨_, List.getElem_mem h2, rfl⟩
  refine ⟨h1, h2, by simpa using (hc _ hb).1, fun e he => (hc _ hb).2 _ (List.mem_map.2 ⟨e, he, rfl⟩), fun i => ?_⟩
  rw [getElem!_pos _ t (by simpa using h2), List.getElem_map, nats_getD]
theorem under_get {l : List U32} {M : ℕ} (hM : 0 < M) (h : ∀ z ∈ l, z.val < M) (i : ℕ) : (l[i]!).val < M := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact hM
/-- What the factors of vector n read is there. -/
def KnownAt (P : Plan) (st : link.State) (y : Linked) (n : ℕ) : Prop :=
  nats3 st.weights = y.weights ∧ nats3 st.factors = y.factors ∧ Shaped P y ∧ y.weights.length = P.ties.val.length ∧
    ∀ j, (numbersAt P n).factors = .Given j → Complete P y
theorem Known.at (h : Known P st y) : KnownAt P st y n := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ _ => h.2.2.2⟩
theorem direct_source (h : LinkOk P) (hk : KnownAt P st y n) (hn : n < P.numbers.val.length) {j a}
    (e : (numbersAt P n).factors = .Direct j a) {t : ℕ} (ht : t < sumCount (numbersAt P n).modulus.val) :
    ∃ (h1 : j.val < st.weights.val.length) (h2 : t < (st.weights.val[j.val]).val.length),
      ((st.weights.val[j.val]).val[t]).val.length = (numbersAt P n).count.val ∧
      (∀ z ∈ ((st.weights.val[j.val]).val[t]).val, z.val < modValue (numbersAt P n).modulus.val) ∧
      a.val < modValue (numbersAt P n).modulus.val ∧
      ∀ i, factor P y n t i = (((st.weights.val[j.val]).val[t]).val[i]!).val * a.val % modValue (numbersAt P n).modulus.val := by
  obtain ⟨hw, -, hs, hc⟩ := hk
  have ok := (numbersOk h hn).2.2.2.2.2
  rw [e] at ok
  have hj : j.val < y.weights.length := hc.1 ▸ ok.1
  have := hs.2 _ hj
  rw [← ok.2.2.2] at this
  obtain ⟨h1, h2, h3, h4, h5⟩ := source (v := st.weights) (c := tied P j.val) (hw ▸ hj) (hw ▸ this.1) (hw ▸ this.2) ht
  refine ⟨h1, h2, h3.trans ok.2.2.1.symm, h4, ok.2.1, fun i => ?_⟩
  rw [factor, e, ← h5, hw]
theorem given_source (h : LinkOk P) (hk : KnownAt P st y n) (hn : n < P.numbers.val.length) {j}
    (e : (numbersAt P n).factors = .Given j) {t : ℕ} (ht : t < sumCount (numbersAt P n).modulus.val) :
    ∃ (h1 : j.val < st.factors.val.length) (h2 : t < (st.factors.val[j.val]).val.length),
      ((st.factors.val[j.val]).val[t]).val.length = (numbersAt P n).count.val ∧ Red ((st.factors.val[j.val]).val[t]).val ∧
      ∀ i, factor P y n t i = (((st.factors.val[j.val]).val[t]).val[i]!).val := by
  obtain ⟨-, hf, hs, -, hc⟩ := hk
  have hc := hc j e
  have ok := (numbersOk h hn).2.2.2.2.2
  rw [e] at ok
  rw [ok.2.2] at ht
  have hj : j.val < y.factors.length := ok.1.trans_le hc.2.1
  have := hc.2.2 _ ok.1
  have hm : y.factors[j.val]! ∈ y.factors := by rw [getElem!_pos y.factors _ hj]; exact List.getElem_mem hj
  obtain ⟨h1, h2, h3, h4, h5⟩ := source (v := st.factors) (c := (P.factors.val[j.val]!).val) (M := q) (hf ▸ hj) (hf ▸ this.1)
    (hf ▸ fun b hb => ⟨this.2 b hb, hs.1 _ hm b hb⟩) ht
  refine ⟨h1, h2, h3.trans (by rw [ok.2.1]), h4, fun i => ?_⟩
  rw [factor, e, ← h5, hf]
/-- There is no factor past the last number. -/
theorem factor_past (h : LinkOk P) (hk : Known P st y) (hn : n < P.numbers.val.length) {t i : ℕ}
    (ht : t < sumCount (numbersAt P n).modulus.val)
    (hi : (numbersAt P n).count.val ≤ i) : factor P y n t i = 0 := by
  cases e : (numbersAt P n).factors with
  | Direct j a =>
    obtain ⟨_, _, h3, -, -, h5⟩ := direct_source h hk.at hn e ht
    rw [h5, getElem!_neg _ i (by omega)]; simp
  | Given j =>
    obtain ⟨_, _, h3, -, h5⟩ := given_source h hk.at hn e ht
    rw [h5, getElem!_neg _ i (by omega)]; simp
theorem mulQ_spec (a b : U32) (ha : a.val < q) (hb : b.val < q) : mldsa.ring.mul a b ⦃ r => r.val = a.val * b.val % q ⦄ := by
  refine spec_mono (Refine.Mldsa.mul_spec a b ha hb) fun r hr => ?_
  have e : ((r.val : ℕ) : Fq) = ((a.val * b.val : ℕ) : Fq) := by rw [Nat.cast_mul]; exact hr.2
  rw [ZMod.natCast_eq_natCast_iff'] at e
  rw [← e, Nat.mod_eq_of_lt hr.1]
/-- The product under the modulus i. -/
theorem mulMod_spec (i : Usize) (a b : U32) (ha : a.val < modValue i.val) (hb : b.val < modValue i.val) :
    (if i = 0#usize then mldsa.ring.mul a b else fp.mul a b) ⦃ r => r.val = a.val * b.val % modValue i.val ⦄ := by
  split <;> rename_i c
  · subst c; exact mulQ_spec a b ha hb
  · have c : i.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
    rw [modValue, if_neg c] at *
    refine spec_mono (fp.mul_spec a b (isS_self ha) (isS_self hb)) fun r hr => ?_
    have e : ((r.val : ℕ) : Fs) = ((a.val * b.val : ℕ) : Fs) := by rw [Nat.cast_mul]; exact hr.2
    rw [ZMod.natCast_eq_natCast_iff'] at e
    rw [← e, Nat.mod_eq_of_lt hr.1]

end Refine.SeedEngine.Batch.Proof.Link
