import Sylvanite.Proof.Impl.NizkBAux
import Sylvanite.Gen.NizkB
import Sylvanite.Proof.Math.Nizk.TailBAlg
import Sylvanite.Proof.Math.Nizk.Inst
/-! Transforms and sums over the roots of `X^k + 1` in nizk_b.rs. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_core Finset Polynomial
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.B
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq}

omit [Fact q.Prime] in
theorem q_ne_two (h : Zq.WF z q) : q ≠ 2 := by rcases h.ok with h | h <;> omega

/-- A vector whose values on the points of a transform are those of `P` holds the coefficients of `P`. -/
theorem coeff_of_values (h : Zq.WF z q) {logn : ℕ} {ψ : ZMod q} (hψ : ψ ^ 2 ^ logn = -1) (P : (ZMod q)[X])
    (hP : P.natDegree < 2 ^ logn) (f : ℕ → ZMod q)
    (hf : ∀ i < 2 ^ logn, ∑ j ∈ range (2 ^ logn), f j * nttPoint logn ψ i ^ j = P.eval (nttPoint logn ψ i)) :
    ∀ j < 2 ^ logn, f j = P.coeff j := by
  let Q : (ZMod q)[X] := ofFn (2 ^ logn) fun j => f j
  have hQ : Q.natDegree < 2 ^ logn := ofFn_natDegree_lt (Nat.one_le_two_pow) _
  have e : Q = P := by
    refine eq_of_degrees_lt_of_eval_index_eq (range (2 ^ logn)) (nttPoint_injOn (neg_one_ne_one (q_ne_two h)) hψ)
      ?_ ?_ fun i hi => ?_
    · rw [card_range]; exact degree_le_natDegree.trans_lt (by exact_mod_cast hQ)
    · rw [card_range]; exact degree_le_natDegree.trans_lt (by exact_mod_cast hP)
    · rw [← hf i (mem_range.1 hi), eval_eq_sum_range' hQ]
      exact sum_congr rfl fun j hj => by rw [ofFn_coeff_eq_val_of_lt _ (mem_range.1 hj)]
  intro j hj
  rw [← e, ofFn_coeff_eq_val_of_lt _ hj]

theorem inv_vec (h : Zq.WF z q) {t : ntt.Ntt} {logn : ℕ} {ψ : ZMod q} (ht : Ntt.WF t q logn ψ) (a : Slice U64)
    {f} (ha : IsVec q (2 ^ logn) a.val f) (P : (ZMod q)[X]) (hP : P.natDegree < 2 ^ logn)
    (hf : ∀ i < 2 ^ logn, f i = P.eval (nttPoint logn ψ i)) :
    ntt.Ntt.inv t z a ⦃ r => IsVec q (2 ^ logn) r.val P.coeff ⦄ := by
  apply WP.spec_mono (Ntt.inv_spec h ht a 1 (by simp [ha.len]) ha.bd)
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1.trans ha.len, h2, coeff_of_values h ht.root P hP _ fun i hi => ?_⟩
  have := h3 i hi 0 one_pos
  simp only [mul_one, add_zero] at this
  rw [this, ha.val i hi, hf i hi]

theorem fwd_vec (h : Zq.WF z q) {t : ntt.Ntt} {logn : ℕ} {ψ : ZMod q} (ht : Ntt.WF t q logn ψ) (a : Slice U64)
    {f} (ha : IsVec q (2 ^ logn) a.val f) :
    ntt.Ntt.fwd t z a ⦃ r => IsVec q (2 ^ logn) r.val
      fun i => ∑ j ∈ range (2 ^ logn), f j * nttPoint logn ψ i ^ j ⦄ := by
  apply WP.spec_mono (Ntt.fwd_spec h ht a 1 (by simp [ha.len]) ha.bd)
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1.trans ha.len, h2, fun i hi => ?_⟩
  have := h3 i hi 0 one_pos
  simp only [mul_one, add_zero] at this
  rw [this]
  exact sum_congr rfl fun j hj => by rw [ha.val j (mem_range.1 hj)]

/-- Interpolation on the points of the transform of size `k`. -/
noncomputable abbrev ip (k logk : ℕ) (ψ : ZMod q) (v : Fin k → ZMod q) : (ZMod q)[X] :=
  Lagrange.interpolate univ (fun c : Fin k => nttPoint logk ψ c) v

theorem ω_inj (h : Zq.WF z q) {k logk : ℕ} {ψ : ZMod q} (hψ : ψ ^ 2 ^ logk = -1) (hk : k = 2 ^ logk) :
    Function.Injective fun c : Fin k => nttPoint logk ψ c := fun a b e =>
  Fin.ext (nttPoint_injOn (neg_one_ne_one (q_ne_two h)) hψ (by simp [← hk]) (by simp [← hk]) e)

theorem ip_deg (h : Zq.WF z q) {k logk : ℕ} {ψ : ZMod q} (hψ : ψ ^ 2 ^ logk = -1) (hk : k = 2 ^ logk) (v) :
    (ip k logk ψ v).natDegree < k := by
  have := Lagrange.degree_interpolate_lt (s := univ) v (ω_inj h hψ hk).injOn
  rw [card_univ, Fintype.card_fin] at this
  by_cases h0 : ip k logk ψ v = 0
  · rw [h0, hk]; simp
  · exact (natDegree_lt_iff_degree_lt h0).2 this

theorem interp_spec (h : Zq.WF z q) {t : ntt.Ntt} {k logk : ℕ} {ψ : ZMod q} (ht : Ntt.WF t q logk ψ)
    (hk : k = 2 ^ logk) (v : Slice U64) {f} (hv : IsVec q k v.val f) :
    nizk_b.interp z t v ⦃ r => IsVec q k r.val (ip k logk ψ fun c => f c).coeff ⦄ := by
  subst hk
  unfold nizk_b.interp
  step with to_vec_spec as ⟨a, ha⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with inv_vec h ht a.slice (ha ▸ hv) (ip _ logk ψ fun c => f c) (ip_deg h ht.root rfl _) as ⟨r, hr⟩
  · intro i hi
    exact (Lagrange.eval_interpolate_at_node (fun c : Fin (2 ^ logk) => f c) (ω_inj h ht.root rfl).injOn
      (mem_univ ⟨i, hi⟩)).symm
  exact hr

variable {p : nizk_b.ParamsB} {B logk logq : ℕ} {ψk ψq : ZMod q}

theorem spread_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (a : Slice U64) {n} {P : (ZMod q)[X]}
    (ha : IsVec q n a.val P.coeff) (hP : P.natDegree < n) (hn : n ≤ p.nq.val) :
    nizk_b.spread z p a ⦃ r => IsVec q p.nq.val r.val fun i => P.eval (nttPoint logq ψq i) ⦄ := by
  unfold nizk_b.spread
  step with placed_spec h a 0#usize p.nq ha (by simpa using hn) as ⟨b, hb⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  rw [hp.nq.1] at hb hn ⊢
  step with fwd_vec h hp.tq b.slice hb as ⟨r, hr⟩
  refine hr.congr fun i _ => ?_
  rw [eval_eq_sum_range' (hP.trans_le hn)]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with c
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by simp at c; omega)]

theorem omega_mean_spec (h : Zq.WF z q) (k : Usize) (a : Slice U64) {n} {P : (ZMod q)[X]}
    (ha : IsVec q n a.val P.coeff) (hP : P.natDegree < n) (hk : 0 < k.val) (hb : n + k.val ≤ 2 ^ 20) :
    nizk_b.omega_mean z k a ⦃ r => r.val < q ∧ ∃ M, P.natDegree < M * k.val ∧
      (r.val : ZMod q) = ∑ i ∈ range M, (-1) ^ i * P.coeff (i * k.val) ⦄ := by
  have hl := ha.len
  have := usize_max_ge
  unfold nizk_b.omega_mean nizk_b.omega_mean_loop
  apply loop.spec_decr_nat (fun x : U64 × Bool × Usize => n + k.val - x.2.2.val)
    (fun x => x.1.val < q ∧ x.2.2.val < n + k.val ∧ ∃ M, x.2.2.val = M * k.val ∧ (x.2.1 = true ↔ Even M) ∧
      (x.1.val : ZMod q) = ∑ i ∈ range M, (-1) ^ i * P.coeff (i * k.val))
  · rintro ⟨s, pl, i⟩ ⟨h1, h2, M, h3, h4, h5⟩
    dsimp only at *
    unfold nizk_b.omega_mean_loop.body
    dsimp only
    split
    · have hi : i.val < n := by scalar_tac
      have key : (if pl = true then do let i2 ← Slice.index_usize a i; zq.Zq.add z s i2
          else do let i2 ← Slice.index_usize a i; zq.Zq.sub z s i2) ⦃ r => r.val < q ∧
          (r.val : ZMod q) = ∑ i ∈ range (M + 1), (-1) ^ i * P.coeff (i * k.val) ⦄ := by
        split
        · step with ent_spec a i ha hi as ⟨x, hx, hx'⟩
          step with add_spec h as ⟨r, hr, hr'⟩
          refine ⟨hr, ?_⟩
          rw [hr', sum_range_succ, h5, hx', h3, (h4.1 ‹_›).neg_one_pow, one_mul]
        · step with ent_spec a i ha hi as ⟨x, hx, hx'⟩
          step with sub_spec h as ⟨r, hr, hr'⟩
          refine ⟨hr, ?_⟩
          rw [hr', sum_range_succ, h5, hx', h3,
            (Nat.not_even_iff_odd.1 fun e => ‹¬ pl = true› (h4.2 e)).neg_one_pow]
          ring
      step with key as ⟨s1, hs1, hs1'⟩
      step as ⟨i2, hi2⟩
      refine ⟨hs1, by omega, ⟨M + 1, by rw [hi2, h3]; ring, ?_, hs1'⟩, by omega⟩
      simp [Nat.even_add_one, ← h4]
    · simp only [WP.spec_ok]
      exact ⟨h1, M, by scalar_tac, h5⟩
  · exact ⟨by have := h.ok; rcases this with h | h <;> simp <;> omega, by simp; omega, 0, by simp, by simp, by simp⟩

end Sylvanite.Impl.B
