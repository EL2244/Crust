import Sylvanite.Proof.Impl.RingView
/-! ring.rs: the forward and inverse transforms of vectors, over `Neg (ZMod q) N`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q}

theorem Ring.WF.pos (h : Ring.WF r q N logn ψ) : 0 < N := by rw [h.hN]; positivity

theorem Ring.WF.neg_one_ne (h : Ring.WF r q N logn ψ) : (-1 : ZMod q) ≠ 1 := by
  intro e
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -e
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  have := h.zq.gt
  omega

/-- Every value vector is the value form of exactly one ring element. -/
theorem Ring.WF.bijective (h : Ring.WF r q N logn ψ) : Function.Bijective (Neg.ntt logn ψ h.root) :=
  haveI := Fact.mk h.prime
  Neg.ntt_bijective h.neg_one_ne h.hN ψ h.root

theorem Ring.WF.exists_matVals (h : Ring.WF r q N logn ψ) {m n : ℕ} {l : List U64}
    (hl : l.length = m * n * N) (hb : Bd q l) :
    ∃ M : Matrix (Fin m) (Fin n) (Neg (ZMod q) N), MatVals h l M :=
  ⟨fun i j => (h.bijective.2 (blk q N l (i * n + j))).choose, hl, hb,
    fun i j => (h.bijective.2 (blk q N l (i * n + j))).choose_spec.symm⟩

theorem ntt_cf (h : ψ ^ N = -1) (l : List U64) (i : ℕ) (c : Fin N) :
    Neg.ntt logn ψ h (cf q N l i) c =
      ∑ j ∈ Finset.range N, vw q l (i * N + j) * nttPoint logn ψ c ^ j := by
  rw [cf, Neg.ntt_ofCoeff, Finset.sum_range]; rfl

theorem ntt_vec_spec (h : Ring.WF r q N logn ψ) {k : ℕ} (a : Slice U64) {v : Fin k → Neg (ZMod q) N}
    (ha : Coefs q N a.val v) : r.ntt_vec a ⦃ o => Vals h o.val v ⦄ := by
  have hp := h.pos
  obtain rfl := h.n_eq
  unfold ring.Ring.ntt_vec
  step as ⟨kk, hk⟩
  have hk' : k = kk.val := by rw [hk]; simp [ha.len, Nat.mul_div_cancel _ hp]
  clear hk
  subst hk'
  refine WP.spec_mono (map_blocks (q := q) (ntt.Ntt.fwd r.ntt r.zq) r.n kk a
    (fun i c => ∑ j ∈ Finset.range r.n.val, vw q a.val (i * r.n.val + j) * nttPoint logn ψ c ^ j)
    ha.len ha.red fun i _ s s1 s2 s3 => ?_) fun o ho => ⟨ho.len, ho.red, fun i => funext fun c => ?_⟩
  · apply WP.spec_mono (h.ntt.fwd s 1 (by rw [s1, mul_one, h.hN]) s2)
    rintro o ⟨o1, o2, o3⟩
    refine ⟨o1.trans s1, o2, fun c hc => ?_⟩
    have := o3 c (h.hN ▸ hc) 0 one_pos
    simp only [mul_one, add_zero, ← h.hN] at this
    rw [this]
    exact Finset.sum_congr rfl fun j hj => by rw [s3 j (Finset.mem_range.1 hj)]
  · rw [← ha.eq i, ntt_cf]; exact ho.eq i i.2 c c.2

theorem intt_vec_spec (h : Ring.WF r q N logn ψ) {k : ℕ} (a : Slice U64)
    {v : Fin k → Neg (ZMod q) N} (ha : Vals h a.val v) : r.intt_vec a ⦃ o => Coefs q N o.val v ⦄ := by
  have hp := h.pos
  obtain rfl := h.n_eq
  have : NeZero r.n.val := ⟨hp.ne'⟩
  unfold ring.Ring.intt_vec
  step as ⟨kk, hk⟩
  have hk' : k = kk.val := by rw [hk]; simp [ha.len, Nat.mul_div_cancel _ hp]
  clear hk
  subst hk'
  let g : ℕ → ℕ → ZMod q := fun i c =>
    if e : i < kk.val ∧ c < r.n.val then Neg.coeff (v ⟨i, e.1⟩) ⟨c, e.2⟩ else 0
  refine WP.spec_mono (map_blocks (q := q) (ntt.Ntt.inv r.ntt r.zq) r.n kk a g
    ha.len ha.red fun i hi s s1 s2 s3 => ?_) fun o ho => ⟨ho.len, ho.red, fun i => ?_⟩
  · apply WP.spec_mono (h.ntt.inv s 1 (fun _ => g i) (by rw [s1, mul_one, h.hN]) s2 ?_)
    · rintro o ⟨o1, o2, o3⟩
      exact ⟨o1.trans s1, o2, fun c hc => by simpa using o3 c (h.hN ▸ hc) 0 one_pos⟩
    · intro c hc l hl
      obtain rfl : l = 0 := by omega
      rw [← h.hN] at hc ⊢
      have e := congrFun (ha.eq ⟨i, hi⟩) ⟨c, hc⟩
      rw [← Neg.ofCoeff_coeff (v _), Neg.ntt_ofCoeff] at e
      rw [mul_one, add_zero, s3 c hc, Finset.sum_range]
      exact e.trans (Finset.sum_congr rfl fun j _ => by simp [g, hi])
  · rw [← Neg.ofCoeff_coeff (v i), cf]; congr 1; funext c
    exact (ho.eq i i.2 c c.2).trans (by simp [g])

end Sylvanite.Impl
