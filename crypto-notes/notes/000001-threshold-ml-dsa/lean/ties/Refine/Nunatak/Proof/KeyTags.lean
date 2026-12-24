import Refine.Nunatak.Proof.Tags
import Refine.Mldsa.Proof.Ntt
import Fips204.Main
/-! # The dealer's key tags -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open nunatak Gf

/-- The adjoint a* of a polynomial: a*_0 = a_0 and a*_j = -a_(256 - j). -/
def adj (A : Fin 256 → Fq) (j : Fin 256) : Fq := if j = 0 then A 0 else -A (-j)
/-- The inner product of A with X^k S is a coefficient of the product of A* and S. -/
theorem shift_dot (A S : Fin 256 → Fq) (k : Fin 256) :
    ∑ m, A m * ∑ e, (if e ≤ m then (((Pi.single k 1 : Fin 256 → ℤ) (m - e) : ℤ) : Fq)
      else -(((Pi.single k 1 : Fin 256 → ℤ) (m - e) : ℤ) : Fq)) * S e =
    (if k = 0 then 1 else -1) * (Fips204.ringProduct (Vector.ofFn (adj A)) (Vector.ofFn S))[-k] := by
  simp only [Fips204.ringProduct, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single (e + k) (fun m _ hm => by
    rw [Pi.single_eq_of_ne (fun h => hm (by rw [← h]; abel))]; simp) (by simp), add_sub_cancel_left, Pi.single_eq_same,
    adj, show -(-k - e) = e + k by abel]
  have h1 : -k - e = 0 ↔ e + k = 0 := by rw [show -k - e = -(e + k) by abel, neg_eq_zero]
  have va : (e + k).val = (e.val + k.val) % 256 := Fin.val_add e k
  have vn : (-k).val = (256 - k.val) % 256 := Fin.val_neg' k
  have := e.2; have := k.2
  simp only [h1, Fin.le_def, Fin.ext_iff, va, vn, Fin.val_zero]
  by_cases z : (e.val + k.val) % 256 = 0
  · rw [show e + k = 0 from Fin.ext (va.trans z)]
    split_ifs <;> first | (exfalso; omega) | simp
  · split_ifs <;> first | (exfalso; omega) | simp
theorem intt_sum {n : ℕ} (a b : ℕ → Fips204.Rq) (w : Fips204.Rq)
    (h : ∀ j : Fin 256, w[j] = ∑ i ∈ Finset.range n, (Fips204.ntt (a i))[j] * (Fips204.ntt (b i))[j]) (m : Fin 256) :
    (Fips204.intt w)[m] = ∑ i ∈ Finset.range n, (Fips204.ringProduct (a i) (b i))[m] := by
  obtain ⟨-, f, i1, i2, pr, -⟩ := Fips204.Main.transform
  have : w = Fips204.ntt (Vector.ofFn fun m => ∑ i ∈ Finset.range n, (Fips204.ringProduct (a i) (b i))[m]) := by
    refine Vector.ext fun j hj => ?_
    refine (h ⟨j, hj⟩).trans (Eq.trans ?_ (f _ ⟨j, hj⟩).symm)
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (f (Fips204.ringProduct (a i) (b i)) ⟨j, hj⟩)
    rw [← pr, i2]; simp [Fips204.multiplyNTT]
  rw [this, i1]; simp

theorem rq_at (a : Mldsa.Poly) (j : Fin 256) : (Mldsa.rq a)[j] = ((a.val[j.val]!).val : Fq) := by simp [Mldsa.rq]
theorem rq_of {a : Mldsa.Poly} {f : Fin 256 → Fq} (h : ∀ j : Fin 256, ((a.val[j.val]!).val : Fq) = f j) :
    Mldsa.rq a = Vector.ofFn f := by
  rw [← funext h, Mldsa.rq]

theorem adjoint_spec (v : Slice U32) (f : Usize) (hf : f.val + 256 ≤ v.val.length)
    (hv : ∀ j < 256, (v.val[f.val + j]!).val < q) : tags.adjoint v f ⦃ a =>
      Mldsa.Red a ∧ Mldsa.rq a = Vector.ofFn (adj fun m => ((v.val[f.val + m.val]!).val : Fq)) ⦄ := by
  unfold tags.adjoint
  step as ⟨x, ex⟩
  step as ⟨a0, e0⟩
  unfold tags.adjoint_loop
  refine WP.spec_mono (fill_loop _ (fun j t => t.val < q ∧ (t.val : Fq) = -(v.val[f.val + (256 - j)]!).val) _ _ a0
    (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' z h1 hj e _ _
    have h1 : 1 ≤ j.val := h1
    have hj : j.val < 256 := hj
    simp only [tags.adjoint_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [bang, show i1.val = f.val + (256 - j.val) by omega] at e2
    have := e2 ▸ hv (256 - j.val) (by omega)
    step with Mldsa.sub_spec 0#u32 i2 (by decide) this as ⟨i3, b3, e3⟩
    step as ⟨a1, ea⟩
    exact ⟨i3, b3, by rw [e3, e2]; simp, by rw [ea]⟩
  · intro it it' z e
    simp [tags.adjoint_loop.body, e]
  · have z : r.val[0]! = v.val[f.val + 0]! := by
      rw [hr.2 0 (.inl (by simp)), e0, set_bang _ _ _ _ (by simp), if_pos (by simp), ex, bang]; rfl
    refine ⟨fun j hj => ?_, rq_of fun j => ?_⟩
    · by_cases h : j = 0
      · rw [h, z]; exact hv 0 (by norm_num)
      · exact (hr.1 j (by simp; omega) hj).1
    · unfold adj
      split
      · subst_vars; exact congrArg (fun y : U32 => (y.val : Fq)) z
      · rename_i h
        have h : j.val ≠ 0 := fun h' => h (Fin.ext h')
        beta_reduce
        rw [(hr.1 j (by simp; omega) j.2).2, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]

abbrev Blocks := Std.Array Mldsa.Poly 11#usize
theorem transform_inner (s : Slice U32) (f : U32) (out : Blocks) (first p : Usize) (hf : f.val < q)
    (hp : first.val + p.val < 11) (hl : 256 * p.val + 256 ≤ s.val.length) (hs : ∀ j < 256, (s.val[256 * p.val + j]!).val < q) :
    tags.transform_loop0_loop0 ⟨0#usize, 256#usize⟩ s f out first p ⦃ r =>
      (∀ b, b ≠ first.val + p.val → r.val[b]! = out.val[b]!) ∧ ∀ j < 256, ((r.val[first.val + p.val]!).val[j]!).val < q ∧
        ((((r.val[first.val + p.val]!).val[j]!).val : ℕ) : Fq) = f.val * (s.val[256 * p.val + j]!).val ⦄ := by
  unfold tags.transform_loop0_loop0
  refine index_loop _ (fun k r => (∀ b, b ≠ first.val + p.val → r.val[b]! = out.val[b]!) ∧
    ∀ j < k, ((r.val[first.val + p.val]!).val[j]!).val < q ∧
      ((((r.val[first.val + p.val]!).val[j]!).val : ℕ) : Fq) = f.val * (s.val[256 * p.val + j]!).val) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro k it it' z hk e ⟨h1, h2⟩
    have hk : k.val < 256 := hk
    simp only [tags.transform_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [bang, e1, ei] at e2
    step with Mldsa.mul_spec f i2 hf (e2 ▸ hs _ hk) as ⟨i3, b3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨a, back, ea, eb⟩
    step as ⟨a1, ea1⟩
    refine ⟨_, rfl, fun b hb => ?_, fun j hj => ?_⟩
    · rw [eb, set_bang _ _ _ _ (by scalar_tac), if_neg (by omega), h1 b hb]
    · rw [eb, set_bang _ _ _ _ (by scalar_tac), if_pos e4.symm, ea1, set_bang _ _ _ _ hk]
      split
      · rename_i hj'; rw [hj']; exact ⟨b3, by rw [e3, e2]⟩
      · rw [ea, bang, e4]; exact h2 j (by omega)
  · rintro it it' z e h
    simp only [tags.transform_loop0_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
theorem transform_blocks (s : Slice U32) (f : U32) (out : Blocks) (first count : Usize) (hf : f.val < q)
    (hc : first.val + count.val ≤ 11) (hl : 256 * count.val ≤ s.val.length)
    (hs : ∀ j < 256 * count.val, (s.val[j]!).val < q) :
    tags.transform s f out first count ⦃ r => (∀ b < first.val, r.val[b]! = out.val[b]!) ∧ ∀ p < count.val,
      Mldsa.Red r.val[first.val + p]! ∧ Mldsa.rq r.val[first.val + p]! =
        Fips204.ntt (Vector.ofFn fun m => (f.val : Fq) * (s.val[256 * p + m.val]!).val) ⦄ := by
  unfold tags.transform tags.transform_loop0
  refine index_loop _ (fun k r => (∀ b < first.val, r.val[b]! = out.val[b]!) ∧ ∀ p < k,
      Mldsa.Red r.val[first.val + p]! ∧ Mldsa.rq r.val[first.val + p]! =
        Fips204.ntt (Vector.ofFn fun m => (f.val : Fq) * (s.val[256 * p + m.val]!).val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' z hp e ⟨h1, h2⟩
    simp only [tags.transform_loop0.body, e, bind_tc_ok]
    step with transform_inner s f z first p hf (by omega) (by omega) (fun j hj => hs _ (by omega)) as ⟨o, g1, g2⟩
    step as ⟨i, ei⟩
    step as ⟨a, back, ea, eb⟩
    rw [bang, ei] at ea
    step with Mldsa.ntt_spec a (fun j hj => ea ▸ (g2 j hj).1) as ⟨a1, b1, e1⟩
    refine ⟨_, rfl, fun b hb => ?_, fun p' hp' => ?_⟩
    · rw [eb, set_bang _ _ _ _ (by scalar_tac), if_neg (by omega), g1 b (by omega), h1 b hb]
    · rw [eb, set_bang _ _ _ _ (by scalar_tac)]
      split
      · obtain rfl : p' = p.val := by omega
        exact ⟨b1, by rw [e1, rq_of fun j => ea ▸ (g2 j j.2).2]⟩
      · rw [g1 _ (by omega)]; exact h2 p' (by omega)
  · rintro it it' z e h
    simp only [tags.transform_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

theorem correlation_spec (c : tags.Chi) (r : Usize) (piece : Blocks) (S : ℕ → Fips204.Rq) (hr : r.val < 9)
    (hl : c.values.val.length = 25344) (hv : ∀ j < 25344, (c.values.val[j]!).val < q)
    (hp : ∀ b < 11, Mldsa.Red piece.val[b]! ∧ Mldsa.rq piece.val[b]! = Fips204.ntt (S b)) :
    tags.correlation c r piece ⦃ p => Mldsa.Red p ∧ ∀ m : Fin 256, ((p.val[m.val]!).val : Fq) = ∑ b ∈ Finset.range 11,
      (Fips204.ringProduct (Vector.ofFn (adj fun m => ((c.values.val[r.val * 2816 + 256 * b + m.val]!).val : Fq))) (S b))[m] ⦄ := by
  set A : ℕ → Fips204.Rq := fun b => Vector.ofFn (adj fun m => ((c.values.val[r.val * 2816 + 256 * b + m.val]!).val : Fq))
  have dv : (alloc.vec.Vec.deref c.values).val = c.values.val := by simp [alloc.vec.Vec.deref]
  unfold tags.correlation
  have blocks : tags.BLOCKS ⦃ n => n = 11#usize ⦄ := by
    unfold tags.BLOCKS params.NONCE_LEN params.COMMIT_LEN
    step*
  have loop0 : tags.correlation_loop0 ⟨0#usize, 11#usize⟩ c r piece (Array.repeat 256#usize 0#u64) ⦃ s =>
      ∀ j : Fin 256, (s.val[j.val]!).val ≤ 11 * 2 ^ 46 ∧ (((s.val[j.val]!).val : ℕ) : Fq) =
        ∑ b ∈ Finset.range 11, (Fips204.ntt (A b))[j] * (Fips204.ntt (S b))[j] ⦄ := by
    unfold tags.correlation_loop0
    refine index_loop _ (fun k s => ∀ j : Fin 256, (s.val[j.val]!).val ≤ k * 2 ^ 46 ∧ (((s.val[j.val]!).val : ℕ) : Fq) =
        ∑ b ∈ Finset.range k, (Fips204.ntt (A b))[j] * (Fips204.ntt (S b))[j]) _ _ _ _ (by simp) (fun j => ?_) ?_ ?_
    · have : (Array.repeat 256#usize 0#u64).val[j.val]! = 0#u64 := by
        rw [Array.repeat_val, ← bang _ _ (by rw [List.length_replicate]; exact j.2), List.getElem_replicate]
      rw [this]; simp
    · intro b it it' s hb e hI
      have hb : b.val < 11 := hb
      simp only [tags.correlation_loop0.body, e, bind_tc_ok]
      step with tag_columns as ⟨n, en⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      rw [e1, e2, en] at e3
      step with adjoint_spec (alloc.vec.Vec.deref c.values) i3 (by rw [dv]; omega)
        (fun j hj => by rw [dv]; exact hv _ (by omega)) as ⟨a, ra, ea⟩
      step with Mldsa.ntt_spec a ra as ⟨a1, r1, ea1⟩
      rw [ea, dv, e3] at ea1
      have inner : tags.correlation_loop0_loop0 ⟨0#usize, 256#usize⟩ piece s b a1 ⦃ t => ∀ j < 256, (t.val[j]!).val =
          (s.val[j]!).val + (a1.val[j]!).val * ((piece.val[b.val]!).val[j]!).val ⦄ := by
        unfold tags.correlation_loop0_loop0
        refine WP.spec_mono (fill_loop _ (fun j t => t.val =
          (s.val[j]!).val + (a1.val[j]!).val * ((piece.val[b.val]!).val[j]!).val) _ _ s (by simp) (by simp) ?_ ?_)
          fun t ht j hj => ht.1 j (by simp) hj
        · intro j it it' z _ hj e _ rest
          have hj : j.val < 256 := hj
          simp only [tags.correlation_loop0_loop0.body, e, bind_tc_ok]
          step as ⟨x0, f0⟩
          step as ⟨x1, f1⟩
          step as ⟨x2, f2⟩
          step as ⟨y, fy⟩
          step as ⟨x3, f3⟩
          step as ⟨x4, f4⟩
          step as ⟨x5, f5⟩
          step as ⟨x6, f6⟩
          step as ⟨z', fz⟩
          rw [bang, rest _ (.inr le_rfl)] at f0
          rw [bang] at f1 fy f3
          rw [fy] at f3
          have b0 : x0.val ≤ b.val * 2 ^ 46 := f0 ▸ (hI ⟨_, hj⟩).1
          have b1 : x1.val < 2 ^ 23 := lt_trans (f1 ▸ r1 _ hj) (by norm_num [q])
          have b3 : x3.val < 2 ^ 23 := lt_trans (f3 ▸ (hp _ hb).1 _ hj) (by norm_num [q])
          have b5 : x1.val * x3.val < 2 ^ 46 := lt_of_lt_of_eq (Nat.mul_lt_mul'' b1 b3) (by norm_num)
          refine ⟨x6, ?_, by rw [fz]⟩
          rw [f6, core.num.U64.wrapping_add_val_eq, f5, core.num.U64.wrapping_mul_val_eq, f2, f4, U32.cast_U64_val_eq,
            U32.cast_U64_val_eq, Mldsa.size64, Nat.mod_eq_of_lt (a := x1.val * x3.val) (by omega), Nat.mod_eq_of_lt (by omega),
            ← f0, ← f1, ← f3]
        · intro it it' z e
          simp [tags.correlation_loop0_loop0.body, e]
      step with inner as ⟨t, ht⟩
      step
      refine ⟨_, rfl, fun j => ?_⟩
      have b1 : (a1.val[j.val]!).val < 2 ^ 23 := lt_trans (r1 _ j.2) (by norm_num [q])
      have b3 : ((piece.val[b.val]!).val[j.val]!).val < 2 ^ 23 := lt_trans ((hp _ hb).1 _ j.2) (by norm_num [q])
      have b5 := lt_of_lt_of_eq (Nat.mul_lt_mul'' b1 b3) (show 2 ^ 23 * 2 ^ 23 = 2 ^ 46 by norm_num)
      have := (hI j).1
      refine ⟨by rw [ht _ j.2]; omega, ?_⟩
      rw [ht _ j.2, Finset.sum_range_succ, ← (hI j).2, ← (hp _ hb).2, show Fips204.ntt (A b.val) = Mldsa.rq a1 from ea1.symm,
        rq_at, rq_at]
      push_cast; rfl
    · intro it it' s e h
      simp only [tags.correlation_loop0.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  step with blocks as ⟨n, en⟩
  subst en
  step with loop0 as ⟨s, hs⟩
  have loop1 (o : Mldsa.Poly) : tags.correlation_loop1 ⟨0#usize, 256#usize⟩ s o ⦃ t =>
      ∀ j < 256, (t.val[j]!).val = (s.val[j]!).val % q ⦄ := by
    unfold tags.correlation_loop1
    refine WP.spec_mono (fill_loop _ (fun j t => t.val = (s.val[j]!).val % q) _ _ o (by simp) (by simp) ?_ ?_)
      fun t ht j hj => ht.1 j (by simp) hj
    · intro j it it' z _ hj e _ _
      have hj : j.val < 256 := hj
      simp only [tags.correlation_loop1.body, e, bind_tc_ok]
      step as ⟨x0, f0⟩
      rw [bang] at f0
      have : x0.val ≤ 11 * 2 ^ 46 := f0 ▸ (hs ⟨_, hj⟩).1
      step with Mldsa.reduce_spec x0 (by omega) as ⟨x1, f1⟩
      step as ⟨z', fz⟩
      exact ⟨x1, by rw [f1, f0], by rw [fz]⟩
    · intro it it' z e
      simp [tags.correlation_loop1.body, e]
  step with loop1 as ⟨o, ho⟩
  step
  refine WP.spec_mono (Mldsa.intt_spec o fun j hj => ho j hj ▸ Nat.mod_lt _ (by decide)) fun p hp => ⟨hp.1, fun m => ?_⟩
  rw [← rq_at, hp.2]
  exact intt_sum A S _ (fun j => by rw [rq_at, ho _ j.2, ZMod.natCast_mod, (hs j).2]) m

theorem sum_flat {n : ℕ} (f : Fin (n * 256) → Fq) : ∑ i, f i = ∑ p, ∑ m, f (finProdFinEquiv (p, m)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
/-- One half of a row of χ on a shifted piece of the key, by products in the ring. -/
theorem half_row {n : ℕ} (a s : Vec n Fq) (w : Fq) (k : Fin 256) :
    ∑ i, a i * (w * scale (Pi.single k 1) s i) = (if k = 0 then 1 else -1) * ∑ p : Fin n,
      (Fips204.ringProduct (Vector.ofFn (adj fun m => a (finProdFinEquiv (p, m))))
        (Vector.ofFn fun m => w * s (finProdFinEquiv (p, m))))[-k] := by
  rw [sum_flat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← shift_dot]
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  have d : (finProdFinEquiv (p, m)).divNat = p := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (p, m))
  have e : (finProdFinEquiv (p, m)).modNat = m := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (p, m))
  rw [scale, d, e, ringMul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem add_wide (a b : U32) (ha : a.val ≤ q) (hb : b.val < q) :
    mldsa.ring.add a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val + b.val ⦄ := by
  unfold mldsa.ring.add
  step as ⟨i, hi⟩
  have : i.val = a.val + b.val := by
    rw [hi, core.num.U32.wrapping_add_val_eq, Mldsa.size32]; rw [Mldsa.q_val] at *; omega
  step with Mldsa.reduce_once_spec i (by omega) as ⟨r, hr⟩
  exact ⟨hr ▸ Nat.mod_lt _ (by decide), by rw [hr, ZMod.natCast_mod, this]; push_cast; rfl⟩

/-- Block b of the piece of the key, with its factor. -/
def blockOf (s1 s2 : List U32) (b : ℕ) : Fips204.Rq := if b < 5 then Vector.ofFn fun m => (8 : Fq) * (s1[256 * b + m.val]!).val
  else Vector.ofFn fun m => (-16 : Fq) * (s2[256 * (b - 5) + m.val]!).val
theorem row_eq (c : tags.Chi) (s1 s2 : Slice U32) {κ : BatchKey} {s : ModPair} (hc : IsChi c κ.1) (hs : IsPair s1.val s2.val s)
    (r : Fin 9) (k : Fin 256) : keyTags κ s k r = (if k = 0 then 1 else -1) * (∑ b ∈ Finset.range 11,
      (Fips204.ringProduct (Vector.ofFn (adj fun m => ((c.values.val[r.val * 2816 + 256 * b + m.val]!).val : Fq)))
        (blockOf s1.val s2.val b))[-k]) + κ.2 k r := by
  obtain ⟨l1, g1⟩ := below_iff.1 hs.1
  obtain ⟨l2, g2⟩ := below_iff.1 hs.2
  have h1 := half_row (κ.1 r).1 s.1 8 k
  have h2 := half_row (κ.1 r).2 s.2 (-16) k
  have : keyTags κ s k r = ∑ i, (κ.1 r).1 i * (8 * scale (Pi.single k 1) s.1 i) +
      ∑ i, (κ.1 r).2 i * (-16 * scale (Pi.single k 1) s.2 i) + κ.2 k r := by
    simp only [keyTags, applyChi, keyPart, Pi.add_apply, Pi.neg_apply, Pi.smul_apply (16 : ℕ), Pi.smul_apply (8 : ℕ)]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, neg_mul]
  rw [this, h1, h2, ← mul_add, show 11 = 5 + 6 from rfl, Finset.sum_range_add, Finset.sum_range, Finset.sum_range]
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) ?_ ?_)) rfl
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [blockOf, if_pos p.2]
    refine congrArg (·[-k]) (congrArg₂ _ ?_ ?_)
    · refine congrArg _ (congrArg _ (funext fun m => ?_))
      rw [← ZMod.natCast_zmod_val ((κ.1 r).1 _), ← hc.left, finProdFinEquiv_apply_val,
        show r.val * 2816 + (m.val + 256 * p.val) = r.val * 2816 + 256 * p.val + m.val by ring]
    · refine congrArg _ (funext fun m => ?_)
      rw [← ZMod.natCast_zmod_val (s.1 _), ← g1, finProdFinEquiv_apply_val, add_comm]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [blockOf, if_neg (show ¬ 5 + p.val < 5 by omega), Nat.add_sub_cancel_left]
    refine congrArg (·[-k]) (congrArg₂ _ ?_ ?_)
    · refine congrArg _ (congrArg _ (funext fun m => ?_))
      rw [← ZMod.natCast_zmod_val ((κ.1 r).2 _), ← hc.right, finProdFinEquiv_apply_val,
        show r.val * 2816 + 1280 + (m.val + 256 * p.val) = r.val * 2816 + 256 * (5 + p.val) + m.val by ring]
    · refine congrArg _ (funext fun m => ?_)
      rw [← ZMod.natCast_zmod_val (s.2 _), ← g2, finProdFinEquiv_apply_val, add_comm]

/-- The rows below r, and row r of the tags below i, hold T. -/
def RowsDone (T : Fin 256 → Tag) (r i : ℕ) (v : alloc.vec.Vec RustTag) : Prop := v.val.length = 256 ∧ ∀ (k : Fin 256) (r' : Fin 9),
  (r'.val < r ∨ r'.val = r ∧ k.val < i) → ((v.val[k.val]!).val[r'.val]!).val < q ∧
    ((((v.val[k.val]!).val[r'.val]!).val : ℕ) : Fq) = T k r'
theorem RowsDone.write {T : Fin 256 → Tag} (r k : Usize) (hr : r.val < 9) (hk : k.val < 256) (v w : alloc.vec.Vec RustTag) (x : U32)
    (h : RowsDone T r.val k.val v) (hw : w.val = v.val.set k.val ((v.val[k.val]!).set r x)) (bx : x.val < q)
    (ex : (x.val : Fq) = T ⟨_, hk⟩ ⟨_, hr⟩) : RowsDone T r.val (k.val + 1) w := by
  refine ⟨by rw [hw, List.length_set, h.1], fun k' r' h' => ?_⟩
  rw [hw, set_at _ _ _ _ (by rw [h.1]; exact hk)]
  split
  · rename_i ek
    obtain rfl : k' = ⟨_, hk⟩ := Fin.ext ek
    rw [set_bang _ _ _ _ hr]
    split
    · rename_i er
      obtain rfl : r' = ⟨_, hr⟩ := Fin.ext er
      exact ⟨bx, ex⟩
    · exact h.2 ⟨_, hk⟩ r' (by omega)
  · exact h.2 k' r' (by omega)

theorem key_rows (c : tags.Chi) (masks : Slice RustTag) (p2 : Blocks) (v0 : alloc.vec.Vec RustTag) (T M : Fin 256 → Tag)
    (P : ℕ → Fin 256 → Fq) (hm : IsTags masks.val M) (h0 : v0.val.length = 256)
    (corr : ∀ r : Usize, r.val < 9 →
      tags.correlation c r p2 ⦃ p => Mldsa.Red p ∧ ∀ m : Fin 256, ((p.val[m.val]!).val : Fq) = P r.val m ⦄)
    (row : ∀ (r : Fin 9) k, T k r = (if k = 0 then 1 else -1) * P r.val (-k) + M k r) :
    tags.key_tags_loop0 ⟨0#usize, params.TAG_ROWS⟩ c masks p2 v0 ⦃ v => RowsDone T 9 0 v ⦄ := by
  have hQ := Mldsa.Q_val
  have lm := hm.1
  unfold tags.key_tags_loop0
  rw [tag_rows]
  refine index_loop _ (fun r v => RowsDone T r 0 v) _ _ _ _ (by simp)
    ⟨h0, fun _ _ h => by simp at h⟩ ?_ ?_
  · intro r it it' v hr e hI
    have hr : r.val < 9 := hr
    have lv := hI.1
    simp only [tags.key_tags_loop0.body, e, bind_tc_ok]
    step with corr r hr as ⟨p, rp, ep⟩
    have mk (k : Fin 256) := tag_iff.1 (hm.2 k) ⟨_, hr⟩
    step as ⟨x0, f0⟩
    step as ⟨m0, fm⟩
    step as ⟨x1, f1⟩
    rw [bang] at f0 fm f1
    rw [fm] at f1
    step with Mldsa.add_spec x0 x1 (f0 ▸ rp _ (by simp)) (f1 ▸ (mk 0).1) as ⟨x2, b2, f2⟩
    step with vec_write v 0#usize (by rw [lv]; simp) as ⟨a, back, ea, eb⟩
    step as ⟨a2, ea2⟩
    have D1 : RowsDone T r.val 1 (back a2) := RowsDone.write r 0#usize hr (by simp) v _ x2 hI (by rw [eb, ea2, ea]; rfl) b2 (by
      rw [f2, f0, f1]
      exact Eq.trans (congrArg₂ (· + ·) ((ep 0).trans (one_mul _).symm) (mk 0).2) (row ⟨_, hr⟩ 0).symm)
    have inner : tags.key_tags_loop0_loop0 ⟨1#usize, tags.KEY_TAGS⟩ masks (back a2) r p ⦃ w => RowsDone T r.val 256 w ⦄ := by
      unfold tags.key_tags_loop0_loop0
      rw [tag_count]
      refine index_loop _ (fun k w => 1 ≤ k ∧ RowsDone T r.val k w) _ _ _ _ (by simp) ⟨le_rfl, D1⟩ ?_ ?_
      · rintro k it it' w hk e ⟨k1, hI⟩
        have hk : k.val < 256 := hk
        have lw := hI.1
        simp only [tags.key_tags_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨j, ej⟩
        step as ⟨y1, h1⟩
        rw [bang] at h1
        have c1 : y1.val < 8380417 := h1 ▸ rp _ (by omega)
        step as ⟨y2, h2⟩
        have h2 : y2.val = mldsa.ring.Q.val - y1.val := by
          rw [h2, core.num.U32.wrapping_sub_val_eq, Rust.Scalar.size_eq, hQ]; show (8380417 + (2 ^ 32 - y1.val)) % 2 ^ 32 = _; omega
        step as ⟨mm, hm'⟩
        step as ⟨y3, h3⟩
        rw [bang] at hm' h3
        rw [hm'] at h3
        step with add_wide y2 y3 (by rw [Mldsa.q_val]; omega) (h3 ▸ (mk ⟨_, hk⟩).1) as ⟨y4, b4, h4⟩
        step with vec_write w k (by omega) as ⟨a, back, ea, eb⟩
        step as ⟨a2, ea2⟩
        refine ⟨_, rfl, by omega, RowsDone.write r k hr hk w _ y4 hI (by rw [eb, ea2, ea]) b4 ?_⟩
        have ne : (⟨k.val, hk⟩ : Fin 256) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this; omega
        have nj : (-⟨k.val, hk⟩ : Fin 256).val = j.val := by rw [Fin.val_neg', Nat.mod_eq_of_lt (by simp; omega), ej]
        rw [row, if_neg ne, ← ep, nj, ← h1, h4, h3, (mk ⟨_, hk⟩).2, h2, hQ, Nat.cast_sub c1.le,
          show ((8380417 : ℕ) : Fq) = 0 from ZMod.natCast_self q]
        ring
      · rintro it it' w e h
        simp only [tags.key_tags_loop0_loop0.body, e, bind_tc_ok]
        exact (WP.spec_ok _).2 ⟨_, rfl, h.2⟩
    step with inner as ⟨w, hw⟩
    step
    exact ⟨_, rfl, hw.1, fun k r' h => hw.2 k r' (by have := k.2; omega)⟩
  · intro it it' v e h
    simp only [tags.key_tags_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem key_tags_spec (c : nunatak.tags.Chi) (masks : Slice RustTag) (s1 s2 : Slice U32) {κ : BatchKey}
    {s : ModPair} (hc : IsChi c κ.1) (hm : IsTags masks.val κ.2) (hs : IsPair s1.val s2.val s) :
    nunatak.tags.key_tags c masks s1 s2 ⦃ u => IsTags u.val (keyTags κ s) ⦄ := by
  obtain ⟨l1, g1⟩ := below_iff.1 hs.1
  obtain ⟨l2, g2⟩ := below_iff.1 hs.2
  have n1 : params.NONCE_LEN.val = 5 * 256 := by unfold params.NONCE_LEN; rfl
  have n2 : params.COMMIT_LEN.val = 6 * 256 := by unfold params.COMMIT_LEN; rfl
  have hQ := Mldsa.Q_val
  have lm := hm.1
  unfold tags.key_tags
  step as ⟨i, ei⟩
  step with transform_blocks s1 8#u32 _ 0#usize i (by decide) (by scalar_tac) (by omega)
    (fun j hj => lt_of_eq_of_lt (g1 ⟨j, by omega⟩) (ZMod.val_lt _)) as ⟨p1, _, q1⟩
  step as ⟨f, ef⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step with transform_blocks s2 f p1 i2 i3 (by rw [Mldsa.q_val]; omega) (by omega) (by omega)
    (fun j hj => lt_of_eq_of_lt (g2 ⟨j, by omega⟩) (ZMod.val_lt _)) as ⟨p2, k2, q2⟩
  have ef' : (f.val : Fq) = -16 := by rw [show f.val = 8380401 by omega]; decide +kernel
  have hp : ∀ b < 11, Mldsa.Red p2.val[b]! ∧ Mldsa.rq p2.val[b]! = Fips204.ntt (blockOf s1.val s2.val b) := fun b hb => by
    by_cases h : b < 5
    · have := q1 b (by omega)
      rw [Nat.zero_add, ← k2 b (by omega)] at this
      simp only [blockOf, if_pos h]
      exact this
    · have := q2 (b - 5) (by omega)
      rw [show i2.val + (b - 5) = b by omega, ef'] at this
      simp only [blockOf, if_neg h]
      exact this
  have hv : ∀ j < 25344, (c.values.val[j]!).val < q := fun j hj => by
    by_cases h : j % 2816 < 1280
    · have := hc.left ⟨j / 2816, by omega⟩ ⟨j % 2816, h⟩
      rw [show j / 2816 * 2816 + j % 2816 = j by omega] at this
      exact this ▸ ZMod.val_lt _
    · have := hc.right ⟨j / 2816, by omega⟩ ⟨j % 2816 - 1280, by omega⟩
      rw [show j / 2816 * 2816 + 1280 + (j % 2816 - 1280) = j by omega] at this
      exact this ▸ ZMod.val_lt _
  step as ⟨v0, ev0⟩
  · obtain ⟨b, hb, e⟩ := WP.spec_imp_exists
      (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 9#usize 0#u32) fun _ _ => rfl)
    exact e ▸ hb
  step with key_rows c masks p2 v0 (keyTags κ s) κ.2 (fun r m => ∑ b ∈ Finset.range 11,
      (Fips204.ringProduct (Vector.ofFn (adj fun m => ((c.values.val[r * 2816 + 256 * b + m.val]!).val : Fq)))
        (blockOf s1.val s2.val b))[m]) hm (by rw [ev0, List.length_replicate, tag_count]; rfl)
    (fun r hr => correlation_spec c r p2 _ hr hc.length hv hp) (row_eq c s1 s2 hc hs) as ⟨v, hv'⟩
  step
  exact ⟨hv'.1, fun k => tag_iff.2 fun r => hv'.2 k r (.inl r.2)⟩

theorem tags : Tags where
  apply c _ x x2 _ hc hx := apply_spec c x x2 hc hx
  keyTags c masks s1 s2 _ _ hc hm hs := key_tags_spec c masks s1 s2 hc hm hs
  combine p _ u _ hp hu := combine_spec p u hp hu
  plus a b _ _ ha hb := plus_spec a b ha hb
  same := same_spec
  encode a _ out ha h := encode_spec a out ha (by scalar_tac)
  decode := decode_spec
  fieldBytes := field_bytes_spec
  fieldFrom := field_from_spec
  fieldMac := field_mac_spec
  etaTag d b e _ he := eta_tag_spec d b e he
  etaMatches d b e y _ he := eta_matches_spec d b e y he

end Refine.Nunatak
