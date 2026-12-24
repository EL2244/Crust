import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Proof.Keys.Write
/-! # The draws of a split, and Horner's rule -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

namespace Points
theorem many_split {t : Tape} : ∀ (a b i : ℕ) {l j}, manyBelowQ t (a + b) i = some (l, j) →
    ∃ k, manyBelowQ t a i = some (l.take a, k) ∧ manyBelowQ t b k = some (l.drop a, j)
  | 0, b, i, l, j, h => ⟨i, rfl, by simpa using h⟩
  | a + 1, b, i, l, j, h => by
    rw [show a + 1 + b = a + b + 1 by omega, manyBelowQ] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨l', j'⟩, hy, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨k, h1, h2⟩ := many_split a b x.2 hy
    exact ⟨k, by rw [manyBelowQ, hx, Option.bind_some, h1]; rfl, h2⟩
theorem vec_returns {Z : Type} (inst : zeroize.Zeroize Z) (h : ∀ x, ∃ y, inst.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    ∃ w, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v = ok w := by
  obtain ⟨m, hm⟩ := Refine.Mldsa.each_returns inst.zeroize h v.val
  exact ⟨alloc.vec.Vec.new Z, by simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]⟩
theorem wipe {Z : Type} (inst : zeroize.Zeroize Z) (h : ∀ x, ∃ y, inst.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ _ => True ⦄ := by
  obtain ⟨w, hw⟩ := vec_returns inst h v
  rw [hw]; exact (spec_ok _).2 trivial
theorem k_returns (x : seed_engine.k.K) : ∃ y, (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes).zeroize x = ok y :=
  let ⟨y, e, _⟩ := spec_imp_exists defaultK_spec; ⟨y, e⟩
theorem f_returns (x : seed_engine.fq.F) : ∃ y, (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes).zeroize x = ok y := by
  show ∃ y, seed_engine.fq.F.Insts.CoreDefaultDefault.default = ok y
  unfold seed_engine.fq.F.Insts.CoreDefaultDefault.default
  simp [core.default.DefaultArray.default]
theorem clone_vec {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    (core.clone.CloneallocvecVec inst).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => hc x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem get_set {T : Type} [Inhabited T] (l : List T) (i a : ℕ) (x : T) (h : i < l.length) :
    (l.set i x)[a]! = if a = i then x else l[a]! := by
  split
  · rename_i e; subst e; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rename_i e; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem take_set {T : Type} (l : List T) (i : ℕ) (x : T) (h : i < l.length) : (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self h]; rfl

/-- The value after d steps of Horner's rule. -/
def steps {R : Type} [CommRing R] (c : ℕ → R) (x : R) : ℕ → R
  | 0 => 0
  | d + 1 => steps c x d * x + c d
theorem steps_eq {R : Type} [CommRing R] (c : ℕ → R) (x : R) (d : ℕ) : steps c x d * x = ∑ e ∈ Finset.range d, c e * x ^ (d - e) := by
  induction d with
  | zero => simp [steps]
  | succ d ih =>
    rw [steps, ih, Finset.sum_range_succ, add_mul, Finset.sum_mul, Nat.add_sub_cancel_left, pow_one]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [mul_assoc, ← pow_succ, show d - e + 1 = d + 1 - e by have := Finset.mem_range.1 he; omega]
theorem steps_all {R : Type} [CommRing R] (f : ℕ) (a : R) (c : ℕ → R) (x : R) :
    steps (fun d => if d < f then c d else a) x (f + 1) = valueAt f a c x := by
  rw [steps, steps_eq, if_neg (lt_irrefl f), valueAt, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun e he => by rw [if_pos (Finset.mem_range.1 he)]
end Points
open Keys Points

theorem draw_f_spec {t i l j} (s : mldsa.keccak.Stream) (out : Slice seed_engine.fq.F) (h : Gives s t i)
    (e : manyBelowQ t (11 * out.val.length) i = some (l, j)) :
    nunatak_cores.import.draw_f s out ⦃ s' r => r.val.length = out.val.length ∧ r.val.flatMap (nats ·.val) = l ∧ RedF r.val ∧ Gives s' t j ⦄ := by
  unfold nunatak_cores.import.draw_f nunatak_cores.import.draw_f_loop
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × Slice seed_engine.fq.F) => x.2.val.length = out.val.length ∧
    RedF (x.2.val.take k) ∧ ∃ j' l', Gives x.1 t j' ∧ manyBelowQ t (11 * (out.val.length - k)) j' = some (l', j) ∧
      l = (x.2.val.take k).flatMap (nats ·.val) ++ l') _ _ _ _ (by simp) ⟨rfl, by simp [RedF], i, l, h, by simpa using e, by simp⟩ ?_ ?_
  · rintro k it it' ⟨st, x⟩ hk e' ⟨h1, h2, j', l', h3, h4, h5⟩
    dsimp only at h1 h2 h3 h5
    have hk : k.val < out.val.length := by simpa using hk
    rw [show 11 * (out.val.length - k.val) = 11 + 11 * (out.val.length - (k.val + 1)) by omega] at h4
    obtain ⟨m, a1, a2⟩ := many_split _ _ _ h4
    simp only [nunatak_cores.import.draw_f_loop.body, e', bind_tc_ok]
    step with drawF_spec st h3 a1 as ⟨y, st', hy, hs⟩
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, by simp [hx', h1], ?_, m, _, hs, a2, ?_⟩
    · rw [hx', Slice.set_val_eq, take_set _ _ _ (by omega)]
      intro z hz
      rcases List.mem_append.1 hz with c | c
      · exact h2 z c
      · rw [List.mem_singleton.1 c]
        intro u hu
        exact (manyBelowQ_facts a1).2.1 _ (hy ▸ List.mem_map_of_mem hu)
    · rw [hx', Slice.set_val_eq, take_set _ _ _ (by omega), List.flatMap_append, List.flatMap_singleton, hy, List.append_assoc,
        List.take_append_drop, h5]
  · rintro it it' ⟨st, x⟩ e' ⟨h1, h2, j', l', h3, h4, h5⟩
    dsimp only at h1 h2 h3 h5
    simp only [nunatak_cores.import.draw_f_loop.body, e', bind_tc_ok]
    have hn : (Slice.len out).val = x.val.length := by simp [h1]
    rw [hn, List.take_length] at h2 h5
    rw [hn, h1, Nat.sub_self] at h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
    exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h5.symm, h2, h3⟩

theorem draw_k_spec {t i} (s : mldsa.keccak.Stream) (out : Slice seed_engine.k.K) (h : Gives s t i) :
    nunatak_cores.import.draw_k s out ⦃ s' r => elsK r.val = (List.range out.val.length).map (drawnK t i) ∧ Gives s' t (i + 32 * out.val.length) ⦄ := by
  unfold nunatak_cores.import.draw_k nunatak_cores.import.draw_k_loop
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × Slice seed_engine.k.K) => x.2.val.length = out.val.length ∧
    Gives x.1 t (i + 32 * k) ∧ elsK (x.2.val.take k) = (List.range k).map (drawnK t i)) _ _ _ _ (by simp) ⟨rfl, h, by simp [elsK]⟩ ?_ ?_
  · rintro k it it' ⟨st, x⟩ hk e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < out.val.length := by simpa using hk
    simp only [nunatak_cores.import.draw_k_loop.body, e', bind_tc_ok]
    step with drawK_spec st h2 as ⟨y, st', hy, hs⟩
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, by simp [hx', h1], hs, ?_⟩
    rw [hx', Slice.set_val_eq, take_set _ _ _ (by omega), List.range_succ, List.map_append, ← h3, elsK, List.map_append]
    simp [hy, drawnK, elsK]
  · rintro it it' ⟨st, x⟩ e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [nunatak_cores.import.draw_k_loop.body, e', bind_tc_ok]
    have hn : (Slice.len out).val = x.val.length := by simp [h1]
    rw [hn, List.take_length, h1] at h3
    rw [hn, h1] at h2
    exact (spec_ok _).2 ⟨_, rfl, h3, h2⟩

end Refine.NunatakCores.Proof
