-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegPoint
import Refine.Flat203.Proof.Math.Listed
import Refine.Flat203.Proof.Math.Coset
import Rust.FlatVerifyRegistered.Funs.RegisteredEncodePlain
/-! # The values of the columns on a coset -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Rust Refine.Flat aggregate_flat_verify_registered
open Refine.Flat203.Reg (valueAt modOf)
open Refine.Flat203.Coset (Splits Evals)

/-- The table holds 276 lists of len numbers. -/
def Lists (v : List (alloc.vec.Vec U64)) (len : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  v.map (·.val.map (·.val)) = (List.range 276).map fun a => (List.range len).map (f a)

/-- The word is the least residue of y. -/
def IsRes (N : ℕ) (x : U64) (y : ZMod N) : Prop := x.val = y.val
/-- The base of the points modulo N, and the points of coset k. -/
def baseOf (N : ℕ) : ZMod N := ((if N = 8380417 then 10 else 3 : ℕ) : ZMod N)
@[inherit_doc baseOf]
def onCoset (N k y : ℕ) : ZMod N := Flat203.Coset.point (baseOf N) ((N - 1) / 8192) (8192 * k + y)

theorem COSET_spec : registered.encode.plain.COSET ⦃ r => r.val = 8192 ⦄ := by
  unfold registered.encode.plain.COSET
  exact spec_mono (shl_one _ (by rw [LOG_COSET_val]; omega)) fun r h => by rw [h, LOG_COSET_val]; rfl
theorem coset_shl (x k : Usize) (hk : k.val ≤ 31) (h : x.val * 2 ^ k.val < 2 ^ 32) :
    (x <<< k : Result Usize) ⦃ r => r.val = x.val * 2 ^ k.val ⦄ := by
  have hb : k.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨r, hr, _⟩
  rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *] <;> omega

variable {M : U64} {N : ℕ} [NeZero N] (hM : IsModulus M) (hN : M.val = N) {f col pt : ℕ → ZMod N} {x y z : ZMod N} {len : ℕ}
omit [NeZero N] in
theorem res_cast {u : U64} {n : ℕ} (h : u.val = n % N) : IsRes N u (n : ZMod N) := h.trans (ZMod.val_natCast _ _).symm
theorem IsRes.lt {u : U64} (h : IsRes N u x) : u.val < N := h ▸ ZMod.val_lt x
theorem IsRes.cast {u : U64} (h : IsRes N u x) : (u.val : ZMod N) = x := by rw [h, ZMod.natCast_zmod_val]
include hM hN

theorem mul_res {u v : U64} (hu : IsRes N u x) (hv : IsRes N v y) : registered.encode.mul M u v ⦃ r => IsRes N r (x * y) ⦄ :=
  spec_mono (encode_mul_spec hM u v (hN ▸ hu.lt) (hN ▸ hv.lt)) fun r h => by
    rw [← hu.cast, ← hv.cast, ← Nat.cast_mul]; exact res_cast (hN ▸ h)
theorem pow_res {u : U64} (hu : IsRes N u x) (k : U64) : registered.encode.pow M u k ⦃ r => IsRes N r (x ^ k.val) ⦄ :=
  spec_mono (encode_pow_spec hM u k (hN ▸ hu.lt)) fun r h => by rw [← hu.cast, ← Nat.cast_pow]; exact res_cast (hN ▸ h)
theorem point_res (u : U32) {k j : ℕ} (hu : u.val = 8192 * k + j) :
    registered.encode.point M u ⦃ r => IsRes N r (onCoset N k j) ⦄ :=
  spec_mono (point_spec hM u) fun r h => by
    rw [onCoset, Flat203.Coset.point, baseOf, ← hu, ← Nat.cast_pow]; exact res_cast (hN ▸ h)
theorem add_res {u : U64} (hu : IsRes N u x) (v : U64) (hv : v.val ≤ N) :
    registered.encode.plain.add M u v ⦃ r => IsRes N r (x + v.val) ⦄ := by
  have h1 := hu.lt
  have h2 : N ≤ 2199021936641 := by rcases hM with h | h <;> omega
  unfold registered.encode.plain.add
  step as ⟨s, hs⟩
  rw [← hu.cast, ← Nat.cast_add]
  split
  · have : s.val < M.val := by scalar_tac
    exact (spec_ok _).2 (res_cast (by rw [hs, Nat.mod_eq_of_lt (by omega)]))
  · have : ¬ s.val < M.val := by scalar_tac
    step as ⟨r, hr⟩
    exact res_cast (by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)

theorem coset_split_spec (a : Slice U64) (first m : Usize) {s : U64} (ha : Pt (IsRes N) a.val 8192 f)
    (h : first.val + 2 * m.val ≤ 8192) (hs : IsRes N s z) : registered.encode.plain.split M a first m s ⦃ r =>
      Pt (IsRes N) r.val 8192 (Flat203.Coset.block first.val m.val (first.val + m.val) z f) ⦄ := by
  have := usize_big
  unfold registered.encode.plain.split registered.encode.plain.split_loop
  step as ⟨e, he⟩
  refine index_loop _ (fun k (w : Slice U64) => first.val ≤ k ∧ Pt (IsRes N) w.val 8192 (Flat203.Coset.block first.val m.val k z f))
    _ _ _ _ (by omega) ⟨le_rfl, ha.congr fun i _ => by rw [Flat203.Coset.block, if_neg (by omega), if_neg (by omega)]⟩ ?_ ?_
  · rintro i it it' w hi n ⟨h1, hw⟩
    have l : w.val.length = 8192 := hw.1
    simp only [registered.encode.plain.split_loop.body, n, bind_tc_ok]
    step as ⟨lo, hlo⟩
    step as ⟨j, hj⟩
    step as ⟨up, hup⟩
    have e1 : IsRes N lo (f i.val) := by
      have := hw.get (i := i.val) (by omega)
      rwa [Flat203.Coset.block, if_neg (by omega), if_neg (by omega), ← hlo] at this
    have e2 : IsRes N up (f (i.val + m.val)) := by
      have := hw.get (i := j.val) (by omega)
      rwa [Flat203.Coset.block, if_neg (by omega), if_neg (by omega), ← hup, hj] at this
    step with mul_res hM hN e2 hs as ⟨hi', e3⟩
    have l3 := e3.lt
    step with add_res hM hN e1 hi' l3.le as ⟨u, e4⟩
    step as ⟨w1, hw1⟩
    step as ⟨d, hd⟩
    step with add_res hM hN e1 d (by omega) as ⟨v, e5⟩
    step as ⟨j', hj'⟩
    have l1 : w1.val.length = 8192 := by simp [hw1, l]
    step as ⟨w2, hw2⟩
    have e6 : (d.val : ZMod N) = -(f (i.val + m.val) * z) := by
      rw [hd, hN, Nat.cast_sub l3.le, ZMod.natCast_self, e3.cast, zero_sub]
    rw [e3.cast] at e4
    rw [e6] at e5
    refine ⟨_, rfl, by omega, ?_⟩
    have e7 : w2.val = (w.val.set i.val u).set (i.val + m.val) v := by simp [hw2, hw1, hj']
    rw [e7]
    refine ((hw.set e4).set e5).congr fun t _ => ?_
    simp only [Function.update_apply, Flat203.Coset.block]
    split_ifs <;> first | omega | rfl | (subst t; simp [sub_eq_add_neg])
  · rintro it it' w n ⟨-, hw⟩
    simp only [registered.encode.plain.split_loop.body, n, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, he ▸ hw⟩

theorem coset_layer_spec (a : Slice U64) (b : Usize) (hb : b.val < 13) (fs : Slice U64) {s : ℕ → ZMod N}
    (ha : Pt (IsRes N) a.val 8192 f) (hs : Pt (IsRes N) fs.val (2 ^ (12 - b.val)) s) :
    registered.encode.plain.layer M a b fs ⦃ r => Pt (IsRes N) r.val 8192 (Flat203.Coset.layer b.val s f) ⦄ := by
  have all : 2 ^ (12 - b.val) * 2 ^ (b.val + 1) = 8192 := by rw [← pow_add, show 12 - b.val + (b.val + 1) = 13 by omega]; rfl
  have l : fs.val.length = 2 ^ (12 - b.val) := hs.1
  unfold registered.encode.plain.layer registered.encode.plain.layer_loop
  refine index_loop _ (fun k (w : Slice U64) =>
    Pt (IsRes N) w.val 8192 fun i => if i < k * 2 ^ (b.val + 1) then Flat203.Coset.layer b.val s f i else f i)
    _ _ _ _ (by simp) (ha.congr fun i _ => by simp) ?_ ?_
  · intro j it it' w hj n hw
    have hj' : j.val < 2 ^ (12 - b.val) := by simpa [l] using hj
    have le : (j.val + 1) * 2 ^ (b.val + 1) ≤ 8192 := all ▸ Nat.mul_le_mul_right _ hj'
    have two : 2 ^ (b.val + 1) = 2 * 2 ^ b.val := by ring
    rw [add_one_mul] at le
    simp only [registered.encode.plain.layer_loop.body, n, bind_tc_ok]
    step as ⟨i, hi⟩
    step with coset_shl j i (by omega) (by rw [hi]; omega) as ⟨first, h1⟩
    step with shl_one b (by omega) as ⟨m, h2⟩
    step as ⟨u, hu⟩
    have e : IsRes N u (s j.val) := hu ▸ hs.get (by omega)
    rw [hi] at h1
    step with coset_split_spec hM hN w first m hw (by omega) e as ⟨r, hr⟩
    refine ⟨_, rfl, hr.congr fun t _ => ?_⟩
    rw [h1, h2, Flat203.Coset.layer_step]
  · intro it it' w n hw
    simp only [registered.encode.plain.layer_loop.body, n, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, hw.congr fun t ht => if_pos ?_⟩
    simpa [l, all] using ht

theorem fold_in_spec (a c : Slice U64) (first : Usize) {s : U64} (ha : Pt (IsRes N) a.val 8192 f)
    (hc : Pt (IsRes N) c.val len col) (h : first.val ≤ 2 ^ 21) (hs : IsRes N s z) :
    registered.encode.plain.fold_in M a c first s ⦃ r =>
      Pt (IsRes N) r.val 8192 fun i => f i * z + if first.val + i < len then col (first.val + i) else 0 ⦄ := by
  have := usize_big
  have lc : c.val.length = len := hc.1
  unfold registered.encode.plain.fold_in registered.encode.plain.fold_in_loop
  step with COSET_spec as ⟨e, he⟩
  refine index_loop _ (fun k (w : Slice U64) => Pt (IsRes N) w.val 8192 fun i =>
    if i < k then f i * z + (if first.val + i < len then col (first.val + i) else 0) else f i)
    _ _ _ _ (by simp) (ha.congr fun i _ => by simp) ?_ ?_
  · intro i it it' w hi n hw
    have l : w.val.length = 8192 := hw.1
    simp only [registered.encode.plain.fold_in_loop.body, n, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (Pₘ := fun v => IsRes N v (if first.val + i.val < len then col (first.val + i.val) else 0)) ?_ fun v hv => ?_
    · split
      · have : j.val < c.val.length := by scalar_tac
        step as ⟨j', hj'⟩
        step as ⟨v, hv⟩
        rw [if_pos (by omega), hv, ← hj']
        exact hc.get (by omega)
      · have : ¬ j.val < c.val.length := by scalar_tac
        rw [if_neg (by omega)]
        exact (spec_ok _).2 ZMod.val_zero.symm
    step as ⟨u, hu⟩
    have e1 : IsRes N u (f i.val) := by
      have := hw.get (i := i.val) (by omega)
      rwa [if_neg (by omega), ← hu] at this
    step with mul_res hM hN e1 hs as ⟨t, e2⟩
    step with add_res hM hN e2 v hv.lt.le as ⟨t', e3⟩
    step as ⟨w1, hw1⟩
    rw [hv.cast] at e3
    refine ⟨_, rfl, ?_⟩
    have e7 : w1.val = w.val.set i.val t' := by simp [hw1]
    rw [e7]
    refine (hw.set e3).congr fun t _ => ?_
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl | (subst t; simp [*])
  · intro it it' w n hw
    simp only [registered.encode.plain.fold_in_loop.body, n, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hw.congr fun t ht => if_pos (by omega)⟩

theorem coset_folded_spec (c : Slice U64) {s : U64} (hc : Pt (IsRes N) c.val len col) (hl : len ≤ 2 ^ 20) (hs : IsRes N s z) :
    registered.encode.plain.folded M c s ⦃ r => ∃ n, len ≤ 8192 * n ∧
      Pt (IsRes N) r.val 8192 (Flat203.Coset.folded (fun i => if i < len then col i else 0) z n n) ⦄ := by
  have := usize_big
  have lc : c.val.length = len := hc.1
  unfold registered.encode.plain.folded registered.encode.plain.folded_loop
  step with COSET_spec as ⟨e, he⟩
  step as ⟨a, ha⟩
  step with COSET_spec as ⟨e', he'⟩
  step as ⟨n, hn⟩
  have hn' : n.val = (len + 8191) / 8192 := by rw [hn, he', ← lc]; simp
  refine index_loop _ (fun k (w : alloc.vec.Vec U64) =>
    Pt (IsRes N) w.val 8192 (Flat203.Coset.folded (fun i => if i < len then col i else 0) z n.val k)) _ _ _ _ (by simp) ?_ ?_ ?_
  · have la : a.val.length = 8192 := by rw [ha, List.length_replicate, he]
    refine ⟨la, fun i hi => ?_⟩
    have : a.val[i]! ∈ List.replicate e.val 0#u64 := by rw [← ha, getElem!_pos a.val i (la ▸ hi)]; exact List.getElem_mem _
    rw [List.eq_of_mem_replicate this]
    exact ZMod.val_zero.symm
  · intro j it it' w hj m hw
    simp only [registered.encode.plain.folded_loop.body, m, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with COSET_spec as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have e3 : i3.val = 8192 * (n.val - 1 - j.val) := by rw [hi3, hi2, hi1, hi]
    step with fold_in_spec hM hN _ c i3 hw hc (by omega) hs as ⟨r, hr⟩
    refine ⟨_, rfl, hr.congr fun t _ => ?_⟩
    rw [Flat203.Coset.folded_succ _ hj, e3]
  · intro it it' w m hw
    simp only [registered.encode.plain.folded_loop.body, m, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, n.val, by omega, hw⟩

omit hM hN in
/-- The factors of the 13 layers for the points pt. -/
def FactorsIs (fs : List (alloc.vec.Vec U64)) (c : ℕ) (pt : ℕ → ZMod N) : Prop :=
  fs.length = c ∧ ∀ b (h : b < fs.length), Pt (IsRes N) fs[b].val (2 ^ (12 - b)) fun j => pt (j * 2 ^ (b + 1)) ^ 2 ^ b

theorem coset_one_spec (c : Slice U64) {s : U64} (fs : Slice (alloc.vec.Vec U64)) (hc : Pt (IsRes N) c.val len col)
    (hl : len ≤ 2 ^ 20) (hs : IsRes N s z) (hz : ∀ j < 8192, pt j ^ 8192 = z) (hp : Splits pt) (hf : FactorsIs fs.val 13 pt) :
    registered.encode.plain.values M c s fs ⦃ r => Pt (IsRes N) r.val 8192 fun j => ∑ i ∈ range len, col i * pt j ^ i ⦄ := by
  have c13 := LOG_COSET_val
  have lf : fs.val.length = 13 := hf.1
  unfold registered.encode.plain.values registered.encode.plain.values_loop
  step with coset_folded_spec hM hN c hc hl hs as ⟨a, n, hn, ha⟩
  refine index_loop _ (fun k (w : alloc.vec.Vec U64) => ∃ g, Pt (IsRes N) w.val 8192 g ∧
    Evals pt (13 - k) g fun j => ∑ i ∈ range len, col i * pt j ^ i) _ _ _ _ (by simp) ⟨_, ha, Flat203.Coset.evals_folded hz hn⟩ ?_ ?_
  · rintro j it it' w hj m ⟨g, hw, hg⟩
    simp only [registered.encode.plain.values_loop.body, m, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    step as ⟨v, hv⟩
    have e := hf.2 b.val (by omega)
    rw [← hv, ← deref_val] at e
    step with coset_layer_spec hM hN _ b (by omega) _ hw e as ⟨r, hr⟩
    rw [show 13 - j.val = b.val + 1 by omega] at hg
    exact ⟨_, rfl, _, hr, (show b.val = 13 - (j.val + 1) by omega) ▸ hg.layer hp (by omega)⟩
  · rintro it it' w m ⟨g, hw, hg⟩
    simp only [registered.encode.plain.values_loop.body, m, bind_tc_ok, spec_ok]
    rw [c13] at hg
    exact ⟨_, rfl, hw.congr fun t ht => hg.zero ht⟩

theorem layer_factors_spec (k b : Usize) (hk : k.val < 1024) (hb : b.val < 13) :
    registered.encode.plain.layer_factors M k b ⦃ r =>
      Pt (IsRes N) r.val (2 ^ (12 - b.val)) fun j => onCoset N k.val (j * 2 ^ (b.val + 1)) ^ 2 ^ b.val ⦄ := by
  have := usize_big
  have all : 2 ^ (12 - b.val) * 2 ^ (b.val + 1) = 8192 := by rw [← pow_add, show 12 - b.val + (b.val + 1) = 13 by omega]; rfl
  have bits : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  unfold registered.encode.plain.layer_factors registered.encode.plain.layer_factors_loop
  step as ⟨i, hi⟩
  step with COSET_spec as ⟨e, he⟩
  step as ⟨n, hn⟩
  have hn' : n.val = 2 ^ (12 - b.val) := by
    rw [hn, he, hi, Nat.shiftRight_eq_div_pow, ← all, Nat.mul_div_cancel _ (by positivity)]
  refine index_loop _ (fun t (w : alloc.vec.Vec U64) =>
    Pt (IsRes N) w.val t fun j => onCoset N k.val (j * 2 ^ (b.val + 1)) ^ 2 ^ b.val) _ _ _ _ (by simp) Pt.nil ?_ ?_
  · intro j it it' w hj m hw
    have le : (j.val + 1) * 2 ^ (b.val + 1) ≤ 8192 := all ▸ Nat.mul_le_mul_right _ (hn' ▸ hj)
    have pos : 0 < 2 ^ (b.val + 1) := by positivity
    have lj : j.val < 8192 := by nlinarith
    have lw : w.val.length = j.val := hw.1
    have lb : 2 ^ b.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) hb.le
    rw [add_one_mul] at le
    simp only [registered.encode.plain.layer_factors_loop.body, m, bind_tc_ok]
    step with COSET_spec as ⟨c, hc⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with coset_shl j i2 (by omega) (by rw [h2]; omega) as ⟨i3, h3⟩
    rw [h2] at h3
    rw [hc] at h1
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    have e5 : i5.val = 8192 * k.val + j.val * 2 ^ (b.val + 1) := by
      rw [h5, UScalar.cast_val_eq, h4, h1, h3]; exact Nat.mod_eq_of_lt (by simp; omega)
    step with point_res hM hN i5 e5 as ⟨u, hu⟩
    step as ⟨i7, h7⟩
    have e7 : i7.val = 2 ^ b.val := by
      rw [h7, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
      exact (Nat.mod_eq_of_lt (by simp; omega)).trans (by simp)
    step with pow_res hM hN hu i7 as ⟨v, hv⟩
    step as ⟨w1, hw1⟩
    rw [e7] at hv
    refine ⟨_, rfl, hw1 ▸ (hw.push hv).congr fun t _ => ?_⟩
    rw [Function.update_apply]
    split
    · subst t; rfl
    · rfl
  · intro it it' w m hw
    simp only [registered.encode.plain.layer_factors_loop.body, m, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hn' ▸ hw⟩

theorem factors_spec (k : Usize) (hk : k.val < 1024) :
    registered.encode.plain.factors M k ⦃ r => FactorsIs r.val 13 (onCoset N k.val) ⦄ := by
  have := usize_big
  have c13 := LOG_COSET_val
  unfold registered.encode.plain.factors registered.encode.plain.factors_loop
  refine index_loop _ (fun t (w : alloc.vec.Vec (alloc.vec.Vec U64)) => FactorsIs w.val t (onCoset N k.val)) _ _ _ _ (by simp)
    ⟨rfl, fun b h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro b it it' w hb m hw
    have lw : w.val.length = b.val := hw.1
    simp only [registered.encode.plain.factors_loop.body, m, bind_tc_ok]
    step with layer_factors_spec hM hN k b hk (by omega) as ⟨v, hv⟩
    step as ⟨w1, hw1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw1]
    refine ⟨by simp [lw], fun t ht => ?_⟩
    by_cases c : t < w.val.length
    · rw [List.getElem_append_left c]; exact hw.2 t c
    · obtain rfl : t = b.val := by simp at ht; omega
      rw [List.getElem_append_right (by omega)]
      simpa [lw] using hv
  · intro it it' w m hw
    simp only [registered.encode.plain.factors_loop.body, m, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, c13 ▸ hw⟩

theorem push_values_spec (out : alloc.vec.Vec (alloc.vec.Vec U64)) (c : registered.columns.plain.Columns) (first last k : Usize)
    {cols g : ℕ → ℕ → ℕ} (hc : Lists c.values.val len cols) (hl : len ≤ 2 ^ 20) (h1 : first.val ≤ last.val) (h2 : last.val ≤ 276)
    (hk : k.val < 1024) (root : (baseOf N ^ ((N - 1) / 8192)) ^ 4096 = -1)
    (hb : ∀ a, first.val ≤ a → a < last.val → (∀ i, cols a i < N) ∧
      ∀ j < 8192, g a j = (∑ i ∈ range len, (cols a i : ZMod N) * onCoset N k.val j ^ i).val)
    (ho : out.val.map (·.val.map (·.val)) = (List.range first.val).map fun a => (List.range 8192).map (g a)) :
    registered.encode.plain.push_values M out c first last k ⦃ r =>
      r.val.map (·.val.map (·.val)) = (List.range last.val).map fun a => (List.range 8192).map (g a) ⦄ := by
  have := usize_big
  have lc : c.values.val.length = 276 := by simpa using congrArg List.length hc
  unfold registered.encode.plain.push_values registered.encode.plain.push_values_loop
  step with COSET_spec as ⟨e, he⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e3 : i2.val = 8192 * k.val + 0 := by rw [e2, UScalar.cast_val_eq, e1, he]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with point_res hM hN i2 e3 as ⟨u, hu⟩
  step with COSET_spec as ⟨e', he'⟩
  step as ⟨i5, e5⟩
  step with pow_res hM hN hu i5 as ⟨s, hs⟩
  rw [e5, usize_cast_u64, he'] at hs
  step with factors_spec hM hN k hk as ⟨fs, hf⟩
  refine index_loop _ (fun t (w : alloc.vec.Vec (alloc.vec.Vec U64)) => first.val ≤ t ∧
    w.val.map (·.val.map (·.val)) = (List.range t).map fun a => (List.range 8192).map (g a)) _ _ _ _ h1 ⟨le_rfl, ho⟩ ?_ ?_
  · rintro a it it' w ha m ⟨h3, hw⟩
    have lw : w.val.length = a.val := by simpa using congrArg List.length hw
    obtain ⟨b1, b2⟩ := hb a.val h3 ha
    simp only [registered.encode.plain.push_values_loop.body, m, bind_tc_ok, registered.columns.plain.Columns.column, bind_assoc_eq]
    step as ⟨v, hv⟩
    have ev : v.val.map (·.val) = (List.range len).map (cols a.val) := by
      have := congrArg (·[a.val]?) hc
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show a.val < c.values.val.length by omega),
        List.getElem?_range (show a.val < 276 by omega), Option.map_some, Option.some.injEq] at this
      rw [hv]; exact this
    have lv : v.val.length = len := by simpa using congrArg List.length ev
    have pv : Pt (IsRes N) (alloc.vec.Vec.deref v).val len fun i => (cols a.val i : ZMod N) := by
      rw [deref_val]
      refine ⟨lv, fun i hi => res_cast ?_⟩
      have := congrArg (·[i]?) ev
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < v.val.length by omega), List.getElem?_range hi,
        Option.map_some, Option.some.injEq] at this
      rw [getElem!_pos v.val i (by omega), this, Nat.mod_eq_of_lt (b1 i)]
    step with coset_one_spec hM hN _ (alloc.vec.Vec.deref fs) pv hl hs (fun j hj => Flat203.Coset.point_full root k.val hj)
      (Flat203.Coset.splits root k.val) (by rwa [deref_val]) as ⟨r, hr⟩
    step as ⟨w1, hw1⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hw1, List.map_append, hw, List.range_succ (n := a.val), List.map_append]
    have er : r.val.map (·.val) = (List.range 8192).map (g a.val) :=
      List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hr.1]) fun j j1 j2 => by
        have hj : j < 8192 := by rwa [List.length_map, List.length_range] at j2
        rw [List.getElem_map, List.getElem_map, List.getElem_range, b2 j hj]
        exact hr.get _
    rw [List.map_singleton, List.map_singleton, er]
  · rintro it it' w m ⟨-, hw⟩
    simp only [registered.encode.plain.push_values_loop.body, m, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hw⟩

omit hM hN in
theorem onCoset_q (k j : ℕ) : onCoset 8380417 k j = Aggregate.Registered.pointQ (8192 * k + j) := by
  rw [onCoset, Flat203.Coset.point, Aggregate.Registered.pointQ, turned_mod, mul_comm 1023]; rfl
omit hM hN in
theorem onCoset_p (k j : ℕ) : onCoset Aggregate.Flat.p k j = Aggregate.Registered.pointP (8192 * k + j) := by
  rw [onCoset, Flat203.Coset.point, Aggregate.Registered.pointP, turned_mod]; rfl

omit hM hN in
theorem coset_values_spec (c : registered.columns.plain.Columns) {len : ℕ} {col : ℕ → ℕ → ℕ} (hc : Lists c.values.val len col)
    (hl : len ≤ 2 ^ 20) (hb : ∀ a z, col a z < modOf a) (k : Usize) (hk : k.val < 1024) :
    registered.encode.plain.coset_values c k ⦃ v => Lists v.val 8192 fun a y => valueAt len col a (8192 * k.val + y) ⦄ := by
  have c1 : registered.COSETS.val = 1023 := by simp [registered.COSETS]
  have c2 : registered.RING_COLUMNS.val = 148 := by simp [registered.RING_COLUMNS]
  have c3 : registered.COLUMNS ⦃ r => r.val = 276 ⦄ := by
    have : registered.DIGEST_COLUMNS.val = 128 := by simp [registered.DIGEST_COLUMNS]
    unfold registered.COLUMNS
    step as ⟨r, hr⟩
    omega
  unfold registered.encode.plain.coset_values
  split
  · have : 1023 ≤ k.val := by scalar_tac
    step with COSET_spec as ⟨e, he⟩
    step as ⟨v, hv⟩
    step with c3 as ⟨n, hn⟩
    have clone : alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok v := by
      obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) fun _ _ => rfl)
      simp only [alloc.vec.CloneVec.clone, e, ← h, bind_tc_ok]
    refine spec_mono (alloc.vec.from_elem_spec _ v n clone) fun r hr => ?_
    rw [Lists, hr.1, hn, List.map_replicate, hv, he, List.map_replicate]
    refine (List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_range], fun l hl => ?_⟩).symm
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_range], fun x hx => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact if_neg (by omega)
  · have : k.val < 1023 := by scalar_tac
    haveI : NeZero Aggregate.Flat.p := ⟨by decide⟩
    step with push_values_spec (M := 8380417#u64) (N := 8380417) (.inl rfl) rfl (alloc.vec.Vec.new _) c 0#usize registered.RING_COLUMNS k
      (g := fun a y => valueAt len col a (8192 * k.val + y)) hc hl (by simp) (by omega) hk Flat203.Coset.root_q (fun a _ ha =>
        ⟨fun i => by have := hb a i; rwa [modOf, if_pos (c2 ▸ ha)] at this, fun j hj => by
          simp only [valueAt, onCoset_q]; rw [if_pos (by omega), if_pos (c2 ▸ ha)]⟩) rfl as ⟨o, ho⟩
    step with c3 as ⟨n, hn⟩
    refine spec_mono (push_values_spec (M := 2199021936641#u64) (N := Aggregate.Flat.p) (.inr rfl) p_eq.symm o c _ n k
      (g := fun a y => valueAt len col a (8192 * k.val + y)) hc hl (by omega) (by omega) hk Flat203.Coset.root_p (fun a ha _ =>
        ⟨fun i => by have := hb a i; rwa [modOf, if_neg (by omega)] at this, fun j hj => by
          simp only [valueAt, onCoset_p]; rw [if_pos (by omega), if_neg (by omega)]⟩) ho) fun r hr => ?_
    rwa [hn] at hr

end Refine.FlatRegistered.Code
