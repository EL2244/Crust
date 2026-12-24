import Rust.NunatakStatelessKeygen.Funs.KeygenPublished
import Refine.StatelessKeygen.Proof.KeyFactors
import Refine.StatelessKeygen.Proof.Copies
import Refine.Stateless.Proof.KeysImport
import Refine.Stateless.Proof.Pieces
import Refine.Mldsa.Proof.Exact
import Refine.Nunatak.Proof.Gf
/-! # ρ, t and the public key -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

/-- The number that the first k limbs of 32 bits hold. -/
def limbs (a : List U64) (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, (a[j]!).val * (2 ^ 32) ^ j
theorem limbs_lt {a : List U64} {k : ℕ} (h : ∀ j < k, (a[j]!).val < 2 ^ 32) : limbs a k < (2 ^ 32) ^ k := by
  induction k with
  | zero => simp [limbs]
  | succ k ih =>
    have a1 := ih fun j hj => h j (by omega); have a2 := h k (by omega)
    rw [limbs, Finset.sum_range_succ, ← limbs, pow_succ (2 ^ 32) k]
    generalize ((2 : ℕ) ^ 32) ^ k = B at *
    have : ((a[k]!).val + 1) * B ≤ 2 ^ 32 * B := Nat.mul_le_mul_right _ a2
    rw [add_mul, one_mul, mul_comm (2 ^ 32)] at this
    omega
theorem limbs_le {a : List U64} {k : ℕ} (h : ∀ j < k, (a[j]!).val < 2 ^ 32) :
    le (4 * k) (limbs a k) = (List.range k).flatMap fun j => le 4 (a[j]!).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt := limbs_lt fun j hj => h j (Nat.lt_succ_of_lt hj)
    have p : 256 ^ (4 * k) = (2 ^ 32) ^ k := by rw [pow_mul]; norm_num
    rw [Nat.mul_succ, Nunatak.Gf.le_add, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← ih fun j hj => h j (by omega),
      limbs, Finset.sum_range_succ, ← limbs, ← Nunatak.Gf.le_mod, p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add]
theorem horner_step (a : Std.Array U64 8#usize) (c : U64) (ha : ∀ j < 8, (a.val[j]!).val < 2 ^ 32) (hc : c.val < 2 ^ 24) :
    keygen.key.rho_of_loop0_loop0 ⟨0#usize, 8#usize⟩ a c ⦃ r => (∀ j < 8, (r.val[j]!).val < 2 ^ 32) ∧
      limbs r.val 8 = (limbs a.val 8 * q + c.val) % 2 ^ 256 ⦄ := by
  have hq := ring_q
  unfold keygen.key.rho_of_loop0_loop0
  refine index_loop _ (fun k (x : Std.Array U64 8#usize × U64) => (∀ j < 8, (x.1.val[j]!).val < 2 ^ 32) ∧ x.2.val < 2 ^ 24 ∧
    (∀ j, k ≤ j → x.1.val[j]! = a.val[j]!) ∧ limbs x.1.val k + x.2.val * (2 ^ 32) ^ k = limbs a.val k * q + c.val)
    _ _ _ _ (by simp) ⟨ha, hc, fun _ _ => rfl, by simp [limbs]⟩ ?_ ?_
  · rintro i it it' ⟨r, d⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi' : i.val < 8 := by simpa using hi
    simp only [keygen.key.rho_of_loop0_loop0.body, e, bind_tc_ok]
    step with Nunatak.at_array as ⟨l, el⟩
    have ll : l.val < 2 ^ 32 := el ▸ h1 _ hi'
    step as ⟨w, ew⟩
    have vw : w.val = 8380417 := by rw [ew, UScalar.cast_val_eq, hq]; rfl
    have b1 : l.val * w.val ≤ 2 ^ 32 * 8380417 := by rw [vw]; omega
    step as ⟨m, em⟩
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have vy : y.val = x.val % 2 ^ 32 := by rw [ey, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
    step as ⟨r', er⟩
    step as ⟨d', ed, _⟩
    have vd : d'.val = x.val / 2 ^ 32 := by rw [ed, Nat.shiftRight_eq_div_pow]
    have at' (j : ℕ) : r'.val[j]! = if j = i.val then y else r.val[j]! := by
      rw [er, Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simpa using hi')]
    refine ⟨_, rfl, fun j hj => ?_, by dsimp only; omega, fun j hj => by rw [at', if_neg (by omega), h3 j (by omega)], ?_⟩
    · rw [at']; split_ifs
      exacts [by omega, h1 j hj]
    · have same : limbs r'.val i.val = limbs r.val i.val :=
        Finset.sum_congr rfl fun j hj => by rw [at', if_neg (by have := Finset.mem_range.1 hj; omega)]
      have e2 : y.val + 2 ^ 32 * d'.val = l.val * q + d.val := by rw [vy, vd, Nat.mod_add_div, ex, em, vw]
      show limbs r'.val (i.val + 1) + d'.val * (2 ^ 32) ^ (i.val + 1) = limbs a.val (i.val + 1) * q + c.val
      rw [limbs, limbs, Finset.sum_range_succ, Finset.sum_range_succ, ← limbs, ← limbs, same, at', if_pos rfl, ← h3 _ le_rfl,
        ← el, pow_succ (2 ^ 32) i.val]
      generalize ((2 : ℕ) ^ 32) ^ i.val = B at h4 ⊢
      zify at h4 e2 ⊢
      linear_combination h4 + B * e2
  · rintro it it' ⟨r, d⟩ e ⟨h1, h2, h3, h4⟩
    simp only [keygen.key.rho_of_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    have lt := limbs_lt h1
    have p : ((2 ^ 32) ^ 8 : ℕ) = 2 ^ 256 := by norm_num
    change limbs r.val 8 + d.val * (2 ^ 32) ^ 8 = limbs a.val 8 * q + c.val at h4
    rw [← h4, ← p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
theorem rho_of_spec (v : Slice U32) (lo : Low v.val) : keygen.key.rho_of v ⦃ r => bytes r.val = rhoOf (vals v.val) ⦄ := by
  unfold keygen.key.rho_of keygen.key.rho_of_loop0 keygen.key.rho_of_loop1
  let I (x : Std.Array U64 8#usize) (i : ℕ) := (∀ j < 8, (x.val[j]!).val < 2 ^ 32) ∧
    limbs x.val 8 = Nat.ofDigits q (nats (v.val.drop i)) % 2 ^ 256
  refine spec_bind (Pₘ := fun x => I x 0) (loop.spec_decr_nat (fun x => x.2.val) (fun x => x.2.val ≤ v.val.length ∧ I x.1 x.2.val)
    _ _ _ ?_ ⟨by simp, fun j hj => by dsimp only; interval_cases j <;> decide, by simp [nats]; decide⟩) ?_
  · rintro ⟨a, i⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    simp only [keygen.key.rho_of_loop0.body]
    refine key_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨h1, by rwa [show i.val = 0 by scalar_tac] at h2⟩
    step as ⟨j, ej⟩
    step as ⟨x, ex⟩
    have hj : j.val < v.val.length := by scalar_tac
    have lx : x.val < q := ex ▸ lo _ (List.getElem_mem hj)
    step as ⟨d, ed⟩
    have vd : d.val = x.val := by rw [ed, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [q] at lx ⊢; omega)
    step with horner_step a d h1 (by simp [q] at lx; omega) as ⟨r, r1, r2⟩
    refine ⟨by omega, ⟨r1, ?_⟩, by scalar_tac⟩
    rw [r2, h2, List.drop_eq_getElem_cons hj, show j.val + 1 = i.val by scalar_tac, ← ex, vd]
    simp only [nats, List.map_cons, Nat.ofDigits_cons]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, add_comm, mul_comm]
  · rintro a ⟨h1, h2⟩
    refine index_loop _ (fun k (r : Std.Array U8 32#usize) =>
      bytes (r.val.take (4 * k)) = (List.range k).flatMap fun j => le 4 (a.val[j]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' r hi e hI
      have hi' : i.val < 8 := by simpa using hi
      simp only [keygen.key.rho_of_loop1.body, e, bind_tc_ok]
      step as ⟨x, ex⟩
      step as ⟨y, ey⟩
      step as ⟨z, ez⟩
      step as ⟨s, back, _, _, h3⟩
      step with Nunatak.at_array as ⟨l, el⟩
      step as ⟨c, ec⟩
      step as ⟨b, eb⟩
      step as ⟨s1, es1⟩
      step as ⟨s2, es2⟩
      have vb : bytes b.val = le 4 (a.val[i.val]!).val := by
        rw [← el, ← cast_small l (el ▸ h1 _ hi'), ← ec, ← u32_to_le, eb]; simp [core.num.U32.to_le_bytes]
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hI, ← vb, ← bytes_append, h3, es2, es1, ex]
      have lr : r.val.length = 32 := by simp
      have lb : b.val.length = 4 := by simp
      congr 1
      simp only [List.setSlice!, Array.val_to_slice]
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by simp), List.length_take,
        show 4 * (i.val + 1) - min (4 * i.val) r.val.length = 4 by omega, List.take_append_of_le_length (by simp; omega),
        List.take_take, List.take_of_length_le (l := b.val) (by omega)]
    · rintro it it' r e hI
      simp only [keygen.key.rho_of_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.take_of_length_le (by simp)] at hI
      change _ = (List.range 8).flatMap _ at hI
      have n : (vals v.val).map (·.val) = nats v.val := by
        simp only [vals, nats, List.map_map]
        exact List.map_congr_left fun x hx => val_cast (lo x hx)
      rw [hI, ← limbs_le h1, h2, rhoOf, n, ← Nunatak.Gf.le_mod 32 (Nat.ofDigits _ _)]; rfl
theorem Has.below {n : ℕ} {l : List U32} {f : ℕ → Fq} (h : Has n l f) : Below q l fun i : Fin n => f i :=
  Nunatak.below_iff.2 ⟨h.length, fun i => Nunatak.val_of_cast (h.get i.isLt).1 (h.get i.isLt).2⟩
theorem t_of_spec (rho) (s : Slice U32) {S} (hs : Has 2816 s.val S) : keygen.key.t_of rho s ⦃ r =>
    Gives r (imageOf (bytes rho.val) S) fun a b => vals a.val = b ∧ Low a.val ∧ a.val.length = 1536 ⦄ := by
  have hn := Stateless.nonce_len; have hc := Stateless.commit_len; have ls := hs.length; have big := usize_big
  unfold keygen.key.t_of keygen.key.t_of_loop imageOf
  step with Mldsa.try_expand_a_exact .MlDsa65 rho as ⟨a, good, ha, _, eg⟩
  refine key_ite (fun c => ?_) fun c => ?_
  · rw [if_pos (by rw [eg] at c; exact c)]
    step as ⟨s1, e1, _⟩
    have b1 : Below q s1.val fun i : Fin (5 * 256) => S i := by
      refine Nunatak.below_iff.2 ⟨by simp [e1, hn, ls], fun i => ?_⟩
      have := i.isLt
      have g : s1.val[i.val]! = s.val[i.val]! := by
        rw [e1, hn]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i.val < 1280 by omega)]
      rw [g]; exact Nunatak.val_of_cast (hs.get (by omega)).1 (hs.get (by omega)).2
    step with Stateless.times_a_spec a s1 (A := matrix (bytes rho.val)) ⟨_, ha, rfl⟩ b1 as ⟨t, ht⟩
    obtain ⟨lt, et⟩ := Nunatak.below_iff.1 ht
    refine spec_bind (Nunatak.vec_fill _ id id (fun i v => v.val < q ∧ (v.val : Fq) = (t.val[i]!).val + S (1280 + i)) 0#usize _ t
      (by simp) (by omega) ?_ ?_) ?_
    · intro i it it' y _ hi e ly ey
      obtain ⟨u, u'⟩ := hs.get (i := 1280 + i.val) (by omega)
      simp only [keygen.key.t_of_loop.body, e, bind_tc_ok, id, alloc.vec.Vec.index_slice_index,
        alloc.vec.Vec.index_mut_slice_index]
      step with Nunatak.vec_read y i (by omega) as ⟨x, ex⟩
      step as ⟨j, ej⟩
      step with Nunatak.slice_read s j (by omega) as ⟨z, ez⟩
      rw [ej, hn] at ez
      step with Mldsa.add_spec x z (by rw [ex, ey, et ⟨i.val, by omega⟩]; exact ZMod.val_lt _) (ez ▸ u) as ⟨r, lr, er⟩
      step with Nunatak.vec_write y i (by omega) as ⟨_, back, _, eb⟩
      exact ⟨r, _, lr, by rw [er, ex, ey, ez, u'], eb r, rfl⟩
    · intro it it' y e
      simp [keygen.key.t_of_loop.body, e]
    · rintro _ ⟨y, rfl, ly, hy, -⟩
      have hy' := has_of_get (ly.trans lt) fun i hi => hy i (by simp) (by omega)
      refine (spec_ok _).2 ⟨?_, hy'.1, ly.trans lt⟩
      refine hy'.2.trans ?_
      refine List.ext_getElem (by rw [first_length, List.length_ofFn]) fun i h1 h2 => ?_
      have hi : i < 6 * 256 := by rwa [List.length_ofFn] at h2
      simp only [first, List.getElem_map, List.getElem_range, List.getElem_ofFn, et ⟨i, hi⟩, ZMod.natCast_zmod_val]
  · rw [if_neg (by rw [eg] at c; exact c)]; exact (spec_ok _).2 rfl
theorem public_key_spec (rho) (t : Slice U32) (lo : Low t.val) (h : t.val.length = 1536) :
    keygen.published.public_key rho t ⦃ pk t0 => bytes pk.val = publicKey (bytes rho.val) (vals t.val) ∧
      IntsAre t0.val (low fun i => (vals t.val)[i.val]!) ∧ pk.val.length = 1952 ⦄ := by
  have hc := Stateless.commit_len
  have hp : params.PK_LEN.val = 1952 := by unfold params.PK_LEN; rfl
  unfold keygen.published.public_key keygen.published.public_key_loop0 keygen.published.public_key_loop1
  refine spec_bind (Pₘ := fun a : Std.Array (Std.Array U32 256#usize) 8#usize =>
      Stateless.Stored.Rows a.val (n := 6) fun i => (vals t.val)[i.val]!)
    (index_loop _ (fun k (a : Std.Array (Std.Array U32 256#usize) 8#usize) => ∀ i < k,
      (a.val[i / 256]!).val[i % 256]! = t.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' a hi e hI
    simp only [keygen.published.public_key_loop0.body, e, bind_tc_ok]
    step with Nunatak.slice_read t i (by omega) as ⟨x, ex⟩
    step as ⟨r, er⟩
    step as ⟨c, ec⟩
    step as ⟨row, back, erow, eback⟩
    step as ⟨row', erow'⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    have row_eq : row = a.val[r.val]! := by rw [erow, getElem!_pos]
    rw [eback, Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simp; omega)]
    split_ifs with d
    · rw [erow', Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simp; omega)]
      split_ifs with d'
      · rw [ex, show j = i.val by omega]
      · rw [row_eq, ← d]; exact hI j (by omega)
    · exact hI j (by omega)
  · intro it it' a e hI
    simp only [keygen.published.public_key_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i => ?_⟩
    have := i.isLt
    show _ = ((vals t.val)[i.val]!).val
    rw [hI i (by omega), vals_get, val_cast (lo.get _)]
  · intro a ha
    step as ⟨pk, epk⟩
    have lp : pk.slice.val.length = 1952 := by show pk.val.length = _; rw [epk, List.length_replicate, hp]
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Array.to_slice_mut]
    step with Stateless.Stored.split_spec rho a.to_slice pk.slice (matrix (bytes rho.val)) (t := fun i => (vals t.val)[i.val]!)
      (by rw [Array.val_to_slice]; exact ha) (by simp) lp
      as ⟨s, r, ls, hs, er, _⟩
    step as ⟨z, ez⟩
    have lz : z.val.length = 1536 := by rw [ez, List.length_replicate, hc]
    have es : (a.from_slice s).val = s.val := by simp [Array.from_slice, ls]
    refine spec_bind (Nunatak.vec_fill _ id id (fun i (v : I32) => ∀ h : i < 6 * 256,
      v.val = low (fun i => (vals t.val)[i.val]!) ⟨i, h⟩) 0#usize _ z (by simp) (by omega) ?_ ?_) ?_
    · intro i it it' y _ hi e ly _
      simp only [keygen.published.public_key_loop1.body, e, bind_tc_ok, id, alloc.vec.Vec.index_mut_slice_index]
      step as ⟨p, ep⟩
      step as ⟨j, ej⟩
      step with Nunatak.at_array as ⟨row, erow⟩
      step with Nunatak.at_array as ⟨x, ex⟩
      have vx := hs ⟨i.val, by omega⟩
      rw [← es, ← ep, ← ej, ← erow, ← ex] at vx
      step with Mldsa.centre_spec x (vx ▸ ZMod.val_lt _) as ⟨w, ew⟩
      step with Nunatak.vec_write y i (by omega) as ⟨_, back, _, eb⟩
      refine ⟨w, _, fun h => ?_, eb w, rfl⟩
      rw [ew, vx]
      have back (m : ℤ) (bm : -4096 < m ∧ m ≤ 4096) : modpm ((m : Fq).val) q = m := by
        rw [ZMod.val_intCast]; simp only [modpm, q]; split <;> omega
      exact back (low _ _) (by rw [low_form]; simp only [modpm]; split <;> omega)
    · intro it it' y e
      simp [keygen.published.public_key_loop1.body, e]
    · rintro _ ⟨y, ey, ly, hy, -⟩
      subst ey
      have lr : (bytes r.val).length = 1952 := by rw [er, PK.length_encode]
      have e1 : bytes r.val = publicKey (bytes rho.val) (vals t.val) := by rw [er, publicKey]
      have e2 : IntsAre _ (low fun i => (vals t.val)[i.val]!) :=
        Nunatak.ints_iff.2 ⟨ly.trans lz, fun i => hy i (by simp) (by have := i.isLt; omega) i.isLt⟩
      rw [bytes_length] at lr
      exact (spec_ok _).2 ⟨e1, e2, lr⟩

end Refine.StatelessKeygen
