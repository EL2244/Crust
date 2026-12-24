import Refine.QuorumLock.Statement.Hash
import Refine.QuorumLock.Proof.Share
import Refine.Mldsa.Proof.Keccak
/-! # The module hash -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Polynomial Finset Rust
variable {F : Type} [Field F] {U : F}
attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
open Refine.Mldsa (read Gives Took labelled_eq)
open quorum_lock_hash

theorem read_length (f : ℕ → Fin 256) (i n : ℕ) : (read f i n).length = n := by simp [Mldsa.read]

theorem on_value_spec (l : Slice U8) (d : Digest) (s : Salt) (ps : Slice U8) (a : Elem) (out : Slice U8) (hl : l.val ≠ [])
    (hl' : l.val.length < 2 ^ 61) (ha : Reduced a) : hash.on_value l d s ps a out ⦃ r => r.val.length = out.val.length ∧ bytes r.val =
      read (Fips204.Keccak.cshake256 (bytes l.val) (bytes d.val ++ bytes s.val ++ bytes ps.val ++ elemBytes [a])) 0 out.val.length ⦄ := by
  unfold hash.on_value
  refine spec_bind (encode_spec a _ ha (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun b hb => ?_
  step*
  obtain ⟨m, e⟩ := each_ok (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) b.val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok, spec_ok]
  refine ⟨__post, ?_⟩
  rw [__post1, ← labelled_eq _ _ (by simpa [bytes] using hl), s_post, s1_post, deref_val, hb]
  simp [alloc.vec.Vec.with_capacity, elemBytes, num]

theorem stream_eq (l : String) (s : Slice U8) (h : bytes s.val = ("quorum-lock/" ++ l).toList.map fun c => .ofNat 256 c.toNat)
    (hs : s.val ≠ []) (x : Common.Bytes) :
    stream l x = Fips204.Keccak.spongeP 136 24 4 (Mldsa.cshakeHead [] (bytes s.val) ++ x) := by
  rw [labelled_eq _ _ (by simpa [bytes] using hs), h, stream]

theorem hashes_refine' : HashesRefine := by
  refine ⟨fun i m => ?_, fun s i d x => ?_, fun d s i j a n ha _ => ?_, fun d s i a ha => ?_, fun d s i a n ha _ => ?_⟩
  · unfold real hash.digest
    step*
    have l : s3.val.length = 48 := by simp [s3_post]
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [__post, l]), __post1, l,
      stream_eq _ s (by rw [s_post]; decide) (by simp [s_post]), s1_post]
    simp
  · unfold real hash.salt
    step*
    have l : s5.val.length = 16 := by simp [s5_post]
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [__post, l]), __post1, l,
      stream_eq _ s (by rw [s_post]; decide) (by simp [s_post]), s1_post, s2_post, s3_post]
    simp
  · unfold real hash.tag
    step*
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (on_value_spec _ _ _ _ _ out.slice (by simp [s_post]) (by simp [s_post]) ha) fun r ⟨_, h⟩ => (spec_ok _).2 ?_
    rw [stream, show List.map _ _ = bytes s.val by rw [s_post]; decide, ← out_post1]
    rw [s1_post] at h
    exact h
  · unfold real hash.check
    step*
    refine spec_bind (on_value_spec _ _ _ _ _ _ (by simp [s_post]) (by simp [s_post]) ha) fun r ⟨h', h⟩ => (spec_ok _).2 ?_
    have l : s2.val.length = 24 := by simp [s2_post]
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [h', l]), h, l, stream,
      show List.map _ _ = bytes s.val by rw [s_post]; decide]
    simp [s1_post]
  · unfold real hash.pad
    step*
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (on_value_spec _ _ _ _ _ out.slice (by simp [s_post]) (by simp [s_post]) ha) fun r ⟨_, h⟩ => (spec_ok _).2 ?_
    rw [stream, show List.map _ _ = bytes s.val by rw [s_post]; decide, ← out_post1]
    rw [s1_post] at h
    exact h

/-! ## Sampling by rejection -/

/-- A loop whose measure n is not a function of its state. -/
theorem ghost_loop {σ β : Type} (body : σ → Result (ControlFlow σ β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (hs : ∀ n x, I n x → body x ⦃ r => (∃ x', r = cont x' ∧ ∃ n' < n, I n' x') ∨ ∃ y, r = done y ∧ post y ⦄)
    (n : ℕ) (x : σ) (h : I n x) : loop body x ⦃ post ⦄ := by
  classical
  refine loop.spec_decr_nat (fun x => if h : ∃ n, I n x then Nat.find h else 0) (fun x => ∃ n, I n x) _ _ _ ?_ ⟨n, h⟩
  intro x hx
  refine spec_mono (hs _ x (Nat.find_spec hx)) ?_
  rintro _ (⟨x', rfl, n', h1, h2⟩ | ⟨y, rfl, h⟩)
  · exact ⟨⟨n', h2⟩, by rw [dif_pos hx, dif_pos ⟨n', h2⟩]; exact (Nat.find_min' _ h2).trans_lt h1⟩
  · exact h

theorem kept_succ (f : ℕ → Fin 256) (j : ℕ) : kept f (j + 1) = kept f j ++
    if number (read f (3 * j) 3) % 2 ^ 23 < 8380417 then [number (read f (3 * j) 3) % 2 ^ 23] else [] := by
  simp only [kept, List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_singleton]
  split <;> rename_i h <;> simp only [h, decide_true, decide_false, cond_true, cond_false]
theorem kept_prefix (f : ℕ → Fin 256) {i j : ℕ} (h : i ≤ j) : kept f i <+: kept f j := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [kept_succ]; exact ih.trans (List.prefix_append _ _)
theorem kept_take (f : ℕ → Fin 256) {i j : ℕ} (h : (kept f i).length ≤ (kept f j).length) :
    kept f i = (kept f j).take (kept f i).length := by
  rcases le_total i j with c | c
  · exact List.prefix_iff_eq_take.1 (kept_prefix f c)
  · rw [(kept_prefix f c).eq_of_length_le h, List.take_length]

theorem uniform_spec (f : ℕ → Fin 256) (m j : ℕ) (s : mldsa.keccak.Stream) (hs : Gives s f (3 * j))
    (hm : (kept f j).length + 9 ≤ (kept f m).length) : hash.uniform s ⦃ r => Reduced r.1 ∧
      ∃ j', Gives r.2 f (3 * j') ∧ kept f j' = kept f j ++ nats r.1.val ⦄ := by
  unfold hash.uniform hash.uniform_loop
  refine ghost_loop _ (fun n (x : mldsa.keccak.Stream × Elem × Usize) => x.2.2.val ≤ 9 ∧ (∀ t < x.2.2.val, x.2.1.val[t]!.val < 8380417) ∧
    ∃ j', n = m - j' ∧ Gives x.1 f (3 * j') ∧ kept f j' = kept f j ++ nats (x.2.1.val.take x.2.2.val)) _ ?_ _ _
    ⟨by simp, by simp, j, rfl, hs, by simp [nats]⟩
  rintro _ ⟨s, a, k⟩ ⟨h1, h2, j', rfl, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold hash.uniform_loop.body
  split
  · have hk : k.val < 9 := by scalar_tac
    have hj : j' < m := by
      by_contra c
      have := (kept_prefix f (not_lt.1 c)).length_le
      simp [h4] at this; omega
    step as ⟨u, back, hu, hb⟩
    step as ⟨s', y, y1, y2, y3⟩
    have l : u.val.length = 3 := by simp [hu]
    rw [l] at y1 y2 y3
    obtain ⟨b0, b1, b2, e⟩ := List.length_eq_three.1 y1
    have hv : (back y).val = [b0, b1, b2] := by rw [hb, Array.from_slice_val _ _ y1, e]
    have hn : number (read f (3 * j') 3) = b0.val + 256 * (b1.val + 256 * b2.val) := by
      rw [← y2, e]; simp [number, Nat.ofDigits]
    iterate 10 step
    step as ⟨v, hv'⟩
    have cand : v.val = number (read f (3 * j') 3) % 2 ^ 23 := by
      rw [hn]; simp_all [Nat.shiftLeft_eq, U32.size, U32.numBits]; scalar_tac
    step as ⟨a', ha⟩
    step as ⟨w, hw⟩
    rw [ha, Array.set_val_eq, get_set (by simpa using hk), if_pos rfl] at hw
    have same : a'.val.take k.val = a.val.take k.val := by rw [ha, Array.set_val_eq, List.take_set_of_le le_rfl]
    have low : ∀ t < k.val, a'.val[t]!.val < 8380417 := fun t ht => by
      rw [ha, Array.set_val_eq, get_set (by simpa using hk), if_neg (by omega)]; exact h2 t ht
    have next := kept_succ f j'
    rw [← cand, h4] at next
    simp only [ct.open, bind_tc_ok, mldsa.ring.Q, hw]
    split
    · have hq : v.val < 8380417 := by scalar_tac
      step as ⟨k', hk'⟩
      refine .inl ⟨_, rfl, m - (j' + 1), by omega, by dsimp only; omega, fun t ht => ?_, j' + 1, rfl, y3, ?_⟩
      · dsimp only at ht ⊢
        rcases (show t < k.val ∨ t = k.val by omega) with c | rfl
        · exact low t c
        · rwa [ha, Array.set_val_eq, get_set (by simpa using hk), if_pos rfl]
      · rw [next, if_pos hq, hk', List.take_add_one, same, ha]; simp [nats, hk]
    · exact (spec_ok _).2 (.inl ⟨_, rfl, m - (j' + 1), by omega, h1, low, j' + 1, rfl, y3, by
        rw [next, if_neg (by scalar_tac), same, List.append_nil]⟩)
  · have hk : k.val = 9 := by scalar_tac
    exact (spec_ok _).2 (.inr ⟨_, rfl, fun t ht => h2 t (by omega), j', h3, by rw [h4, List.take_of_length_le (by simp [hk])]⟩)

theorem flat_snoc (l : List Elem) (a : Elem) : flat (l ++ [a]) = flat l ++ nats a.val := by simp [flat]
theorem flat_length (l : List Elem) : (flat l).length = 9 * l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [flat_snoc, ih]; omega

theorem samplers_refine' : SamplersRefine := by
  refine ⟨fun d m hm => ?_, fun d i n m _ hm => ?_⟩
  · unfold real hash.multipliers hash.multipliers_loop K
    dsimp only
    iterate 4 step
    step as ⟨st, hst⟩
    rw [← stream_eq "multipliers" s (by rw [s_post]; decide) (by simp [s_post]), s1_post, Array.val_to_slice] at hst
    generalize stream "multipliers" (bytes d.val) = f at hm hst ⊢
    refine index_loop _ (fun k (x : mldsa.keccak.Stream × Std.Array Elem 5#usize) => (∀ a ∈ x.2.val.take k, Reduced a) ∧
      ∃ j, Gives x.1 f (3 * j) ∧ kept f j = flat (x.2.val.take k)) _ _ _ _ (by simp) ⟨by simp, 0, hst, rfl⟩ ?_ ?_
    · rintro k it it' ⟨s, o⟩ hk e ⟨h1, j, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [hash.multipliers_loop.body, e, bind_tc_ok]
      have hk' : k.val < 5 := by simpa using hk
      refine spec_bind (uniform_spec f m j s h2 (by rw [h3, flat_length]; simp; omega)) ?_
      rintro ⟨a, s'⟩ ⟨a1, j', a2, a3⟩
      step as ⟨o', ho⟩
      have : o'.val.take (k.val + 1) = o.val.take k.val ++ [a] := by
        rw [ho, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl]; simp [hk']
      refine ⟨_, rfl, ?_, j', a2, ?_⟩ <;> dsimp only <;> rw [this]
      · exact fun x hx => (List.mem_append.1 hx).elim (h1 x) fun c => List.mem_singleton.1 c ▸ a1
      · rw [flat_snoc, ← h3, a3]
    · rintro it it' ⟨s, o⟩ e ⟨h1, j, -, h3⟩
      simp only [hash.multipliers_loop.body, e, bind_tc_ok, spec_ok]
      rw [List.take_of_length_le (by simp)] at h1 h3
      have l : (kept f j).length = 45 := by rw [h3, flat_length]; simp
      exact ⟨_, rfl, h1, by rw [← h3, ← l]; exact kept_take f (l ▸ hm)⟩
  · unfold real hash.coefficients hash.coefficients_loop
    dsimp only
    iterate 6 step
    step as ⟨st, hst⟩
    rw [List.append_assoc, ← stream_eq "deal" s (by rw [s_post]; decide) (by simp [s_post]), s1_post, s2_post,
      Array.val_to_slice, Array.val_to_slice] at hst
    generalize stream "deal" (bytes d.val ++ bytes i.val) = f at hm hst ⊢
    refine index_loop _ (fun k (x : mldsa.keccak.Stream × alloc.vec.Vec Elem) => AllReduced x.2.val k ∧
      ∃ j, Gives x.1 f (3 * j) ∧ kept f j = flat x.2.val) _ _ _ _ (by simp) ⟨⟨rfl, by simp [alloc.vec.Vec.with_capacity]⟩, 0, hst, rfl⟩ ?_ ?_
    · rintro k it it' ⟨s, o⟩ hk e ⟨⟨h0, h1⟩, j, h2, h3⟩
      dsimp only at h0 h1 h2 h3
      simp only [hash.coefficients_loop.body, e, bind_tc_ok]
      refine spec_bind (uniform_spec f m j s h2 (by rw [h3, flat_length]; omega)) ?_
      rintro ⟨a, s'⟩ ⟨a1, j', a2, a3⟩
      step as ⟨o', ho⟩
      refine ⟨_, rfl, ⟨by simp [ho, h0], ?_⟩, j', a2, ?_⟩ <;> dsimp only <;> rw [ho]
      · exact fun x hx => (List.mem_append.1 hx).elim (h1 x) fun c => List.mem_singleton.1 c ▸ a1
      · rw [flat_snoc, ← h3, a3]
    · rintro it it' ⟨s, o⟩ e ⟨h1, j, -, h3⟩
      simp only [hash.coefficients_loop.body, e, bind_tc_ok, spec_ok]
      have l : (kept f j).length = 9 * n.val := by rw [h3, flat_length, h1.1]
      exact ⟨_, rfl, h1, by rw [← h3, ← l]; exact kept_take f (l ▸ hm)⟩

/-! ## No two reduced elements read alike -/

instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

theorem irreducible : Irreducible (X ^ 9 - C 10 : (ZMod 8380417)[X]) := by
  refine X_pow_sub_C_irreducible_of_prime_pow Nat.prime_three (by decide) 2 fun b hb => ?_
  have h0 : b ≠ 0 := by rintro rfl; revert hb; decide
  have := ZMod.pow_card_sub_one_eq_one h0
  rw [show 8380417 - 1 = 3 * 2793472 from rfl, pow_mul, hb] at this
  revert this
  reduce_mod_char
  decide

theorem elem_inj (hU : Root U) {a b : Elem} (ha : Reduced a) (hb : Reduced b) (h : elem U a = elem U b) : a = b := by
  have := hU.char
  let _ := ZMod.algebra F 8380417
  have monic : (X ^ 9 - C 10 : (ZMod 8380417)[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have mp : X ^ 9 - C 10 = minpoly (ZMod 8380417) U :=
    minpoly.eq_of_irreducible_of_monic irreducible (by simp [hU.pow, map_ofNat]) monic
  let P : (ZMod 8380417)[X] := ∑ k ∈ range 9, C ((a.val[k]!.val : ZMod 8380417) - b.val[k]!.val) * X ^ k
  have root : aeval U P = 0 := by
    rw [← sub_eq_zero.2 h, elem, elem, ← sum_sub_distrib, map_sum]
    exact sum_congr rfl fun k _ => by simp [sub_mul]
  have zero : P = 0 := eq_zero_of_dvd_of_natDegree_lt (mp ▸ minpoly.dvd _ _ root) (by
    rw [natDegree_X_pow_sub_C]
    exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun e he =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 he))))
  refine elem_ext fun k hk => ?_
  have := congrArg (·.coeff k) zero
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, hk, if_true, coeff_zero, sub_eq_zero,
    ZMod.natCast_eq_natCast_iff'] at this
  rwa [Nat.mod_eq_of_lt (ha k hk), Nat.mod_eq_of_lt (hb k hk)] at this

theorem real_plays' : RealPlays := by
  intro F _ U p hU v
  obtain ⟨h1, h2, h3, h4, h5⟩ := hashes_refine'
  let word (y : F) : Elem := Classical.epsilon fun a => Reduced a ∧ elem U a = y
  have hw : ∀ a, Reduced a → word (elem U a) = a := fun a ha =>
    have := Classical.epsilon_spec (p := fun b => Reduced b ∧ elem U b = elem U a) ⟨a, ha, rfl⟩
    elem_inj hU this.1 ha this.2
  let out {α : Type} [Nonempty α] (r : Result α) : α := Classical.epsilon fun x => r = ok x
  have ho : ∀ {α : Type} [Nonempty α] {r : Result α} {P : α → Prop}, r ⦃ P ⦄ → r = ok (out r) := fun h =>
    have ⟨x, e, _⟩ := spec_imp_exists h
    Classical.epsilon_spec (p := fun x => _ = ok x) ⟨x, e⟩
  have ho' : ∀ {r : Result (alloc.vec.Vec U8)} {f n}, r ⦃ x => bytes x.val = read f 0 n ⦄ →
      r ⦃ x => x.val = (out r).val ∧ x.val.length = n ⦄ := fun h => by
    obtain ⟨x, e, hx⟩ := spec_imp_exists h
    have := e.symm.trans (ho h)
    rw [Result.ok.injEq] at this
    rw [← this, e]
    exact (spec_ok _).2 ⟨rfl, by simpa [read_length] using congrArg List.length hx⟩
  let u8 (i : ℕ) : U8 := ⟨BitVec.ofNat 8 i⟩
  have hu : ∀ i : U8, u8 i.val = i := fun i => by cases i; simp [u8, UScalar.val]
  let sl (l : List U8) : Slice U8 := if h : l.length ≤ Usize.max then .from l h else .from [] (by simp)
  have hs : ∀ s : Slice U8, sl s.val = s := fun s => Slice.ext _ _ (by simp [sl, s.property])
  refine ⟨⟨fun i m => out (real.hash_digest i (sl m)), fun s i d x => out (real.hash_salt s (u8 i) d (sl x)),
    fun d s i j y => (out (real.hash_tag d s (u8 i) (u8 j) (word y) p.tag)).val, fun d s i y => out (real.hash_check d s (u8 i) (word y)),
    fun d s i y => (out (real.hash_pad d s (u8 i) (word y) p.payload)).val⟩, fun i m => ?_, fun s i d x => ?_, fun d s i j a ha => ?_,
    fun d s i a ha => ?_, fun d s i a ha => ?_⟩
  · simpa only [hs] using ho (h1 i m)
  · simpa only [hs, hu] using ho (h2 s i d x)
  · simpa only [hu, hw a ha] using ho' (h3 d s i j a p.tag ha (v.tag.trans (by norm_num)))
  · simpa only [hu, hw a ha] using ho (h4 d s i a ha)
  · simpa only [hu, hw a ha] using ho' (h5 d s i a p.payload ha (v.payload.trans (by norm_num)))

end Refine.QuorumLock
