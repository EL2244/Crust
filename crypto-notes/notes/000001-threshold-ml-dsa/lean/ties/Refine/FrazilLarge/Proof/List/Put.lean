import Refine.FrazilLarge.Proof.List.Small
/-! # Padded terms, and the entry List -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)
open Finset Refine.LargeEngine.Proof

theorem pad_spec (s : Signer) (terms : Slice seed_engine.k.K) (st : mldsa.keccak.Stream) (pad : seed_engine.k.K) {t} (h : Gives st t 0) :
    let g := s.share.group
    list.List.put_loop0_loop0 ⟨0#usize, terms.len⟩ g.profile g.setup g.kid g.pk g.t g.a g.tr s.share.me s.share.own s.share.vectors s.share.keys
      s.keys s.layer s.table s.readers s.loads s.without terms st pad ⦃ r => r.val.length = terms.val.length ∧
      ∀ n < terms.val.length, elK r.val[n]! = elK terms.val[n]! + kOf (read t (32 * n) 32) ⦄ := by
  unfold list.List.put_loop0_loop0
  refine index_loop _ (fun k (x : Slice seed_engine.k.K × mldsa.keccak.Stream × seed_engine.k.K) => Gives x.2.1 t (32 * k) ∧
    x.1.val.length = terms.val.length ∧ ∀ n < terms.val.length, elK x.1.val[n]! = elK terms.val[n]! + if n < k then kOf (read t (32 * n) 32) else 0)
    _ _ _ _ (by simp) ⟨h, rfl, by simp⟩ ?_ ?_
  · rintro j it it' ⟨v, s, p⟩ hj e ⟨h1, h2, h3⟩
    have hj : j.val < terms.val.length := by simpa using hj
    dsimp only at h1 h2 h3
    simp only [list.List.put_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rules, holds_eq, if_true, bind_assoc]
    refine spec_bind (Pₘ := fun y => elK y.2.1 = kOf (read t (32 * j.val) 32) ∧ Gives y.1 t (32 * j.val + 32) ∧ y.2.2 = it') ?_ ?_
    · split <;> refine spec_bind (drawK_spec s h1) fun ⟨y, s'⟩ ⟨hy, hs'⟩ => ?_ <;> simp only [uncurry_apply_pair, bind_tc_ok] <;>
        exact (spec_ok _).2 ⟨hy, hs', rfl⟩
    rintro ⟨s', y, _⟩ ⟨hy, hs', rfl⟩
    simp only [uncurry_apply_pair, slice_index_eq v j (h2 ▸ hj), bind_tc_ok]
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, hs', by simp [hw, h2], fun n hn => ?_⟩
    have := h3 n hn
    simp only [hw, Slice.set_val_eq]
    by_cases c : n = j.val
    · subst c
      rw [if_neg (by omega), add_zero, getElem!_pos v.val _ (by omega)] at this
      rw [set_self! _ _ (by omega), hz, this, hy, if_pos (by omega)]
    · rw [set_ne! _ _ (Ne.symm c), this]
      simp only [show n < j.val + 1 ↔ n < j.val by omega]
  · rintro it it' ⟨s, v⟩ e ⟨-, h2, h3⟩
    simp only [list.List.put_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2, fun n hn => by rw [h3 n hn, if_pos (by simpa using hn)]⟩

theorem padded_length (s : Signer) (o : Opened) (use i : ℕ) (terms : List K) : (o.padded s use i terms).length = 32 * terms.length := by
  rw [Opened.padded, flat_length (n := 32) fun _ _ => kBytes_length _, List.length_zipIdx]
theorem wipe_slice (x : Slice seed_engine.k.K) : ∃ z, Slice.Insts.ZeroizeZeroize.zeroize seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes x = ok z := by
  obtain ⟨m, e⟩ := Refine.Mldsa.each_returns (zeroize.Zeroize.Blanket.zeroize seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
    (fun a => (spec_imp_exists defaultK_spec).imp fun _ h => h.1) x.val
  simp [Slice.Insts.ZeroizeZeroize.zeroize, e]

variable [G : Given]
theorem encode_all_spec (terms : Slice seed_engine.k.K) (out : alloc.vec.Vec U8) (ht : terms.val.length ≤ 100)
    (ho : out.val.length < 2 ^ 50) : list.List.put_loop1 ⟨0#usize, terms.len⟩ terms out ⦃ r =>
      bytes r.val = bytes out.val ++ (elsK terms.val).flatMap kBytes ⦄ := by
  unfold list.List.put_loop1
  have := umax
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = out.val.length + 32 * k ∧
    bytes r.val = bytes out.val ++ (elsK (terms.val.take k)).flatMap kBytes) _ _ _ _ (by simp) ⟨rfl, by simp [elsK]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < terms.val.length := by simpa using hj
    simp only [list.List.put_loop1.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by rw [grown hy, kBytes_length]; omega, ?_⟩
    rw [hy, h2, List.take_succ_eq_append_getElem hj, hx]; simp [elsK, -List.map_take, -List.take_append_getElem]
  · rintro it it' r e ⟨-, h2⟩
    simp only [list.List.put_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h2⟩

theorem put_spec (s : Signer) (hs : FitSigner s) (l : list.List) (use : U8) (i : Usize) (terms : Slice seed_engine.k.K) (out : alloc.vec.Vec U8)
    (hS : ∀ x ∈ nats l.signers.val, x < s.share.group.profile.terms.n.val) (ht : terms.val.length ≤ 100) (ho : out.val.length < 2 ^ 50) :
    list.List.put l s (use, i) terms out ⦃ _ r => bytes r.val = bytes out.val ++ (opened l).padded s use.val i.val (elsK terms.val) ⦄ := by
  have sz := hs.sizes
  unfold list.List.put
  simp only [rules, holds_eq, bind_tc_ok, if_true, lift, uncurry_apply_pair, times_one]
  let tape (x : ℕ) : Tape := prf (LargeEngine.layerKeys s.keys (bytes s.share.group.kid.val))[x]! "frazil-large/pad" (bytes s.share.group.kid.val ++
    bytes l.d.val ++ le 1 use.val ++ le 1 i.val ++ le 1 (min s.share.me.val x) ++ le 1 (max s.share.me.val x))
  let sum (S : List ℕ) (n : ℕ) : K := (((S.filter (· ≠ s.share.me.val)).map tape).map fun t => kOf (read t (32 * n) 32)).sum
  refine spec_bind (Pₘ := fun r => r.val.length = terms.val.length ∧
    ∀ n < terms.val.length, elK r.val[n]! = elK terms.val[n]! + sum (nats l.signers.val) n) ?_ fun x ⟨h1, h2⟩ => ?_
  · unfold list.List.put_loop0
    refine index_loop _ (fun k (r : Slice seed_engine.k.K) => r.val.length = terms.val.length ∧
      ∀ n < terms.val.length, elK r.val[n]! = elK terms.val[n]! + sum (nats (l.signers.val.take k)) n) _ _ _ _ (by simp)
      ⟨rfl, by simp [sum, nats]⟩ ?_ ?_
    · rintro j it it' v hj e ⟨h1, h2⟩
      have hj : j.val < l.signers.val.length := by simpa using hj
      have lt := hS _ (List.mem_map_of_mem (List.getElem_mem hj))
      simp only [list.List.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ j hj, List.take_succ_eq_append_getElem hj, lift,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      generalize l.signers.val[j.val] = y at lt
      split <;> rename_i c
      · have c : y.val ≠ s.share.me.val := by scalar_tac
        step as ⟨lo, elo⟩
        step as ⟨hi, ehi⟩
        rw [index_eq' _ y (by omega), bind_tc_ok]
        refine spec_bind (prf_spec _ _ _ (by constructor <;> decide +kernel)) fun st hst => ?_
        refine spec_bind (pad_spec s v st _ (t := tape y.val) ?_) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, r1.trans h1, fun n hn => ?_⟩
        · convert hst using 2
          · rw [← hs.layer, keyList, getElem!_pos _ _ (by simp; omega)]; simp
          · rw [← low_byte i, le_one, show min s.share.me.val y.val = lo.val by simp [elo], show max s.share.me.val y.val = hi.val by simp [ehi],
              ← low_byte, ← low_byte]
            simp [joined, Rust.parts]
        · rw [r2 n (h1 ▸ hn), h2 n hn]
          simp [sum, nats, c, add_assoc, List.filter_append]
      · have c : y.val = s.share.me.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, h1, fun n hn => by rw [h2 n hn]; simp [sum, nats, c, List.filter_append]⟩
    · rintro it it' v e ⟨h1, h2⟩
      simp only [list.List.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2⟩
  refine spec_bind (encode_all_spec x out (by omega) ho) fun r hr => ?_
  obtain ⟨z, ez⟩ := wipe_slice x
  rw [ez, bind_tc_ok]
  refine (spec_ok _).2 ?_
  show bytes r.val = _ ++ (elsK terms.val).zipIdx.flatMap fun x => kBytes (x.1 + sum (nats l.signers.val) x.2)
  rw [hr, ← List.flatMap_map (fun x : K × ℕ => x.1 + sum (nats l.signers.val) x.2) kBytes]
  congr 2
  refine List.ext_getElem (by simp [elsK, h1]) fun n n1 n2 => ?_
  have hn : n < terms.val.length := by simpa [elsK] using n2
  have := h2 n hn
  rw [getElem!_pos x.val n (by omega), getElem!_pos terms.val n hn] at this
  simpa [elsK] using this

theorem blinded_spec (s : Signer) (hs : FitSigner s) (l : list.List) (use : U8) (i : Usize) (φ : seed_engine.k.K) (out : alloc.vec.Vec U8)
    (hS : Signs s.share.group.profile s.share.me.val (nats l.signers.val)) (hr : l.rank.val < l.signers.val.length)
    (hi : i.val < l.positions.val.length) (hp : ∀ x ∈ l.positions.val, FitPosition s.share.group.profile x) (ho : out.val.length < 2 ^ 50) :
    list.List.blinded l s (use, i) φ out ⦃ key r => bytes key.val.val = (opened l).key s use.val i.val ∧
      bytes r.val = bytes out.val ++ (opened l).terms s use.val i.val (elK φ) ⦄ := by
  have sz := hs.sizes
  have len : l.signers.val.length = s.share.group.profile.t.val := by simpa using hS.2.1
  have lb := (hp _ (List.getElem_mem hi)).1.blinds
  unfold list.List.blinded
  refine spec_bind (key_spec s l use i) fun key hk => ?_
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO l.signers.len rfl as ⟨t0, _, lt⟩
  have lt : t0.val.length = l.signers.val.length := by simpa using lt
  step as ⟨w, hw⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, index_eq' _ i hi]
  generalize ex : l.positions.val[i.val] = x at lb
  refine spec_bind (Pₘ := fun r => r.val.length = t0.val.length ∧ ∀ n < t0.val.length, elK r.val[n]! = elK x.attempt.blinds.val[n]! * elK w) ?_
    fun t1 ⟨l1, h1⟩ => ?_
  · unfold list.List.blinded_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec seed_engine.k.K) => r.val.length = t0.val.length ∧
      ∀ n < k, elK r.val[n]! = elK x.attempt.blinds.val[n]! * elK w) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro j it it' v hj e ⟨h1, h2⟩
      have hj : j.val < t0.val.length := by simpa using hj
      simp only [list.List.blinded_loop.body, e, bind_tc_ok, uncurry_apply_pair, rules, holds_eq, lift, times_one,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      rw [index_eq _ j (by omega), bind_tc_ok]
      step as ⟨y, hy⟩
      rw [index_mut_eq' v j (by omega), bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, by simpa using h1, fun n hn => ?_⟩
      rw [alloc.vec.Vec.set_val_eq]
      by_cases c : n = j.val
      · rw [c, set_self! _ _ (by omega), hy, getElem!_pos x.attempt.blinds.val _ (by omega)]
      · rw [set_ne! _ _ (Ne.symm c)]; exact h2 n (by omega)
    · rintro it it' v e ⟨h1, h2⟩
      simp only [list.List.blinded_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2⟩
  have hr1 : l.rank.val < t1.val.length := by omega
  simp only [index_eq' _ _ hr1, index_mut_eq' _ _ hr1, bind_tc_ok, full_slice,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (decodeK_spec _ (by simp)) fun y hy => spec_bind (plusK_spec _ y) fun z hz => ?_
  refine spec_bind (put_spec s hs l use i (t1.set l.rank z).slice out hS.1.2 (by show (t1.set l.rank z).val.length ≤ _; simp; omega) ho)
    fun ⟨_, r⟩ hr => (spec_ok _).2 ⟨hk, ?_⟩
  rw [List.take_of_length_le (by simp), to_slice_val, hk] at hy
  rw [hr, Opened.terms, show (opened l).positions[i.val]? = some x from ex ▸ List.getElem?_eq_getElem hi]
  congr 2
  show elsK (t1.set l.rank z).val = _
  refine List.ext_getElem (by simp [elsK]; omega) fun n n1 n2 => ?_
  have hn : n < t1.val.length := by simpa [elsK] using n1
  have := h1 n (by omega)
  rw [getElem!_pos t1.val n hn, getElem!_pos x.attempt.blinds.val n (by omega), hw] at this
  simp only [elsK, alloc.vec.Vec.set_val_eq, List.getElem_map, List.getElem_set, Option.map_some, Option.getD_some, List.getElem_mapIdx,
    show (opened l).rank = l.rank.val from rfl]
  by_cases c : n = l.rank.val
  · subst c; rw [if_pos rfl, if_pos rfl, hz, this, hy]; rfl
  · rw [if_neg (Ne.symm c), if_neg c, this, add_zero]; rfl
omit G in
theorem terms_length (s : Signer) (o : Opened) (use i : ℕ) (φ : K) {p : Profile} (hi : i < o.positions.length)
    (hp : ∀ x ∈ o.positions, FitPosition p x) : (o.terms s use i φ).length = 32 * p.t.val := by
  rw [Opened.terms, padded_length, List.getElem?_eq_getElem hi]
  simp [elsK, (hp _ (List.getElem_mem hi)).1.blinds]

end Refine.FrazilLarge.Lists
