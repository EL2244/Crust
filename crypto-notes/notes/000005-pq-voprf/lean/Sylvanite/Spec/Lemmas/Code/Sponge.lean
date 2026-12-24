import Sylvanite.Spec.Lemmas.Code.ShakeMore
import Sylvanite.Spec.Lemmas.Math.WordSponge
import Sylvanite.Spec.Lemmas.Eqns.Math.WordSponge
/-! The word hashes of `sponge.rs` compute SHAKE256. -/
open Aeneas Aeneas.Std sylvanite_core Shipped

namespace Sylvanite.Impl.Xof
open Fips202 Hash Keccak

theorem wordsV_getD (l : List U64) (k : ℕ) : (wordsV l).getD k 0 = (l[k]!).bv := by
  simp only [wordsV, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

theorem laneV_getD (a : St4) (l k : ℕ) (hk : k < 25) :
    (laneV a.val l).getD k 0 = ((a.val[k]!).val[l]!).bv := by
  rw [← laneV_get a l k hk, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl

theorem wordsV_xor (s : Array U64 25#usize) (p : Usize) (w : U64) (k : ℕ) (hk : k = p.val) :
    wordsV (s.set p (s.val[k]! ^^^ w)).val = xorW (wordsV s.val) k w.bv := by
  subst hk
  rw [xorW, wordsV_getD, Array.set_val_eq]; simp only [wordsV, List.map_set]; rfl

theorem pad_bit : (128#u64 <<< 56#i32 : Result U64) = .ok 0x8000000000000000#u64 := rfl

theorem update_ok {α} {n : Usize} (a : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    a.update i x = .ok (a.set i x) := by
  obtain ⟨y, h1, h2⟩ := WP.spec_imp_exists (Array.update_spec a i x (by simpa using h))
  rw [h1, h2]

@[step] theorem rate_spec (s : Array U64 25#usize) :
    sponge.rate s ⦃ r => ∀ i : Fin 17, blockV r i = (wordsV s.val).getD i 0 ⦄ := by
  unfold sponge.rate
  simp (disch := simp) only [index_ok, bind_tc_ok, WP.spec_ok, UScalar.ofNatCore_val_eq]
  intro i
  rw [wordsV_getD, blockV, Array.make_val]
  fin_cases i <;> rfl

@[step] theorem absorb_words_spec (s : Array U64 25#usize) (p : Usize) (m : Slice U64) (M : List Word)
    (hs : wordsV s.val = midW M) (hp : p.val = M.length % 17) :
    sponge.absorb_words s p m ⦃ p' s' => wordsV s'.val = midW (M ++ wordsV m.val) ∧
      p'.val = (M ++ wordsV m.val).length % 17 ⦄ := by
  unfold sponge.absorb_words sponge.absorb_words_loop
  apply loop.spec_decr_nat (fun (x : Array U64 25#usize × Usize × Usize) => m.length - x.2.2.val)
    (fun x => x.2.2.val ≤ m.length ∧ wordsV x.1.val = midW (M ++ wordsV (m.val.take x.2.2.val)) ∧
      x.2.1.val = (M ++ wordsV (m.val.take x.2.2.val)).length % 17)
  · rintro ⟨b, q, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold sponge.absorb_words_loop.body
    dsimp only
    split
    · have hi : i.val < m.val.length := by scalar_tac
      have hq : q.val < 17 := by omega
      step as ⟨w, hw⟩
      rw [index_ok _ _ (by simp; omega), bind_tc_ok]
      simp only [lift, bind_tc_ok]
      step as ⟨x, back, hx, hback⟩
      step as ⟨q1, hq1⟩
      have e : M ++ wordsV (m.val.take (i.val + 1)) = (M ++ wordsV (m.val.take i.val)) ++ [w.bv] := by
        rw [List.take_succ_eq_append_getElem hi, hw]
        simp only [wordsV, List.map_append, List.append_assoc, List.map_cons, List.map_nil]
      have hx := wordsV_xor b q w _ rfl
      rw [h2] at hx
      subst hback
      split
      · rename_i c
        have c : q.val + 1 = 17 := by scalar_tac
        step as ⟨s3, hs3⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hj, e, midW_snoc, ← h3, if_pos c, hs3, hx]
        · rw [hj, e, List.length_append]
          simp only [List.length_singleton, UScalar.ofNatCore_val_eq]; omega
      · rename_i c
        have c : ¬ q.val + 1 = 17 := by scalar_tac
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hj, e, midW_snoc, ← h3, if_neg c, hx]
        · rw [hj, e, List.length_append]; simp only [List.length_singleton]; omega
    · have : i.val = m.val.length := by scalar_tac
      rw [this, List.take_length] at h2 h3
      simp only [WP.spec_ok]
      exact ⟨h2, h3⟩
  · exact ⟨by simp, by simpa [wordsV] using hs, by simpa [wordsV] using hp⟩

theorem midW_one (w : Word) : midW [w] = (List.replicate 25 (0 : Word)).set 0 w := by
  have := midW_snoc [] w
  simpa [midW_nil, zeroState, xorW] using this

theorem sponge_hash_block_spec (tag : U64) (a b : Slice U64) :
    sponge.hash_block tag a b ⦃ r =>
      blockV r = shakeBlock (hashIn tag.bv (wordsV a.val ++ wordsV b.val)) ⦄ := by
  unfold sponge.hash_block
  dsimp only
  rw [update_ok _ _ _ (by simp), bind_tc_ok]
  have h1 : wordsV ((Array.repeat 25#usize 0#u64).set 0#usize tag).val = midW [tag.bv] := by
    simp [midW_one, wordsV]
  step with absorb_words_spec _ 1#usize a [tag.bv] h1 (by simp) as ⟨p, s2, h2, hp⟩
  step with absorb_words_spec _ _ b _ h2 hp as ⟨p1, s3, h3, hp1⟩
  have : p1.val < 17 := by omega
  simp (disch := simp; try omega) only [index_ok, update_ok, lift, pad_bit, bind_tc_ok]
  step as ⟨s6, h6⟩
  step as ⟨r, hr⟩
  funext i
  rw [hr, h6, wordsV_xor _ _ _ 16 (by simp), wordsV_xor _ _ _ _ rfl, h3, hp1, hashIn, shakeBlock_words]
  rfl

@[step] theorem xor4_spec (a b : Array U64 4#usize) :
    sponge.xor4 a b ⦃ r => ∀ l < 4, r.val[l]! = a.val[l]! ^^^ b.val[l]! ⦄ := by
  unfold sponge.xor4
  simp (disch := simp) only [index_ok, lift, bind_tc_ok, WP.spec_ok, UScalar.ofNatCore_val_eq,
    Array.make_val]
  intro l hl
  interval_cases l <;> rfl

theorem laneV_xor (s : St4) (p : Usize) (k : ℕ) (hk : k = p.val) (hp : k < 25) (x : Array U64 4#usize)
    (l : ℕ) (w : U64) (h : x.val[l]! = (s.val[k]!).val[l]! ^^^ w) :
    laneV (s.set p x).val l = xorW (laneV s.val l) k w.bv := by
  subst hk
  rw [xorW, laneV_getD _ _ _ hp, Array.set_val_eq]; simp only [laneV, List.map_set, h]; rfl

@[step] theorem digest_spec (s : St4) (l : Usize) (hl : l.val < 4) :
    sponge.digest s l ⦃ r => ∀ i : Fin num(digestWords), digestV r i = (laneV s.val l.val).getD i 0 ⦄ := by
  unfold sponge.digest sponge.digest_loop
  apply loop.spec_decr_nat (fun (p : Array U64 num(digestWords)#usize × Usize) => num(digestWords) - p.2.val)
    (fun p => p.2.val ≤ num(digestWords) ∧ ∀ k < p.2.val, p.1.val[k]! = (s.val[k]!).val[l.val]!)
  · rintro ⟨d, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold sponge.digest_loop.body params.HW
    split
    · have hi : i.val < num(digestWords) := by scalar_tac
      rw [index_ok _ _ (by simp; omega), bind_tc_ok, index_ok _ _ (by simpa), bind_tc_ok,
        update_ok _ _ _ (by simpa), bind_tc_ok]
      step as ⟨j, hj⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [get_set _ _ _ (by simpa)]
      split_ifs with e
      exacts [e ▸ rfl, h2 k (by omega)]
    · have : i.val = num(digestWords) := by scalar_tac
      simp only [WP.spec_ok]
      intro k
      rw [laneV_getD _ _ _ (by omega), digestV, h2 k (by omega)]
  · simp

theorem hash4_loop_spec (m : Slice (Array U64 4#usize)) (s : St4) (t : ℕ → Word)
    (hs : ∀ l < 4, laneV s.val l = midW [t l]) :
    sponge.hash4_loop m s 1#usize 0#usize ⦃ s' p' => (∀ l < 4, laneV s'.val l = midW (t l :: laneV m.val l)) ∧
      p'.val = (m.length + 1) % 17 ⦄ := by
  unfold sponge.hash4_loop
  apply loop.spec_decr_nat (fun (x : St4 × Usize × Usize) => m.length - x.2.2.val)
    (fun x => x.2.2.val ≤ m.length ∧
      (∀ l < 4, laneV x.1.val l = midW (t l :: laneV (m.val.take x.2.2.val) l)) ∧
      x.2.1.val = (x.2.2.val + 1) % 17)
  · rintro ⟨b, q, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold sponge.hash4_loop.body
    dsimp only
    split
    · have hi : i.val < m.val.length := by scalar_tac
      have hq : q.val < 17 := by omega
      rw [index_ok _ _ (by simp; omega), bind_tc_ok]
      step as ⟨w, hw⟩
      step as ⟨y, hy⟩
      step as ⟨x, back, hx, hback⟩
      step as ⟨q1, hq1⟩
      have e (l) : t l :: laneV (m.val.take (i.val + 1)) l =
          (t l :: laneV (m.val.take i.val) l) ++ [(w.val[l]!).bv] := by
        rw [List.take_succ_eq_append_getElem hi, hw]
        simp only [laneV, List.map_append, List.cons_append, List.map_cons, List.map_nil]
      have el (l) : (t l :: laneV (m.val.take i.val) l).length % 17 = q.val := by
        simp only [laneV, List.length_cons, List.length_map, List.length_take]; omega
      have hx (l) (hl : l < 4) := laneV_xor b q _ rfl (by omega) y l _ (hy l hl)
      subst hback
      split
      · rename_i c
        have c : q.val + 1 = 17 := by scalar_tac
        step as ⟨s3, hs3⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, fun l hl => ?_, by simp only [UScalar.ofNatCore_val_eq]; omega, by scalar_tac⟩
        rw [hj, e, midW_snoc, el, if_pos c, hs3 l hl, hx l hl, h2 l hl]
      · rename_i c
        have c : ¬ q.val + 1 = 17 := by scalar_tac
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, fun l hl => ?_, by omega, by scalar_tac⟩
        rw [hj, e, midW_snoc, el, if_neg c, hx l hl, h2 l hl]
    · have : i.val = m.val.length := by scalar_tac
      rw [this, List.take_length] at h2
      simp only [WP.spec_ok]
      exact ⟨h2, by rw [h3, this]⟩
  · exact ⟨by simp, by simpa [laneV] using hs, by simp⟩

theorem repeat4 (x : U64) (l : ℕ) (hl : l < 4) : (Array.repeat 4#usize x).val[l]! = x := by
  rw [Array.repeat_val, UScalar.ofNatCore_val_eq]; interval_cases l <;> rfl

theorem sponge_hash4_spec (tag : Array U64 4#usize) (m : Slice (Array U64 4#usize)) :
    sponge.hash4 tag m ⦃ r => ∀ l < 4,
      digestV r.val[l]! = Hash.hash shakeBlock (tag.val[l]!).bv (laneV m.val l) ⦄ := by
  unfold sponge.hash4
  dsimp only
  rw [update_ok _ _ _ (by simp), bind_tc_ok]
  have h0 (l) (hl : l < 4) : laneV ((Array.repeat 25#usize (Array.repeat 4#usize 0#u64)).set 0#usize tag).val l
      = midW [(tag.val[l]!).bv] := by
    rw [midW_one, Array.set_val_eq, Array.repeat_val, laneV, List.map_set, List.map_replicate,
      repeat4 _ _ hl, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]; rfl
  step with hash4_loop_spec m _ (fun l => (tag.val[l]!).bv) h0 as ⟨s1, p, h1, hp⟩
  have : p.val < 17 := by omega
  rw [index_ok _ _ (by simp; omega), bind_tc_ok]
  step as ⟨a4, h4⟩
  simp (disch := simp; try omega) only [index_ok, update_ok, pad_bit, bind_tc_ok]
  step as ⟨a7, h7⟩
  step as ⟨s4, hs4⟩
  have key (l) (hl : l < 4) (d) (hd : ∀ i : Fin num(digestWords), digestV d i = (laneV s4.val l).getD i 0) :
      digestV d = Hash.hash shakeBlock (tag.val[l]!).bv (laneV m.val l) := by
    funext i
    rw [hd, hs4 l hl, laneV_xor _ 16#usize 16 (by simp) (by simp) _ l _ (h7 l hl),
      laneV_xor s1 p _ rfl (by omega) _ l _ (h4 l hl),
      repeat4 _ _ hl, repeat4 _ _ hl, h1 l hl, hp, Hash.hash, digest, hashIn, shakeBlock_words, padW]
    simp only [laneV, List.length_cons, List.length_map]
    rfl
  step as ⟨d0, e0⟩
  step as ⟨d1, e1⟩
  step as ⟨d2, e2⟩
  step as ⟨d3, e3⟩
  intro l hl
  rw [Array.make_val]
  interval_cases l
  exacts [key 0 (by omega) _ e0, key 1 (by omega) _ e1, key 2 (by omega) _ e2, key 3 (by omega) _ e3]

/-- The state that `block4` permutes. -/
theorem block4_state (tag : U64) (seed : Array U64 num(digestWords)#usize) (sid ctr : Array U64 4#usize)
    {β} (k : St4 → Result β) (Q : β → Prop) (h : ∀ s : St4, (∀ l < 4, ∀ m : List Word,
      m = tag.bv :: (List.ofFn (digestV seed) ++ [(sid.val[l]!).bv, (ctr.val[l]!).bv]) → laneV s.val l =
      ((m ++ List.replicate (25 - m.length) 0).set m.length 0x1f#64).set 16 0x8000000000000000#64) → k s ⦃ Q ⦄) :
    (do
      let a2 ← Array.update (Array.repeat 25#usize (Array.repeat 4#usize 0#u64)) 0#usize (Array.repeat 4#usize tag)
      let s1 ← sponge.block4_loop seed a2 0#usize
      let i ← params.HW + 1#usize
      let s2 ← Array.update s1 i sid
      let i1 ← params.HW + 2#usize
      let s3 ← Array.update s2 i1 ctr
      let i2 ← params.HW + 3#usize
      let s4 ← Array.update s3 i2 (Array.repeat 4#usize 31#u64)
      let i3 ← 128#u64 <<< 56#i32
      let s5 ← Array.update s4 16#usize (Array.repeat 4#usize i3)
      k s5) ⦃ Q ⦄ := by
  rw [update_ok _ _ _ (by simp), bind_tc_ok]
  generalize ha : (Array.repeat 25#usize (Array.repeat 4#usize 0#u64)).set 0#usize (Array.repeat 4#usize tag) = a
  have lp : sponge.block4_loop seed a 0#usize ⦃ s => ∀ k, s.val[k]! =
      if 1 ≤ k ∧ k ≤ num(digestWords) then Array.repeat 4#usize seed.val[k - 1]! else a.val[k]! ⦄ := by
    unfold sponge.block4_loop
    apply loop.spec_decr_nat (fun (p : St4 × Usize) => num(digestWords) - p.2.val)
      (fun p => p.2.val ≤ num(digestWords) ∧ ∀ k, p.1.val[k]! =
        if 1 ≤ k ∧ k ≤ p.2.val then Array.repeat 4#usize seed.val[k - 1]! else a.val[k]!)
    · rintro ⟨d, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold sponge.block4_loop.body params.HW
      split
      · have hi : i.val < num(digestWords) := by scalar_tac
        rw [index_ok _ _ (by simpa), bind_tc_ok]
        step as ⟨j, hj⟩
        rw [update_ok _ _ _ (by simp; omega), bind_tc_ok, WP.spec_ok]
        dsimp only
        refine ⟨by omega, fun k => ?_, by omega⟩
        rw [get_set _ _ _ (by simp; omega), h2]
        by_cases e : k = j.val
        · rw [if_pos e, if_pos (by omega), show k - 1 = i.val by omega]
        · rw [if_neg e]; exact if_congr (by omega) rfl rfl
      · have : i.val = num(digestWords) := by scalar_tac
        simp only [WP.spec_ok]
        rw [this] at h2; exact h2
    · exact ⟨by simp, fun k => by rw [if_neg (by simp; omega)]⟩
  unfold params.HW
  step with lp as ⟨s1, h1⟩
  step as ⟨i1, e1⟩
  rw [update_ok _ _ _ (by simp; omega), bind_tc_ok]
  step as ⟨i2, e2⟩
  rw [update_ok _ _ _ (by simp; omega), bind_tc_ok]
  step as ⟨i3, e3⟩
  rw [update_ok _ _ _ (by simp; omega), bind_tc_ok, pad_bit, bind_tc_ok, update_ok _ _ _ (by simp), bind_tc_ok]
  refine h _ fun l hl m hm => ?_
  apply ext_getD 0 (by simp [laneV, hm])
  intro k hk
  replace hk : k < 25 := by simpa [laneV] using hk
  have z : (Array.repeat 25#usize (Array.repeat 4#usize 0#u64)).val[k]! = Array.repeat 4#usize 0#u64 := by
    rw [Array.repeat_val, getElem!_pos _ _ (by simpa), List.getElem_replicate]
  rw [laneV_getD _ _ _ hk, get_set _ _ _ (by simp), get_set _ _ _ (by simp; omega), get_set _ _ _ (by simp; omega),
    get_set _ _ _ (by simp; omega), h1, ← ha, get_set _ _ _ (by simp), z, e1, e2, e3, hm]
  simp only [apply_ite fun x : Array U64 4#usize => (x.val[l]!).bv, repeat4 _ _ hl]
  clear * - hk
  interval_cases k <;> rfl

theorem sponge_block4_spec (tag : U64) (seed : Array U64 num(digestWords)#usize) (sid ctr : Array U64 4#usize) :
    sponge.block4 tag seed sid ctr ⦃ r => ∀ l < 4, ∀ i : Fin 17, ((r.val[i.val]!).val[l]!).bv =
      shakeBlock (streamIn tag.bv (digestV seed) (sid.val[l]!).bv (ctr.val[l]!).bv) i ⦄ := by
  unfold sponge.block4
  refine block4_state _ _ _ _ _ _ fun s hs => ?_
  step as ⟨r, hr⟩
  rename_i l hl i
  rw [← laneV_getD _ _ _ (by omega), hr l hl, streamIn, hashIn, shakeBlock_words, padW_short _ (by simp), hs l hl _ rfl]

end Sylvanite.Impl.Xof
