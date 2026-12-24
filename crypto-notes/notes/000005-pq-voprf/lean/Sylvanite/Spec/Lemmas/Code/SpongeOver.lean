import Sylvanite.Spec.Code.Permuting
import Sylvanite.Spec.Lemmas.Code.Sponge
import Sylvanite.Spec.Lemmas.Math.SpongeOver
import Sylvanite.Spec.Lemmas.Eqns.Math.SpongeOver
/-!
The sponge code over any `f` that it computes (`Permuting`): absorbing words, hashing to one block, and both on four
lanes.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.SpongeOver
open Over
open Fips202 hiding mid mid_nil absorb absorbed mid_snoc absorbed_eq
open Hash hiding midW midW_len midW_nil midW_snoc padW padW_short
variable {f : KState → KState} [Permuting f]

theorem state_ext (s : KState) (l : List Word) (hl : l.length = 25) (h : ∀ i : Fin 25, l[i.val]! = s i) :
    l = List.ofFn s :=
  List.ext_getElem (by simp [hl]) fun k h1 _ => by
    rw [List.getElem_ofFn, ← h, getElem!_pos l k h1]

theorem getD_eq (l : List Word) (k : ℕ) : l.getD k 0 = l[k]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl

@[local step] theorem perm_spec (a : Array U64 25#usize) :
    Perm.f1600 a ⦃ r => wordsV r.val = onList f (wordsV a.val) ⦄ :=
  WP.spec_mono (Permuting.f1600_spec a) fun r h => state_ext _ _ (by simp [wordsV]) fun i => by
    simp only [← getD_eq, Xof.wordsV_getD]; exact congrFun h i

@[local step] theorem perm4_spec (a : Keccak.St4) :
    Perm.f1600x4 a ⦃ r => ∀ l < 4, laneV r.val l = onList f (laneV a.val l) ⦄ :=
  WP.spec_mono (Permuting.f1600x4_spec a) fun r h l hl => state_ext _ _ (by simp [laneV]) fun i => by
    simp only [← getD_eq, Xof.laneV_getD _ _ _ (Fin.is_lt _)]; exact congrFun (h l hl) i

open Keccak
open Xof (wordsV_xor update_ok pad_bit laneV_xor laneV_getD repeat4)

theorem absorb_words_spec (s : Array U64 25#usize) (p : Usize) (m : Slice U64) (M : List Word)
    (hs : wordsV s.val = midW f M) (hp : p.val = M.length % 17) :
    sponge.absorb_words s p m ⦃ p' s' => wordsV s'.val = midW f (M ++ wordsV m.val) ∧
      p'.val = (M ++ wordsV m.val).length % 17 ⦄ := by
  unfold sponge.absorb_words sponge.absorb_words_loop
  apply loop.spec_decr_nat (fun (x : Array U64 25#usize × Usize × Usize) => m.length - x.2.2.val)
    (fun x => x.2.2.val ≤ m.length ∧ wordsV x.1.val = midW f (M ++ wordsV (m.val.take x.2.2.val)) ∧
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

theorem midW_one (w : Word) : midW f [w] = (List.replicate 25 (0 : Word)).set 0 w := by
  have := midW_snoc (f := f) [] w
  simpa [midW_nil, zeroState, xorW] using this

theorem hash_block_spec (tag : U64) (a b : Slice U64) :
    sponge.hash_block tag a b ⦃ r =>
      blockV r = spongeBlock f (hashIn tag.bv (wordsV a.val ++ wordsV b.val)) ⦄ := by
  unfold sponge.hash_block
  dsimp only
  rw [update_ok _ _ _ (by simp), bind_tc_ok]
  have h1 : wordsV ((Array.repeat 25#usize 0#u64).set 0#usize tag).val = midW f [tag.bv] := by
    simp [midW_one, wordsV]
  step with absorb_words_spec _ 1#usize a [tag.bv] h1 (by simp) as ⟨p, s2, h2, hp⟩
  step with absorb_words_spec _ _ b _ h2 hp as ⟨p1, s3, h3, hp1⟩
  have : p1.val < 17 := by omega
  simp (disch := simp; try omega) only [index_ok, update_ok, lift, pad_bit, bind_tc_ok]
  step as ⟨s6, h6⟩
  step as ⟨r, hr⟩
  funext i
  rw [hr, h6, wordsV_xor _ _ _ 16 (by simp), wordsV_xor _ _ _ _ rfl, h3, hp1, hashIn, spongeBlock_words]
  rfl

theorem hash4_loop_spec (m : Slice (Array U64 4#usize)) (s : St4) (t : ℕ → Word)
    (hs : ∀ l < 4, laneV s.val l = midW f [t l]) :
    sponge.hash4_loop m s 1#usize 0#usize ⦃ s' p' => (∀ l < 4, laneV s'.val l = midW f (t l :: laneV m.val l)) ∧
      p'.val = (m.length + 1) % 17 ⦄ := by
  unfold sponge.hash4_loop
  apply loop.spec_decr_nat (fun (x : St4 × Usize × Usize) => m.length - x.2.2.val)
    (fun x => x.2.2.val ≤ m.length ∧
      (∀ l < 4, laneV x.1.val l = midW f (t l :: laneV (m.val.take x.2.2.val) l)) ∧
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

theorem hash4_spec (tag : Array U64 4#usize) (m : Slice (Array U64 4#usize)) :
    sponge.hash4 tag m ⦃ r => ∀ l < 4,
      digestV r.val[l]! = Hash.hash (spongeBlock f) (tag.val[l]!).bv (laneV m.val l) ⦄ := by
  unfold sponge.hash4
  dsimp only
  rw [update_ok _ _ _ (by simp), bind_tc_ok]
  have h0 (l) (hl : l < 4) : laneV ((Array.repeat 25#usize (Array.repeat 4#usize 0#u64)).set 0#usize tag).val l
      = midW f [(tag.val[l]!).bv] := by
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
      digestV d = Hash.hash (spongeBlock f) (tag.val[l]!).bv (laneV m.val l) := by
    funext i
    rw [hd, hs4 l hl, laneV_xor _ 16#usize 16 (by simp) (by simp) _ l _ (h7 l hl),
      laneV_xor s1 p _ rfl (by omega) _ l _ (h4 l hl),
      repeat4 _ _ hl, repeat4 _ _ hl, h1 l hl, hp, Hash.hash, digest, hashIn, spongeBlock_words, padW]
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

theorem block4_spec (tag : U64) (seed : Array U64 num(digestWords)#usize) (sid ctr : Array U64 4#usize) :
    sponge.block4 tag seed sid ctr ⦃ r => ∀ l < 4, ∀ i : Fin 17, ((r.val[i.val]!).val[l]!).bv =
      spongeBlock f (streamIn tag.bv (digestV seed) (sid.val[l]!).bv (ctr.val[l]!).bv) i ⦄ := by
  unfold sponge.block4
  refine Xof.block4_state _ _ _ _ _ _ fun s hs => ?_
  step as ⟨r, hr⟩
  rename_i l hl i
  rw [← laneV_getD _ _ _ (by omega), hr l hl, streamIn, hashIn, spongeBlock_words, padW_short _ (by simp), hs l hl _ rfl]

end Sylvanite.Impl.SpongeOver
