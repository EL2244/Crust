import Refine.Mqom.Proof.Pairs
import Refine.Mqom.Proof.HashSponge
/-! The sponge of hash.rs -/
namespace Refine.Mqom.Sponge
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection.Mqom TfCore mqom

theorem extend_bytes (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_spec _ v s (fun _ _ => rfl) h

attribute [local step] extend_bytes array_spec

abbrev State := Std.Array U64 25#usize

def Holds (a : State) (A : Cube) : Prop := ∀ j < 25, ∀ i < 64, a.val[j]!.bv.getLsbD i = A (64 * j + i)

theorem holds_words {a : State} {S} (h : a.val = words S) : Holds a (load S) := fun j hj i hi => by
  rw [h, getElem!_pos _ _ (by simpa [words])]
  simp only [words, List.getElem_map, List.getElem_range]
  exact (getLsbD_bvOfFn 64 _ i).trans (by rw [decide_eq_true hi, Bool.true_and, load])

theorem holds_iff {a : State} {A : Cube} : Holds a A ↔ a.val = words (store A) := by
  refine ⟨fun h => ?_, fun h j hj i hi => by rw [holds_words h j hj i hi, load_store _ (by omega)]⟩
  have := @load_store A
  generalize store A = S at this
  refine List.ext_getElem (by simp [words]) fun j _ hj => ?_
  have hj : j < 25 := by simpa [words] using hj
  simp only [words, List.getElem_map, List.getElem_range]
  refine (UScalar.eq_equiv_bv_eq ..).2 (eq_bvOfFn (f := fun i => load S (64 * j + i)) fun i (hi : i < 64) => ?_)
  rw [this (by omega), ← h j hj i hi, getElem!_pos]

theorem ext {s t : hash.Sponge} {A} (hs : Holds s.state A) (ht : Holds t.state A) (h : s.position.val = t.position.val) :
    s = t := by
  cases s; cases t
  congr 1
  · exact (Array.eq_iff ..).2 ((holds_iff.1 hs).trans (holds_iff.1 ht).symm)
  · exact UScalar.eq_of_val_eq h

theorem add_spec (s : hash.Sponge) {A} (h : Holds s.state A) (k : Usize) (hk : k.val < 200) (b : U8) :
    s.add k b ⦃ r => r.position = s.position ∧ Holds r.state (add A (8 * k.val) (toBits b.bv)) ⦄ := by
  unfold hash.Sponge.add
  simp only [Std.lift, bind_tc_ok]
  step as ⟨r, hr⟩
  step as ⟨c, hc⟩
  step as ⟨w, _, hw⟩
  step as ⟨q, hq⟩
  step as ⟨v, hv⟩
  step as ⟨a, ha⟩
  intro j hj i hi
  replace hw : w.bv = b.bv.setWidth 64 <<< c.val := hw
  rw [add, toBits_getD, ← h j hj i hi, ha, Array.set_val_eq]
  by_cases e : j = q.val
  · subst e
    rw [List.set_getElem!_eq _ _ _ _ (by scalar_tac)]
    show (v.bv ^^^ w.bv).getLsbD i = _
    rw [BitVec.getLsbD_xor, hw, hv, getElem!_pos _ _ (by scalar_tac),
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show 64 * q.val + i - 8 * k.val = i - c.val by omega]
    grind
  · rw [List.set_getElem!_ne _ _ _ _ (by omega)]
    by_cases 8 * k.val ≤ 64 * j + i
    · rw [BitVec.getLsbD_of_ge b.bv _ (show 8 ≤ _ by omega)]; simp
    · simp [*]

theorem keccak_spec {a : State} {A} (h : Holds a A) :
    tf_core.keccak.keccak_f a ⦃ r => Holds r (load (keccakF (store A))) ⦄ := by
  have : state a.val = store A := Vector.ext fun i hi => by
    simp only [state, store, Vector.getElem_ofFn]
    rw [← Nat.div_add_mod i 64, ← h _ (by omega) _ (by omega), Nat.div_add_mod, getElem!_pos _ _ (by scalar_tac),
      List.getD_eq_getElem]
  rw [tf_core.keccak.keccak_f, spec_ok]
  exact holds_words (by rw [← this, Array.from_val])

open scoped Standards in
theorem absorbed_iff {s x} : Absorbed s x ↔ 8 * s.position.val = x.length % rate ∧ Holds s.state (partly x) := by
  have e : Standards.Fips202.absorb keccakF 1344 (by decide) x ^^^
      Vector.ofFn (fun i : Fin 1600 => x.getD (x.length / 1344 * 1344 + i) false) = store (partly x) :=
    Vector.ext fun i hi => by
      rw [Standards.getElem_xor, store, Vector.getElem_ofFn, Vector.getElem_ofFn, partly, load_eq _ hi, absorb, rate]
      by_cases c : i < 1344
      · simp [c]
      · simp [c, List.getElem?_eq_none (show x.length ≤ x.length / 1344 * 1344 + i by omega)]
  rw [Absorbed, e, holds_iff, rate]

theorem absorb_spec {s x} (h : Absorbed s x) (d : Slice U8) : s.absorb d ⦃ r => Absorbed r (x ++ bits d.val) ⦄ := by
  unfold hash.Sponge.absorb hash.Sponge.absorb_loop
  refine index_loop _ (fun k s => Absorbed s (x ++ bits (d.val.take k))) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' s hi e h
    obtain ⟨h1, h2⟩ := absorbed_iff.1 h
    have hp : s.position.val < 168 := by simp only [rate] at h1; omega
    simp only [hash.Sponge.absorb_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    step with add_spec s h2 as ⟨t, t1, t2⟩
    step as ⟨q, hq⟩
    rw [List.take_succ_eq_append_getElem (by scalar_tac), ← hb, bits_append, ← List.append_assoc,
      show bits [b] = toBits b.bv by simp [bits]]
    generalize x ++ bits (d.val.take i.val) = y at *
    have l : (toBits b.bv).length = 8 := toBits_length _
    rw [h1] at t2
    split <;> rename_i c <;> rw [UScalar.eq_equiv, hq, t1, show hash.RATE.val = 168 by simp [hash.RATE]] at c
    · have : (y ++ toBits b.bv).length % rate = 0 := by simp only [rate, List.length_append] at h1 ⊢; omega
      step with keccak_spec t2 as ⟨a, ha⟩
      refine ⟨_, rfl, absorbed_iff.2 ⟨this.symm, ?_⟩⟩
      rwa [partly_whole this, absorb_append _ _ (by simp only [rate] at h1 ⊢; omega)]
    · refine (spec_ok _).2 ⟨_, rfl, absorbed_iff.2 ⟨?_, ?_⟩⟩
      · simp only [rate, List.length_append, hq, t1] at h1 ⊢; omega
      · rwa [partly_append _ _ (by simp only [rate] at h1 ⊢; omega)]
  · intro it it' s e h
    simp only [hash.Sponge.absorb_loop.body, e, bind_tc_ok]
    simpa using h

theorem new_spec (b : U8) : hash.Sponge.new b ⦃ r => Absorbed r (toBits b.bv) ⦄ := by
  unfold hash.Sponge.new
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (absorb_spec (x := []) (absorbed_iff.2 ⟨rfl, fun j hj i _ => ?_⟩) _) fun r h => by
    simpa [bits] using h
  rw [partly_nil, getElem!_pos _ _ (by simpa)]; simp [-List.reduceReplicate]

theorem to_bytes_spec (s : hash.Sponge) :
    s.to_bytes ⦃ r => r.val.length = 200 ∧ Holds s.state ((bits r.val).getD · false) ⦄ := by
  unfold hash.Sponge.to_bytes hash.Sponge.to_bytes_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 8 * k ∧
    ∀ j < k, ∀ i < 64, s.state.val[j]!.bv.getLsbD i = (bits r.val).getD (64 * j + i) false) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro k it it' v hk e ⟨h1, h2⟩
    simp only [hash.Sponge.to_bytes_loop.body, e, Std.lift, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨r, hr⟩
    refine ⟨_, rfl, by scalar_tac, fun j hj i hi => ?_⟩
    rw [hr, bits_append, Array.val_to_slice, u64_to_le, getD_append, toBits_getD, length_bits, h1]
    by_cases c : j = k.val
    · subst c
      rw [List.getD_eq_default _ _ (by simp; omega), getElem!_pos _ _ (by scalar_tac), ← hw,
        show 64 * k.val + i - 8 * (8 * k.val) = i by omega, decide_eq_true (by omega)]
      simp
    · rw [h2 j (by omega) i hi, decide_eq_false (by omega)]; simp
  · intro it it' v e h
    simp only [hash.Sponge.to_bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem from_bytes_spec (b : Slice U8) (hb : b.val.length = 200) (n : Usize) : hash.Sponge.from_bytes b n ⦃ r =>
    r.position.val = n.val % 168 ∧ Holds r.state ((bits b.val).getD · false) ⦄ := by
  unfold hash.Sponge.from_bytes hash.Sponge.from_bytes_loop
  refine spec_bind (fill_loop _ (fun j (w : U64) => ∀ i < 64, w.bv.getLsbD i = (bits b.val).getD (64 * j + i) false)
    _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro k it it' x _ hk e _ _
    simp only [hash.Sponge.from_bytes_loop.body, e, Std.lift, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    refine ⟨_, fun i hi => ?_, by rw [hy]⟩
    rw [u64_from_le, ha, bits_take, bits_drop, getLsbD_ofBits, hc]
    simp [hi, List.getElem?_take_of_lt, ← Nat.mul_assoc]
  · intro it it' x e
    simp [hash.Sponge.from_bytes_loop.body, e]
  · rintro a ⟨h, -⟩
    have : hash.RATE.val = 168 := by simp [hash.RATE]
    step as ⟨q, hq⟩
    exact ⟨this ▸ hq, fun j hj => h j (Nat.zero_le _) hj⟩

theorem finish_spec {s x} (h : Absorbed s x) (d : Slice U8) :
    s.finish d ⦃ r => dig r = ofBits 256 (Standards.Fips202.SHAKE128 (x ++ bits d.val) 256).toList ⦄ := by
  unfold hash.Sponge.finish hash.Sponge.Insts.CoreCloneClone.clone
  have : hash.RATE.val = 168 := by simp [hash.RATE]
  simp only [Std.lift, bind_tc_ok, bind_assoc_eq]
  step as ⟨a, ha⟩
  subst ha
  step with absorb_spec h as ⟨s1, h1⟩
  obtain ⟨h1, h2⟩ := absorbed_iff.1 h1
  have hp : s1.position.val < 168 := by simp only [rate] at h1; omega
  step with add_spec s1 h2 as ⟨s2, _, h2⟩
  step as ⟨c, hc⟩
  step with add_spec s2 h2 as ⟨s3, _, h3⟩
  step with keccak_spec h3 as ⟨a, ha⟩
  step with to_bytes_spec as ⟨v, hv, hv'⟩
  refine spec_mono (array_spec _ _ _ (by simp [deref_val, hv])) fun r hr => ?_
  rw [show U8.bv 31#u8 = 31#8 from rfl, show U8.bv 128#u8 = 128#8 from rfl] at ha
  refine ofBits_congr fun i hi => ?_
  rw [getD_shake128 _ h1 hi (by simp only [rate]; omega), hr, deref_val, show 167 = c.val by omega,
    ← Nat.div_add_mod i 64, ← ha _ (by omega) _ (by omega), hv' _ (by omega) _ (by omega), Nat.div_add_mod, bits_take]
  simp [List.getElem?_take_of_lt hi]

end Refine.Mqom.Sponge
