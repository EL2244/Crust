import Refine.MoulinMajorityFull.Proof.PackedGivenCoordinator
import Refine.MoulinMajorityFull.Proof.PackedGivenGaveDefs
open Common Rust Moulin
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset MoulinMajority Refine.MoulinMajorityFull

theorem unread_loop_spec (shows : Slice Reveal) (hb : (lensOf shows.val).sum ≤ Usize.max) :
    packed.given.unread_loop ⟨0#usize, Slice.len shows⟩ shows 0#usize ⦃ c => c.val = (lensOf shows.val).sum ⦄ := by
  unfold packed.given.unread_loop
  refine Turns.span_loop _ (fun p (c : Usize) => c.val = ((lensOf shows.val).take p).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' c hi en I
    have hil : i.val < shows.val.length := by simpa using hi
    simp only [packed.given.unread_loop.body, en, bind_tc_ok]
    step as ⟨s, hs⟩
    simp only [Reveal.len, bind_tc_ok]
    have hle : ((lensOf shows.val).take (i.val + 1)).sum ≤ (lensOf shows.val).sum :=
      List.Sublist.sum_le_sum (List.take_sublist _ _) (by simp)
    have htake : ((lensOf shows.val).take (i.val + 1)).sum = ((lensOf shows.val).take i.val).sum + s.covers.val.length := by
      rw [List.take_add_one, List.sum_append]
      simp [lensOf, List.getElem?_eq_getElem hil, hs]
    have : c.val + (alloc.vec.Vec.len s.covers).val ≤ Usize.max := by simp; omega
    step as ⟨c', hc'⟩
    exact ⟨_, rfl, by rw [hc', I, htake]; simp⟩
  · intro it it' c en I
    simp only [packed.given.unread_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, List.take_of_length_le (by simp [lensOf])]

theorem held_slots_spec (told : Slice field.Fp) (read : alloc.vec.Vec field.Fp) (k a v cover : Usize)
    (x : alloc.vec.Vec field.Fp) (hT : ∀ w ∈ told.val, FpOk w) (hR : ∀ w ∈ read.val, FpOk w) (hx : ∀ w ∈ x.val, FpOk w)
    (hr : k.val * (a.val + v.val) + k.val ≤ read.val.length) (ht : k.val * cover.val + k.val ≤ told.val.length)
    (hl : x.val.length + k.val ≤ Usize.max) :
    packed.given.gave_loop0_loop0_loop0 ⟨0#usize, k⟩ told read k a x v cover ⦃ r => (∀ w ∈ r.val, FpOk w) ∧
      r.val.map fpOf = x.val.map fpOf ++ (List.range k.val).map fun s =>
        (read.val.map fpOf).getD (k.val * (a.val + v.val) + s) 0 + (told.val.map fpOf).getD (k.val * cover.val + s) 0 ⦄ := by
  unfold packed.given.gave_loop0_loop0_loop0
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec field.Fp) => (∀ w ∈ r.val, FpOk w) ∧ r.val.length = x.val.length + p ∧
    r.val.map fpOf = x.val.map fpOf ++ (List.range p).map fun s =>
      (read.val.map fpOf).getD (k.val * (a.val + v.val) + s) 0 + (told.val.map fpOf).getD (k.val * cover.val + s) 0)
    _ _ _ _ (by simp) ⟨hx, by simp, by simp⟩ ?_ ?_
  · intro s it it' r hs en ⟨I1, I2, I3⟩
    have hsk : s.val < k.val := hs
    simp only [packed.given.gave_loop0_loop0_loop0.body, en, bind_tc_ok]
    have h1 : a.val + v.val ≤ Usize.max := by
      have : a.val + v.val ≤ k.val * (a.val + v.val) := Nat.le_mul_of_pos_left _ (by omega)
      scalar_tac
    step as ⟨i, hi⟩
    have h2 : k.val * i.val ≤ Usize.max := by rw [hi]; scalar_tac
    step as ⟨i1, hi1⟩
    have h3 : i1.val + s.val ≤ Usize.max := by rw [hi1, hi]; scalar_tac
    step as ⟨i2, hi2⟩
    have hi2r : i2.val < read.val.length := by rw [hi2, hi1, hi]; omega
    step as ⟨f, hf⟩
    have h4 : k.val * cover.val ≤ Usize.max := by scalar_tac
    step as ⟨i3, hi3⟩
    have h5 : i3.val + s.val ≤ Usize.max := by rw [hi3]; scalar_tac
    step as ⟨i4, hi4⟩
    have hi4t : i4.val < told.val.length := by rw [hi4, hi3]; omega
    step as ⟨f1, hf1⟩
    have gf : FpOk f := hR f (by rw [hf]; exact List.getElem_mem _)
    have gf1 : FpOk f1 := hT f1 (by rw [hf1]; exact List.getElem_mem _)
    step with fp_add_spec f f1 gf gf1 as ⟨f2, gf2, ef2⟩
    have hrl : r.val.length < Usize.max := by omega
    step as ⟨r', er'⟩
    refine ⟨_, rfl, ?_, by rw [er']; simp [I2]; omega, ?_⟩
    · intro w hw; rw [er', List.mem_append] at hw
      rcases hw with hw | hw
      · exact I1 w hw
      · simp at hw; exact hw ▸ gf2
    · rw [er', List.map_append, I3, List.range_succ, List.map_append, List.append_assoc]
      congr 2
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      rw [ef2, hf, hf1]
      have hr2 : k.val * (a.val + v.val) + s.val < read.val.length := by omega
      have ht2 : k.val * cover.val + s.val < told.val.length := by omega
      simp [List.getD_eq_getElem?_getD, hi2, hi1, hi, hi4, hi3, List.getElem?_eq_getElem hr2, List.getElem?_eq_getElem ht2]
  · intro it it' r en I
    simp only [packed.given.gave_loop0_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.1, by simpa using I.2.2⟩

def isSq : Kind → Bool | .Square => true | _ => false
def isMx : Kind → Bool | .Mixed => true | _ => false
theorem kind_eq_square (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Square = ok (isSq a) := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, Kind.read_discriminant, isSq]
theorem kind_eq_mixed (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Mixed = ok (isMx a) := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, Kind.read_discriminant, isMx]

theorem held_values_spec (shows : Slice Reveal) (told : Slice field.Fp) (read : alloc.vec.Vec field.Fp)
    (k a i : Usize) (x : alloc.vec.Vec field.Fp) (hi : i.val < shows.val.length)
    (hT : ∀ w ∈ told.val, FpOk w) (hR : ∀ w ∈ read.val, FpOk w) (hx : x.val = [])
    (hr : k.val * (a.val + (shows.val[i.val]).covers.val.length) ≤ read.val.length)
    (ht : ∀ c ∈ (shows.val[i.val]).covers.val, k.val * c.val + k.val ≤ told.val.length)
    (hl : k.val * (a.val + (shows.val[i.val]).covers.val.length) ≤ Usize.max) :
    packed.given.gave_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len (shows.val[i.val]).covers⟩ shows told read k a i x ⦃ r =>
      (∀ w ∈ r.val, FpOk w) ∧ r.val.map fpOf = heldOf k.val (shows.val[i.val]) a.val (read.val.map fpOf) (told.val.map fpOf) ⦄ := by
  unfold packed.given.gave_loop0_loop0
  set sh := shows.val[i.val] with hsh
  have hn : (alloc.vec.Vec.len sh.covers).val = sh.covers.val.length := by simp
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec field.Fp) => (∀ w ∈ r.val, FpOk w) ∧ r.val.length = k.val * p ∧
    r.val.map fpOf = (List.range p).flatMap fun v => (List.range k.val).map fun s =>
      (read.val.map fpOf).getD (k.val * (a.val + v) + s) 0 + (told.val.map fpOf).getD (k.val * (sh.covers.val.map (·.val)).getD v 0 + s) 0)
    _ _ _ _ (by simp) ⟨by simp [hx], by simp [hx], by simp [hx]⟩ ?_ ?_
  · intro v it it' r hv en ⟨I1, I2, I3⟩
    have hvn : v.val < sh.covers.val.length := by simpa [hn] using hv
    simp only [packed.given.gave_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨s, hs⟩
    have hss : s = sh := hs
    subst hss
    step as ⟨c, hc⟩
    simp only [Std.lift, bind_tc_ok]
    have hcm : c ∈ sh.covers.val := by rw [hc]; exact List.getElem_mem _
    have hcv : (UScalar.cast .Usize c).val = c.val := by simp
    have hkv : k.val * (a.val + v.val) + k.val ≤ read.val.length := by
      have : k.val * (a.val + (v.val + 1)) ≤ k.val * (a.val + sh.covers.val.length) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add k.val a.val (v.val + 1), Nat.mul_add k.val, Nat.mul_one] at this; rw [Nat.mul_add]; omega
    have hlr : r.val.length + k.val ≤ Usize.max := by
      rw [I2]; have : k.val * (v.val + 1) ≤ k.val * (a.val + sh.covers.val.length) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    step with held_slots_spec told read k a v (UScalar.cast .Usize c) r hT hR I1 hkv (by rw [hcv]; exact ht c hcm) hlr
      as ⟨r', g', e'⟩
    refine ⟨_, rfl, g', ?_, ?_⟩
    · have := congrArg List.length e'; simp [I2] at this; rw [this, Nat.mul_add, Nat.mul_one]
    · rw [e', I3, List.range_succ, List.flatMap_append, List.flatMap_singleton, hcv, hc]
      simp [List.getD_eq_getElem?_getD, hvn]
  · intro it it' r en I
    simp only [packed.given.gave_loop0_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.1, ?_⟩
    rw [I.2.2, hn]; rfl

def heldPacks (k : ℕ) (shows : List Reveal) (R T : List Fp) (p : ℕ) : List Bytes :=
  ((heldAll k shows R T).take p).map fun x => pack [(false, x.length)] (ofP fun i => x.getD i 0)

theorem heldOf_length (k : ℕ) (sh : Reveal) (a : ℕ) (R T : List Fp) :
    (heldOf k sh a R T).length = k * sh.covers.val.length := by
  unfold heldOf; rw [List.length_flatMap]; simp [Nat.mul_comm]

theorem startOf_succ (shows : List Reveal) (i : ℕ) (hi : i < shows.length) :
    startOf shows (i + 1) = startOf shows i + (shows[i]).covers.val.length := by
  unfold startOf; rw [List.take_add_one, List.sum_append]
  simp [lensOf, List.getElem?_eq_getElem hi]

theorem startOf_le (shows : List Reveal) (i : ℕ) : startOf shows i ≤ (lensOf shows).sum :=
  List.Sublist.sum_le_sum (List.take_sublist _ _) (by simp)

theorem held_all_spec (shows : Slice Reveal) (told : Slice field.Fp) (read : alloc.vec.Vec field.Fp) (k : Usize)
    (held : alloc.vec.Vec (alloc.vec.Vec U8)) (hh : held.val = [])
    (hT : ∀ w ∈ told.val, FpOk w) (hR : ∀ w ∈ read.val, FpOk w)
    (hr : k.val * (lensOf shows.val).sum ≤ read.val.length) (hk : k.val ≤ 64) (hs : (lensOf shows.val).sum ≤ 2 ^ 22)
    (hks : k.val * (lensOf shows.val).sum ≤ 2 ^ 23)
    (ht : ∀ sh ∈ shows.val, ∀ c ∈ sh.covers.val, k.val * c.val + k.val ≤ told.val.length) :
    packed.given.gave_loop0 ⟨0#usize, Slice.len shows⟩ shows told read k held 0#usize false ⦃ r =>
      r.1.val.map (fun v => bytes v.val) = heldPacks k.val shows.val (read.val.map fpOf) (told.val.map fpOf) shows.val.length ∧
      r.2 = shows.val.any (fun sh => isSq sh.kind) ⦄ := by
  unfold packed.given.gave_loop0
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  refine Turns.span_loop _ (fun p (st : alloc.vec.Vec (alloc.vec.Vec U8) × Usize × Bool) =>
    st.1.val.map (fun v => bytes v.val) = heldPacks k.val shows.val (read.val.map fpOf) (told.val.map fpOf) p ∧
    st.1.val.length = p ∧ st.2.1.val = startOf shows.val p ∧ st.2.2 = (shows.val.take p).any (fun sh => isSq sh.kind))
    _ _ _ _ (by simp) ⟨by simp [hh, heldPacks], by simp [hh], by simp [startOf], by simp⟩ ?_ ?_
  · rintro i it it' ⟨hd, a, sq⟩ hi en ⟨I1, I2, I3, I4⟩
    dsimp only at I1 I2 I3 I4
    have hil : i.val < shows.val.length := by simpa using hi
    have hst := startOf_succ shows.val i.val hil
    have hsl := startOf_le shows.val (i.val + 1)
    simp only [packed.given.gave_loop0.body, en, bind_tc_ok]
    step as ⟨s, hs0⟩
    have hss : s = shows.val[i.val] := hs0
    subst hss
    simp only [Reveal.len, bind_tc_ok]
    have hkn : k.val * (alloc.vec.Vec.len (shows.val[i.val]).covers).val ≤ Usize.max := by
      simp; have := Nat.mul_le_mul_left k.val (show (shows.val[i.val]).covers.val.length ≤ (lensOf shows.val).sum by omega)
      have : k.val * (lensOf shows.val).sum ≤ 2 ^ 23 := hks
      omega
    step as ⟨i1, hi1⟩
    have hra : k.val * (a.val + (shows.val[i.val]).covers.val.length) ≤ read.val.length := by
      rw [I3, ← hst]; exact le_trans (Nat.mul_le_mul_left _ hsl) hr
    have hla : k.val * (a.val + (shows.val[i.val]).covers.val.length) ≤ Usize.max := by
      rw [I3, ← hst]; have : k.val * (lensOf shows.val).sum ≤ 2 ^ 23 := hks
      have := Nat.mul_le_mul_left k.val hsl; omega
    step with held_values_spec shows told read k a i (alloc.vec.Vec.with_capacity field.Fp i1) hil hT hR
      (by simp [alloc.vec.Vec.with_capacity]) hra (ht _ (List.getElem_mem _)) hla as ⟨x, gx, ex⟩
    have hxl : x.val.length = k.val * (shows.val[i.val]).covers.val.length := by
      have := congrArg List.length ex; rw [List.length_map, heldOf_length] at this; exact this
    step with Bits.write_p (s := alloc.vec.Vec.deref x) (n := x.val.length)
      (by simpa [Code.deref_val] using holdsP_goods x.val gx) (by
        have : k.val * (lensOf shows.val).sum ≤ 2 ^ 23 := hks
        have := Nat.mul_le_mul_left k.val (show (shows.val[i.val]).covers.val.length ≤ (lensOf shows.val).sum by omega)
        omega) as ⟨v, hv⟩
    have hpl : hd.val.length < Usize.max := by rw [I2]; scalar_tac
    step as ⟨hd', ehd'⟩
    have hat : a.val + (alloc.vec.Vec.len (shows.val[i.val]).covers).val ≤ Usize.max := by
      simp; rw [I3, ← hst]; have : (lensOf shows.val).sum ≤ 2 ^ 22 := hs; omega
    have hpk : heldPacks k.val shows.val (read.val.map fpOf) (told.val.map fpOf) (i.val + 1) =
        heldPacks k.val shows.val (read.val.map fpOf) (told.val.map fpOf) i.val ++ [bytes v.val] := by
      have hal : i.val < (heldAll k.val shows.val (read.val.map fpOf) (told.val.map fpOf)).length := by simp [heldAll, hil]
      unfold heldPacks
      rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem hal]
      simp only [Option.toList_some, List.map_cons, List.map_nil, hv]
      congr 2
      simp only [heldAll, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hil, Option.elim_some]
      rw [← I3, ← ex, List.length_map]
      congr 1
      funext y; simp [List.getD_eq_getElem?_getD]
    split
    · rename_i hsq
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · rw [ehd', List.map_append, I1, hpk]; rfl
      · rw [ehd', List.length_append, I2]; rfl
      · rw [ha', I3, hst]; simp
      · rw [List.take_add_one, List.getElem?_eq_getElem hil, List.any_append, ← I4, hsq]; simp
    · rename_i hsq
      step as ⟨s2, hs2⟩
      rw [hs2, kind_eq_square, bind_tc_ok]
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · rw [ehd', List.map_append, I1, hpk]; rfl
      · rw [ehd', List.length_append, I2]; rfl
      · rw [ha', I3, hst]; simp
      · rw [List.take_add_one, List.getElem?_eq_getElem hil, List.any_append, ← I4]; simp [hsq]
  · rintro it it' ⟨hd, a, sq⟩ en ⟨I1, I2, I3, I4⟩
    simp only [packed.given.gave_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using I1, by simpa [List.take_of_length_le] using I4⟩
end Refine.MoulinMajorityFull.Packed
