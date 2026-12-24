import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.PackedShow
import Rust.MoulinMajorityFull.Funs.PackedProgram
open moulin_majority_full moulin_majority_full.packed.program moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

def flatCov (l : List Reveal) : List ℕ := l.flatMap fun s => s.covers.val.map (·.val)
def entAt (claims covers : List field.Fp) (cv : List ℕ) (j : ℕ) : Moulin.Fp :=
  fpOf (claims.getD j 0#u64) - fpOf (covers.getD (cv.getD j 0) 0#u64)

theorem cast32_val (x : U32) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have hb : x.val < 2 ^ 32 := by scalar_tac
  exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega))

theorem entry_inner (s claims : secret.Secret (alloc.vec.Vec field.Fp))
    (shows : alloc.vec.Vec Reveal) (s1 : Usize) (hs1 : s1.val < shows.val.length)
    (entry : secret.Secret (alloc.vec.Vec field.Fp)) (e0 : ℕ) (he0 : (entry : alloc.vec.Vec field.Fp).val.length = e0)
    (hcl : e0 + (shows.val[s1.val]).covers.val.length ≤ (claims : alloc.vec.Vec field.Fp).val.length)
    (hcv : ∀ v < (shows.val[s1.val]).covers.val.length,
      ((shows.val[s1.val]).covers.val.getD v 0#u32).val < (s : alloc.vec.Vec field.Fp).val.length)
    (hok : (∀ x ∈ (claims : alloc.vec.Vec field.Fp).val, FpOk x) ∧ ∀ x ∈ (s : alloc.vec.Vec field.Fp).val, FpOk x)
    (hent : ∀ x ∈ (entry : alloc.vec.Vec field.Fp).val, FpOk x)
    (hmax : e0 + (shows.val[s1.val]).covers.val.length < Usize.max) (len : Usize) (hlen : len.val = (shows.val[s1.val]).covers.val.length) :
    Packed.schedule_loop1_loop0 { start := 0#usize, «end» := len }
      s shows claims entry s1 ⦃ r => (r : alloc.vec.Vec field.Fp).val.map fpOf =
        (entry : alloc.vec.Vec field.Fp).val.map fpOf ++ (List.range (shows.val[s1.val]).covers.val.length).map
          (fun v => fpOf ((claims : alloc.vec.Vec field.Fp).val.getD (e0 + v) 0#u64) -
            fpOf ((s : alloc.vec.Vec field.Fp).val.getD ((shows.val[s1.val]).covers.val.getD v 0#u32).val 0#u64)) ∧
        (∀ x ∈ (r : alloc.vec.Vec field.Fp).val, FpOk x) ∧
        (r : alloc.vec.Vec field.Fp).val.length = e0 + (shows.val[s1.val]).covers.val.length ⦄ := by
  open Refine.MoulinMajorityFull.Check in
  unfold Packed.schedule_loop1_loop0
  refine Loop.range_loop _ len.val (fun j (w : secret.Secret (alloc.vec.Vec field.Fp)) =>
      (w : alloc.vec.Vec field.Fp).val.map fpOf = (entry : alloc.vec.Vec field.Fp).val.map fpOf ++
        (List.range j).map (fun v => fpOf ((claims : alloc.vec.Vec field.Fp).val.getD (e0 + v) 0#u64) -
          fpOf ((s : alloc.vec.Vec field.Fp).val.getD ((shows.val[s1.val]).covers.val.getD v 0#u32).val 0#u64)) ∧
      (∀ x ∈ (w : alloc.vec.Vec field.Fp).val, FpOk x) ∧
      (w : alloc.vec.Vec field.Fp).val.length = e0 + j) _ _ _ rfl (by simp) ⟨by simp, hent, he0⟩ ?_ ?_
  · rintro v it it' w hv e ⟨hI, hok', hl⟩
    dsimp only
    simp only [Packed.schedule_loop1_loop0.body, e, bind_tc_ok]
    have hv' : v.val < (shows.val[s1.val]).covers.val.length := by omega
    have hc := hcv v.val hv'
    have hcv' : ((shows.val[s1.val]).covers.val[v.val]).val < (s : alloc.vec.Vec field.Fp).val.length := by
      have h2 := hc
      rw [List.getD_eq_getElem _ _ hv'] at h2
      exact h2
    step*
    · rw [f_post]; subst v2_post; exact hok.1 _ (List.getElem_mem _)
    · rw [f1_post]; subst v3_post; exact hok.2 _ (List.getElem_mem _)
    refine ⟨entry1, rfl, ?_, ?_, ?_⟩
    · subst v1 v2 v3
      subst r
      have hidx : (alloc.vec.Vec.len w).val = e0 + v.val := by simp [hl]
      have hfv : f = (claims : alloc.vec.Vec field.Fp).val.getD (e0 + v.val) 0#u64 := by
        rw [List.getD_eq_getElem _ _ (by omega), f_post]
        simp only [hidx]
      have hi1 : i1.val = ((shows.val[s1.val]).covers.val[v.val]).val := by rw [i1_post, cast32_val, i_post]
      have hf1v : f1 = (s : alloc.vec.Vec field.Fp).val.getD ((shows.val[s1.val]).covers.val.getD v.val 0#u32).val 0#u64 := by
        rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hcv', f1_post]
        simp only [hi1]
      rw [entry1_post, List.map_append, hI, List.range_succ, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, f2_post1, hfv, hf1v]
    · intro x hx
      rw [entry1_post] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hok' x hx
      · rw [List.mem_singleton.1 hx]; exact f2_post
    · rw [entry1_post, List.length_append, hl]; simp; omega
  · rintro it w e ⟨hI, hok', hl⟩
    dsimp only
    simp only [Packed.schedule_loop1_loop0.body, e, bind_tc_ok]
    refine ⟨w, rfl, ?_, hok', ?_⟩
    · rw [hI, hlen]
    · rw [hl, hlen]

theorem flatMap_getD' {α β : Type} (l : List α) (g : α → List β) (d : β) {f : ℕ} (hf : f < l.length) (i : ℕ)
    (hi : i < (g l[f]).length) :
    (l.flatMap g).getD (((l.take f).map fun a => (g a).length).sum + i) d = (g l[f]).getD i d := by
  have e : l.flatMap g = (l.take f).flatMap g ++ (g l[f] ++ (l.drop (f + 1)).flatMap g) := by
    conv_lhs => rw [← List.take_append_drop f l, List.drop_eq_getElem_cons hf]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [e, List.getD_append_right _ _ _ _ (by simp [List.length_flatMap]), List.length_flatMap, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hi]
theorem flatCov_take_succ (l : List Reveal) {j : ℕ} (hj : j < l.length) :
    flatCov (l.take (j + 1)) = flatCov (l.take j) ++ (l[j]).covers.val.map (·.val) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  simp only [flatCov, List.flatMap_append, List.flatMap_singleton]
theorem flatCov_take_length (l : List Reveal) (j : ℕ) :
    (flatCov (l.take j)).length = ((l.take j).map fun s => (s.covers.val.map (·.val)).length).sum := by
  simp [flatCov, List.length_flatMap]
theorem flatCov_getD (l : List Reveal) {j : ℕ} (hj : j < l.length) {v : ℕ} (hv : v < (l[j]).covers.val.length) :
    (flatCov l).getD ((flatCov (l.take j)).length + v) 0 = ((l[j]).covers.val.getD v 0#u32).val := by
  rw [flatCov_take_length, flatCov, flatMap_getD' l (fun s => s.covers.val.map (·.val)) 0 hj v (by simpa using hv)]
  simp [List.getElem?_eq_getElem hv]
theorem flatCov_take_le (l : List Reveal) (j : ℕ) : (flatCov (l.take j)).length ≤ (flatCov l).length := by
  simp only [flatCov, List.length_flatMap, List.length_map, ← List.map_take]
  exact ((List.take_sublist j l).map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem entry_outer (s claims : secret.Secret (alloc.vec.Vec field.Fp))
    (shows : alloc.vec.Vec Reveal) (entry : secret.Secret (alloc.vec.Vec field.Fp))
    (hent : (entry : alloc.vec.Vec field.Fp).val = [])
    (hcl : (flatCov shows.val).length ≤ (claims : alloc.vec.Vec field.Fp).val.length)
    (hcv : ∀ x ∈ flatCov shows.val, x < (s : alloc.vec.Vec field.Fp).val.length)
    (hok : (∀ x ∈ (claims : alloc.vec.Vec field.Fp).val, FpOk x) ∧ ∀ x ∈ (s : alloc.vec.Vec field.Fp).val, FpOk x)
    (hmax : (flatCov shows.val).length < Usize.max) :
    Packed.schedule_loop1 { start := 0#usize, «end» := alloc.vec.Vec.len shows } s shows claims entry
      ⦃ r => (r : alloc.vec.Vec field.Fp).val.map fpOf = (List.range (flatCov shows.val).length).map
          (entAt (claims : alloc.vec.Vec field.Fp).val (s : alloc.vec.Vec field.Fp).val (flatCov shows.val)) ∧
        ∀ x ∈ (r : alloc.vec.Vec field.Fp).val, FpOk x ⦄ := by
  unfold Packed.schedule_loop1
  refine Loop.range_loop _ shows.val.length (fun j (w : secret.Secret (alloc.vec.Vec field.Fp)) =>
      (w : alloc.vec.Vec field.Fp).val.map fpOf = (List.range (flatCov (shows.val.take j)).length).map
        (entAt (claims : alloc.vec.Vec field.Fp).val (s : alloc.vec.Vec field.Fp).val (flatCov shows.val)) ∧
      (∀ x ∈ (w : alloc.vec.Vec field.Fp).val, FpOk x) ∧
      (w : alloc.vec.Vec field.Fp).val.length = (flatCov (shows.val.take j)).length) _ _ _ (by simp) (by simp)
      ⟨by simp [hent, flatCov], by simp [hent], by simp [hent, flatCov]⟩ ?_ ?_
  · rintro j it it' w hj e ⟨hI, hok', hl⟩
    dsimp only
    simp only [Packed.schedule_loop1.body, e, bind_tc_ok]
    have hft := flatCov_take_succ shows.val hj
    have hle := flatCov_take_le shows.val (j.val + 1)
    rw [hft] at hle
    simp only [List.length_append, List.length_map] at hle
    step as ⟨s2, hs2⟩
    step with len_spec as ⟨ln, hln⟩
    subst s2
    step with entry_inner s claims shows j hj w _ hl (by omega) (fun v hv => hcv _ (by
        rw [← flatCov_getD shows.val hj hv, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
        hok hok' (by omega) ln hln as ⟨w1, hw1, hok1, hl1⟩
    refine ⟨w1, rfl, ?_, hok1, ?_⟩
    · rw [hw1, hI, hft, List.length_append, List.length_map, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun v hv => ?_
      have hv' := List.mem_range.1 hv
      simp only [Function.comp_apply, entAt, flatCov_getD shows.val hj hv']
    · rw [hl1, hft, List.length_append, List.length_map]
  · rintro it w e ⟨hI, hok', hl⟩
    dsimp only
    simp only [Packed.schedule_loop1.body, e, bind_tc_ok]
    refine ⟨w, rfl, ?_, hok'⟩
    rw [hI, List.take_length]
end Refine.MoulinMajorityFull.Packed
