import Refine.RimeEarned.Statement.Kept
import Refine.RimeEarned.Proof.Session.Base
/-! # The check value of a kept rest -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204
set_option linter.unusedSectionVars false
namespace Check
open Basics ControlFlow
theorem unshift (x : BitVec 64) : (x ^^^ x >>> 32) ^^^ (x ^^^ x >>> 32) >>> 32 = x := by
  rw [BitVec.ushiftRight_xor_distrib, ← BitVec.shiftRight_add, BitVec.ushiftRight_eq_zero (n := 32 + 32) (by decide), BitVec.xor_zero,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem stir_eq {c w c' w'} (h : stir c w = stir c' w') : c ^^^ w = c' ^^^ w' := by
  have one : 0x9e3779b97f4a7c15#64 * 0xf1de83e19937733d#64 = 1#64 := by decide
  have e : (c ^^^ w) * 0x9e3779b97f4a7c15#64 = (c' ^^^ w') * 0x9e3779b97f4a7c15#64 := by
    have k := congrArg (fun x : BitVec 64 => x ^^^ x >>> 32) h
    simpa only [stir, unshift] using k
  have := congrArg (· * 0xf1de83e19937733d#64) e
  simpa only [BitVec.mul_assoc, one, BitVec.mul_one] using this
theorem fold_inj (ws : List (BitVec 64)) : ∀ {c c'}, ws.foldl stir c = ws.foldl stir c' → c = c' := by
  induction ws with
  | nil => exact id
  | cons w ws ih => intro _ _ h; rw [List.foldl_cons, List.foldl_cons] at h; exact (BitVec.xor_left_inj w).1 (stir_eq (ih h))
theorem fold_zero (n : ℕ) : (List.replicate n (0 : BitVec 64)).foldl stir 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
theorem set_self {l : List U64} {i m} (h : i < l.length) : (l.set i m)[i]! = m := by simp [h]
theorem set_ne {l : List U64} {i j m} (h : i ≠ j) : (l.set i m)[j]! = l[j]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
theorem sees : CheckSees := by
  refine ⟨fun s s' ws k h => k (BitVec.not_inj.1 (fold_inj ws h)), fun s us vs w w' k h => k ?_, fun s us n k h => k ?_⟩
  · rw [checkOf, checkOf, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons] at h
    exact (BitVec.xor_right_inj _).1 (stir_eq (fold_inj vs h))
  · rw [checkOf, List.foldl_append] at h
    exact fold_inj _ (h.trans (fold_zero n).symm)
variable [rime_earned.Ext]
theorem stir_spec (c w : U64) : process.stir c w ⦃ r => r.bv = stir c.bv w.bv ⦄ := by
  unfold process.stir
  simp only [lift, bind_tc_ok]
  step as ⟨i, _, hi⟩
  simp only [stir, UScalar.bv_xor, hi, core.num.U64.wrapping_mul_bv_eq]
  rfl
/-- A loop over the places of a list folds it. -/
theorem walk {α : Type} [Inhabited α] (l : List α) (g : BitVec 64 → α → BitVec 64) (n : Usize) (hn : n.val = l.length) (c : U64)
    (body : Span × U64 → Result (ControlFlow (Span × U64) U64))
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ x'.bv = g x.bv l[i.val]! ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, c) ⦃ r => r.bv = l.foldl g c.bv ⦄ := by
  refine index_loop body (fun k x => x.bv = (l.take k).foldl g c.bv) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x hi e) fun _ ⟨x', e1, e2⟩ => ⟨x', e1, ?_⟩
    rw [e2, List.take_succ_eq_append_getElem (hn ▸ hi), List.foldl_append, ← h, getElem!_pos l _ (hn ▸ hi)]; rfl
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ k => ⟨x, k, by rw [h, hn, List.take_length]⟩
theorem check_spec (set : U64) (gid) (x : signer.Formed) :
    process.check_of set gid x ⦃ r => r.bv = checkOf set.bv (wordsOf gid x) ⦄ := by
  unfold process.check_of checkOf wordsOf
  simp only [lift, bind_tc_ok, List.foldl_append, List.foldl_flatMap, List.foldl_map]
  refine spec_bind (walk gid.val (fun c v => stir c (BitVec.ofNat 64 v.val)) _ (by simp) _ _ ?_ ?_) fun b hb => ?_
  · intro a it it' c ha e
    simp only [process.check_of_loop0.body, e, lift, bind_tc_ok]
    refine spec_bind (array_index gid a ha) fun v hv => ?_
    have w : (core.convert.num.FromU64U8.from v).bv = BitVec.ofNat 64 v.val := by
      apply BitVec.eq_of_toNat_eq
      have : v.val < 256 := by scalar_tac
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact core.convert.num.FromU64U8.from_val_eq v
    exact spec_bind (stir_spec _ _) fun d' h => (spec_ok _).2 ⟨_, rfl, h.trans (by rw [← hv]; exact congrArg _ w)⟩
  · intro it it' c e
    simp [process.check_of_loop0.body, e]
  refine spec_bind (walk x.rest.val (fun c a => a.val.foldl (fun c v => stir c (BitVec.ofInt 64 v.val)) c) _ (by simp) _ _ ?_ ?_)
    fun c hc => spec_mono (walk x.answer.val (fun c a => a.val.foldl (fun c v => stir c (BitVec.ofInt 64 v.val)) c) _ (by simp) _ _ ?_ ?_)
      fun r hr => by rw [hr, hc, hb]; rfl
  · intro a it it' c ha e
    simp only [process.check_of_loop1.body, e, bind_tc_ok]
    refine spec_bind (walk x.rest.val[a.val]!.val (fun c v => stir c (BitVec.ofInt 64 v.val)) _ (by simp) _ _ ?_ ?_)
      fun c' h => (spec_ok _).2 ⟨_, rfl, h⟩
    · intro p jt jt' d hp e'
      simp only [process.check_of_loop1_loop0.body, e', lift, bind_tc_ok]
      refine spec_bind (vec_index _ a (by simpa using ha)) fun u hu => spec_bind (array_index u p hp) fun v hv => ?_
      exact spec_bind (stir_spec _ _) fun d' h => (spec_ok _).2 ⟨_, rfl, by rw [h, hv, hu]; rfl⟩
    · intro jt jt' d e'
      simp [process.check_of_loop1_loop0.body, e']
  · intro it it' c e
    simp [process.check_of_loop1.body, e]
  · intro a it it' c ha e
    simp only [process.check_of_loop2.body, e, bind_tc_ok]
    refine spec_bind (walk x.answer.val[a.val]!.val (fun c v => stir c (BitVec.ofInt 64 v.val)) _ (by simp) _ _ ?_ ?_)
      fun c' h => (spec_ok _).2 ⟨_, rfl, h⟩
    · intro p jt jt' d hp e'
      simp only [process.check_of_loop2_loop0.body, e', lift, bind_tc_ok]
      refine spec_bind (vec_index _ a (by simpa using ha)) fun u hu => spec_bind (array_index u p hp) fun v hv => ?_
      have w : (IScalar.hcast .U64 (core.convert.num.FromI64I32.from v)).bv = BitVec.ofInt 64 v.val := by
        show BitVec.ofInt 64 (core.convert.num.FromI64I32.from v).val = _
        simp
      exact spec_bind (stir_spec _ _) fun d' h => (spec_ok _).2 ⟨_, rfl, h.trans (by rw [← hu, ← hv]; exact congrArg _ w)⟩
    · intro jt jt' d e'
      simp [process.check_of_loop2_loop0.body, e']
  · intro it it' c e
    simp [process.check_of_loop2.body, e]
theorem copy_eq (f : signer.Formed) : signer.Formed.copy f = ok f := by
  have e {T : Type} (i : core.clone.Clone T) (hc : ∀ x, i.clone x = ok x) (s : Slice (Array T 256#usize)) :
      alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize i) s ⦃ w => w.val = s.val ⦄ :=
    spec_mono (alloc.slice.Slice.to_vec_spec _ s fun t _ => by
      obtain ⟨t', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec i t fun z _ => hc z); exact e) fun w k => by rw [k]; rfl
  have k : signer.Formed.copy f ⦃ (· = f) ⦄ := by
    unfold signer.Formed.copy
    simp only [wipe.Wiped.new, bind_tc_ok]
    refine spec_bind (e _ (fun _ => rfl) _) fun v hv => spec_bind (e _ (fun _ => rfl) _) fun w hw => (spec_ok _).2 ?_
    rw [deref_val] at hv hw
    rw [alloc.vec.Vec.ext _ _ hv, alloc.vec.Vec.ext _ _ hw]
  obtain ⟨_, q, rfl⟩ := spec_imp_exists k
  exact q
theorem kept_spec (k : process.Held) (t : Usize) (set : U64) (gid) (h1 : t.val < k.rests.val.length) (h2 : t.val < 64) :
    process.Held.kept k t set gid ⦃ r => r = if checkOf set.bv (wordsOf gid k.rests.val[t.val]) = (k.checks.val[t.val]'(by simpa using h2)).bv
      then .Ok k.rests.val[t.val] else .Err .Fault ⦄ := by
  unfold process.Held.kept
  step as ⟨z, hz⟩
  rw [copy_eq, bind_tc_ok]
  refine spec_bind (check_spec set gid z) fun c hc => ?_
  step as ⟨d, hd⟩
  simp only [lift, core.hint.black_box, ct.open, bind_tc_ok, decide_eq_true_iff]
  have e : c ^^^ d = 0#u64 ↔ c.bv = d.bv := by
    rw [← BitVec.xor_eq_zero_iff, ← UScalar.bv_xor]
    exact ⟨fun q => by rw [q]; rfl, fun q => UScalar.eq_of_val_eq (by show (c ^^^ d).bv.toNat = _; rw [q]; rfl)⟩
  rw [← hz, ← hd, ← hc]
  by_cases q : c.bv = d.bv
  · rw [if_pos (e.2 q), if_pos q]; exact (spec_ok _).2 rfl
  · rw [if_neg (mt e.1 q), if_neg q]; exact (spec_ok _).2 rfl
theorem got {α β : Type} {m : Result α} {f : α → Result β} {b} (e : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  induction m using Result.cases with
  | ret a => exact ⟨a, rfl, by rwa [bind_tc_ok] at e⟩
  | vis i k => rw [bind_tc_vis] at e; exact absurd e (by simp)
  | div => rw [bind_tc_div] at e; exact absurd e (by simp)
omit [rime_earned.Ext] in
theorem tested : KeptTested := by
  intro _ y gid set a t k r y' ha hk ht lt e
  obtain ⟨la, ek⟩ := List.getElem?_eq_some_iff.1 hk
  unfold process.Process.formed at e
  rw [ha, bind_tc_ok, show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held) y.keys a = ok k by
    obtain ⟨u, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec y.keys a la); simpa [ek] using e] at e
  simp only [bind_tc_ok, ht] at e
  rw [if_pos (by scalar_tac)] at e
  obtain ⟨r', e1, e2⟩ := got e
  cases Result.ok_injective e2
  have h1 : t.val < k.rests.val.length := by
    by_contra c
    unfold process.Held.kept at e1
    obtain ⟨z, e3, -⟩ := got e1
    simp [alloc.vec.Vec.index_usize, List.getElem?_eq_none (Nat.le_of_not_lt c)] at e3
  have h2 : t.val < 64 := by
    by_contra c
    unfold process.Held.kept at e1
    obtain ⟨_, -, e1⟩ := got e1
    obtain ⟨_, -, e1⟩ := got e1
    obtain ⟨_, -, e1⟩ := got e1
    obtain ⟨_, e3, -⟩ := got e1
    simp [Array.index_usize, List.getElem?_eq_none (l := k.checks.val) (i := t.val) (by simpa using Nat.le_of_not_lt c)] at e3
  have s := kept_spec k t set gid h1 h2
  rw [e1, spec_ok] at s
  exact ⟨rfl, _, _, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (by simpa using h2), s⟩
end Check
theorem rests_kept : RestsKept := ⟨Check.tested, Check.sees⟩
end Refine.RimeEarned
