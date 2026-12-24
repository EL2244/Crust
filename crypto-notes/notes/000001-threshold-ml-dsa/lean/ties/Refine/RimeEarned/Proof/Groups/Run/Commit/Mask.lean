import Refine.RimeEarned.Proof.Groups.Run.Commit.Tests
/-! # The opening of round 3 -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn.Cm
variable {x : groups.run.KeyGen} {u : Run}
/-- The opening, on the image t. -/
def openingOf (u : Run) (t : ℕ → ℤ) : Bytes := packed 23 u.d.ρ.k (fun p => (t p + (u.others.map fun j =>
  (if u.k.i < j then 1 else -1) * kept (u.maskFlow j) 23 q p).sum) % q) ++ u.draw 3 0 32
omit [rime_earned.Ext] in
theorem vec_from_mut {T : Type} (v : alloc.vec.Vec T) (i : Usize) (hi : i.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨i⟩
      ⦃ s back => s.val.length = v.val.length - i.val ∧ ∀ t, (back t).val = v.val.setSlice! i.val t.val ⦄ := by
  simp only [alloc.vec.Vec.index_mut]
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨i⟩ v.slice hi) fun ⟨s, back⟩ ⟨_, t2, t3⟩ => ?_
  dsimp only at t2 t3
  exact (spec_ok _).2 ⟨t2, fun t => by show (back t).val = _; rw [t3]; rfl⟩
theorem contribution_call (h : Paired x u) (hr : bytes x.run.val = u.run) (ho : bytes x.rho.val = u.rho) (v : Slice SignedPoly) {a}
    (hv : Holds 15 v.val a) (ha : Within 3840 (2 ^ 15) a) : groups.run.KeyGen.contribution x v
      ⦃ (Gives (fun r t => bytes r.val = openingOf u t ∧ r.val.length = 5920) · (image u.d.ρ u.rho a)) ⦄ := by
  have := @usize_big
  have p := h.party
  have k8 := h.desc.cls.three.nums.2.2.1
  unfold groups.run.KeyGen.contribution
  rw [← bind_pure (image _ _ _), ← ho]
  refine spec_bind (image_spec h.desc.cls x.rho v hv fun c hc => (ha c hc).trans (by norm_num)) fun r hr' =>
    try_gives hr' (fun _ => cm_residual _) fun t T ⟨ht, hq⟩ _ => spec_bind (n_call h.desc) fun n ⟨hn, lo, hi⟩ => ?_
  step as ⟨m, hm⟩
  have lt : (alloc.vec.Vec.len t).val = 8 := by rw [vec_len_val]; exact ht.1
  generalize alloc.vec.Vec.len t = k at lt
  let S (n : ℕ) (c : ℕ) : ℤ := T c + (((List.range n).map (other u.k.i)).map fun j =>
    (if u.k.i < j then 1 else -1) * kept (u.maskFlow j) 23 q c).sum
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec (Array U8 64#usize) × alloc.vec.Vec Poly => y.1 = x.roots ∧
    Words 8 y.2.val fun c => S (u.d.ρ.N - 1) c % q) ?_ ?_
  · unfold groups.run.KeyGen.contribution_loop
    refine index_loop _ (fun b (y : alloc.vec.Vec (Array U8 64#usize) × alloc.vec.Vec Poly) => y.1.val = x.roots.val ∧
      Words 8 y.2.val fun c => S b c % q) _ _ _ _ (by simp) ⟨rfl, ht.1, fun c hc => ?_⟩ ?_ ?_
    · rintro b it it' ⟨w, y⟩ hb e ⟨a1, a2⟩
      dsimp only at a1 a2
      have hb : b.val < u.d.ρ.N - 1 := by omega
      have o := other_lt (i := u.k.i) hb
      unfold groups.run.KeyGen.contribution_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (hk_spec _ "mask" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
        spec_bind (pair_call _ (by show x.i.val < 32; omega) b (by omega)) fun g hg => spec_bind (named_call g) fun nm hnm =>
        spec_bind (h1.with _) fun x2 h2 => spec_bind (vec_index w b (by rw [a1, h.roots.1]; exact hb)) fun rt hrt =>
        spec_bind (h2.with _) fun x3 h3 => ?_
      replace hg : g.val = 2 ^ u.k.i ||| 2 ^ other u.k.i b.val := p.1 ▸ hg
      simp only [List.nil_append, List.cons_append, Array.val_to_slice, hnm, hg, h.salt, hrt, a1, h.roots.2 _ hb] at h3
      step as ⟨i3, e3, _⟩
      have e3 : i3.val = 2 ^ 23 := by rw [e3]; simp [U32.size, U32.numBits]
      step as ⟨i4, e4⟩
      have eq : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
      have rich := ((all_others p.2).1 h.ends _ hb).2.2
      refine spec_bind (below_call h3 i4 mldsa.ring.Q 23 (by norm_num) (by omega) (by rw [eq]; decide) k (by omega)
        (by rw [k8] at rich; rw [eq, lt]; exact rich)) fun z hz => ?_
      rw [eq, lt] at hz
      refine spec_bind (add_all_call _ _ a2 (by rw [deref_val]; exact hz.1) hz.2 _ (if u.k.i < other u.k.i b.val then 1 else -1) ?_)
        fun s hs => (spec_ok _).2 ⟨_, rfl, a1, ?_⟩
      · refine if_congr ?_ rfl rfl
        rw [decide_eq_true_iff, ← p.1]
        show _ ↔ x.i.val ≤ b.val
        unfold other; split_ifs <;> omega
      · refine (congrArg (Words 8 s.val) (funext fun c => ?_)).mp hs
        simp only [S, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc]; rfl
    · rintro it it' ⟨w, y⟩ e ⟨a1, a2⟩
      unfold groups.run.KeyGen.contribution_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, alloc.vec.Vec.ext _ _ a1, by rwa [hm, hn] at a2⟩
    · have := ht.2 c hc
      show _ = S 0 c % q
      simp only [S, List.range_zero, List.map_nil, List.sum_nil, add_zero]
      rw [this, Int.emod_eq_of_lt (by rw [← this]; positivity) (hq c hc)]
  rintro ⟨w, y⟩ ⟨rfl, hy⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (opening_len_call h.desc) fun l hl => ?_
  step as ⟨z, hz, lz⟩
  have lz : z.val.length = 5920 := hl ▸ lz
  simp only [wipe.Wiped.new, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, whole_index]
  refine spec_bind (pack_call (alloc.vec.Vec.deref y) (by rw [deref_val]; exact hy)
    (fun p _ => (Int.emod_lt_of_pos _ (by decide)).trans (by decide)) z.slice 0#usize (by show 0 + 5888 ≤ z.val.length; omega)) fun s hs => ?_
  have ls : s.val.length = 5920 := hs.length.trans lz
  step as ⟨i, hi⟩
  · simp [ls]
  have hi : i.val = 5888 := by simpa [ls] using hi
  refine spec_bind (vec_from_mut _ i (by rw [vec_mk_val]; omega)) fun ⟨s3, back⟩ ⟨b1, b2⟩ =>
    spec_bind (draw_call _ _ _ _ (by simp)) fun d hd => ?_
  rw [vec_mk_val] at b1 b2
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [Slice.length]; omega)) fun s5 q5 => (spec_ok _).2 ?_
  have e : (back s5).val = s.val.take 5888 ++ d.val := by
    rw [b2, q5, hi, setSlice_fit _ _ _ (by simp; omega), List.drop_of_length_le (by simp; omega), List.append_nil, Array.val_to_slice]
  refine ⟨?_, by rw [e]; simp; omega⟩
  have := hs.take
  rw [packed_length _ _ _ (by norm_num)] at this
  rw [e, bytes_append, this, hd, openingOf, k8, Run.others, others_eq p.2]
  show _ ++ first (Hk "draw" [bytes x.run.val, _, _]) _ = _
  rw [hr]; rfl
end Rn.Cm
end Refine.RimeEarned.Groups
