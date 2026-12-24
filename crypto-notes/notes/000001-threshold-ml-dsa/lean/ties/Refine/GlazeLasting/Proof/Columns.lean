import Refine.GlazeLasting.Proof.Trees.Columns
/-! # Names, labels and hashes, and the laws of columns.rs -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (strings label)
open Glaze.Argument (After labelled_after after_string)

theorem le_cast (x : Usize) : le 1 x.val = [byte (UScalar.cast .U8 x)] := by
  rw [le_succ]; simp only [le, List.range_zero, List.map_nil, List.cons.injEq, and_true]
  exact Fin.ext (UScalar.cast_val_eq .U8 x).symm
theorem differ_holds (a : Std.Array U8 64#usize) (b : Slice U8) : columns.differ a b ⦃ r => r.val = 0 ↔ bytes a.val = bytes b.val ⦄ := by
  unfold columns.differ
  have la : a.val.length = 64 := by simp
  dsimp only
  split
  · next h =>
    refine (spec_ok _).2 ⟨fun c => absurd c (by decide), fun c => ?_⟩
    have := congrArg List.length c
    simp at this h; omega
  · next h =>
    have lb : b.val.length = 64 := by simpa using h
    refine spec_bind (Pₘ := fun (o : U8) => o.val = 0 ↔ a.val = b.val) ?_ fun o ho => ?_
    · unfold columns.differ_loop
      refine index_loop _ (fun j (o : U8) => o.val = 0 ↔ a.val.take j = b.val.take j) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' o hi e h1
        have hi : i.val < 64 := hi
        simp only [columns.differ_loop.body, e, bind_tc_ok, lift]
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        refine ⟨_, rfl, ?_⟩
        rw [UScalar.val_or, Nat.or_eq_zero_iff, h1, UScalar.val_xor, Nat.xor_eq_zero_iff, List.take_succ_eq_append_getElem (by omega),
          List.take_succ_eq_append_getElem (by omega), ← hx, ← hy]
        exact ⟨fun ⟨p, q⟩ => by rw [p, UScalar.eq_of_val_eq q], fun p => by
          obtain ⟨p1, p2⟩ := List.append_inj' p rfl
          exact ⟨p1, by cases p2; rfl⟩⟩
      · intro it it' o e h1
        simp only [columns.differ_loop.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp [lb])] at h1
    · simp only [lift, bind_tc_ok]
      step as ⟨r, hr⟩
      rw [hr, bytes_inj, ← ho]; simp

theorem hash_holds [Arith.Laws] (w : Glaze.Words64) (context : Slice U8) (p v : Usize) (s : Slice (Std.Array zq.Zq 31#usize)) (t) (hc : context.length < 2 ^ 32)
    (hs : List.Forall₂ IsCols s.val t) : columns.hash context p v s ⦃ h => bytes h.val = sums (bytes context.val) p.val v.val t ⦄ := by
  unfold columns.hash
  have ls := hs.length_eq
  have big := usize_big
  simp only [lift, bind_tc_ok]
  refine spec_bind (labelled_after _ "glaze-lasting/sums" (by decide) (by decide) (by decide)) fun x hx => ?_
  step with after_string x context hx hc as ⟨x1, h1⟩
  refine spec_bind (after_string x1 _ h1 (by simp)) fun x2 h2 => ?_
  refine spec_bind (Pₘ := fun y => After y "glaze-lasting/sums" (strings (bytes context.val :: (le 1 p.val ++ le 1 v.val) :: t.map fun x => packZ (List.ofFn x)))) ?_ fun y hy => ?_
  · unfold columns.hash_loop
    refine index_loop _ (fun j y => After y "glaze-lasting/sums" (strings (bytes context.val :: (le 1 p.val ++ le 1 v.val) :: (t.take j).map fun x => packZ (List.ofFn x))))
      _ _ _ _ (by simp) (by simpa [strings, le_cast] using h2) ?_ ?_
    · intro i it it' y hi e hy
      have hi : i.val < s.val.length := by simpa using hi
      have c31 := columns_val
      simp only [columns.hash_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨n, hn⟩
      step as ⟨a, ha⟩
      have ca : IsCols a t[i.val] := ha ▸ List.Forall₂.get hs hi (by omega)
      refine spec_bind (Arith.pack_spec a.to_slice _ (show AreZ a.to_slice.val _ from by rw [to_slice_val]; exact ca) (by simp; omega)) fun b hb => ?_
      have hb : bytes (alloc.vec.Vec.deref b).val = packZ (List.ofFn t[i.val]) := by simpa using hb
      refine spec_bind (after_string y _ hy (by have := congrArg List.length hb; simp at this; simp [this])) fun z hz => ?_
      refine (spec_ok _).2 ⟨z, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append]
      rw [hb] at hz
      simpa only [strings, List.flatMap_cons, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_nil, List.append_nil, List.append_assoc] using hz
    · intro it it' y e hy
      simp only [columns.hash_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at hy⟩
  · exact spec_mono (Mldsa.digest64_spec y hy.2) fun r hr => by rw [hr, Mldsa.labelled_eq _ _ hy.1]; rfl

theorem claim : Claim := by
  intro _ w _ S _
  have m : 2 ^ 33 ≤ Usize.max := by have : System.Platform.numBits = 64 := w; simp [Usize.max, Usize.numBits, this]
  refine ⟨fun sid g h u => ?_, fun st sid p v => ?_, fun sid p v => ?_,
    fun f F a t R out y hf ht h1 hy h2 => put_rows_spec hf a ht out h1 hy (by omega),
    fun f F a z t out y hf h1 hz hy h2 => put_cover_spec hf a h1 hz out hy (by omega),
    fun v V k K a x d hv hk hx h => take_rows_spec hv k hk a x hx h, fun v V k K a x d hv hk hx h1 h2 => ?_,
    fun v V r R k K hv hr hk => expected_spec' hv hr hk, fun c p v s t hc hs _ => hash_holds w c p v s t hc hs, differ_holds⟩
  · unfold trees.Names.new
    simp only [lift, bind_tc_ok]
    generalize hs : (Array.make 2#usize [sid.to_slice, _]).to_slice = s
    have ps : Parts 28 s := by subst hs; simp [Parts]
    have es : parts s.val = [bytes sid.val, le 1 g.val ++ le 1 h.val ++ le 1 u.val] := by subst hs; simp [parts, le_cast, le_one]
    step with S.new s (spells "glaze-lasting/node" (by simp)) ps as ⟨a, ha⟩
    step with S.new s (spells "glaze-lasting/mark" (by simp)) ps as ⟨b, hb⟩
    step with S.new s (spells "glaze-lasting/level-pad" (by simp)) ps as ⟨c, hc⟩
    step with S.bytes s (spells "glaze-lasting/tree-check" (by simp)) ps as ⟨d, hd⟩
    rw [es] at ha hb hc hd
    exact ⟨ha, hb, hc, hd⟩
  · unfold columns.session_label
    simp only [lift, bind_tc_ok]
    refine spec_mono (S.new _ (spells "glaze-lasting/session-leaf" (by simp)) (by simp [Parts])) fun x hx => ?_
    simpa [parts, sessionLabel, le_cast] using hx
  · unfold columns.setup_label
    simp only [lift, bind_tc_ok]
    refine spec_mono (S.new _ (spells "glaze-lasting/setup-leaf" (by simp)) (by simp [Parts])) fun x hx => ?_
    simpa [parts, setupLabel, le_cast] using hx
  · unfold columns.Verifier.take_cover
    step as ⟨i, hi⟩
    exact spec_mono (take_spec hv k hk a h1 i (by omega) x hx (by omega)) fun r hr => by rw [hi] at hr; exact hr
end Refine.GlazeLasting.Trees
