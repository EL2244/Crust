import Refine.Ogive.Proof.Sets.Parts
/-! # Loops over the coefficients of a vector -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly AllRed AllUnder read)
open AllLive.Tie (word fqs)
open Rime.Tie (Sized pair In In1 vz vq pz coef co1 Chal Is65 TrialsAre key dig array_index slice_index vec_index)
open AllLive (shift)
variable {σ T : Type} [Inhabited T]

/-- A loop that writes each coefficient of polynomial l once, and may read it before. -/
theorem row_loop (v : σ → List (Array T 256#usize)) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (l : ℕ) (P : ℕ → T → Prop)
    (s : σ) (hl : l < (v s).length)
    (hs : ∀ (i : Usize) it it' x, i.val < 256 → nextOf it = ok (some i, it') → (v x).length = (v s).length →
      ((v x)[l]!).val[i.val]! = ((v s)[l]!).val[i.val]! →
      body (it, x) ⦃ r => ∃ y u, P i.val u ∧ v y = (v x).set l (((v x)[l]!).set i u) ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, 256#usize⟩, s) ⦃ r => ∃ a, v r = (v s).set l a ∧ ∀ k < 256, P k a.val[k]! ⦄ := by
  refine index_loop body (fun n x => ∃ a, v x = (v s).set l a ∧ (∀ k < n, P k a.val[k]!) ∧ ∀ k, n ≤ k → a.val[k]! = ((v s)[l]!).val[k]!)
    _ _ _ _ (by simp) ⟨(v s)[l]!, by rw [getElem!_pos _ l hl, List.set_getElem_self], by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨a, h1, h2, h3⟩
    have hi : i.val < 256 := hi
    have g : (v x)[l]! = a := by rw [h1, Rime.Tie.get_set _ _ _ _ hl, if_pos rfl]
    refine spec_mono (hs i it it' x hi e (by rw [h1, List.length_set]) (by rw [g, h3 _ le_rfl])) ?_
    rintro _ ⟨y, u, hu, hy, rfl⟩
    have w (k : ℕ) : (a.set i u).val[k]! = if k = i.val then u else a.val[k]! := by
      rw [Array.set_val_eq, Rime.Tie.get_set _ _ _ _ (by simpa using hi)]
    refine ⟨_, rfl, a.set i u, by rw [hy, g, h1, List.set_set], fun k hk => ?_, fun k hk => ?_⟩
    · rw [w]; split_ifs with c
      exacts [c ▸ hu, h2 k (by omega)]
    · rw [w, if_neg (by omega), h3 k (by omega)]
  · rintro it it' x e ⟨a, h1, h2, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, a, h1, h2⟩
/-- The loop over the polynomials around it. -/
theorem rows_loop (v : σ → List (Array T 256#usize)) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → ℕ → T → Prop)
    (n : Usize) (s : σ) (hn : n.val = (v s).length)
    (hs : ∀ (l : Usize) it it' x, l.val < n.val → nextOf it = ok (some l, it') → (v x).length = n.val → (v x)[l.val]! = (v s)[l.val]! →
      body (it, x) ⦃ r => ∃ y a, v y = (v x).set l.val a ∧ (∀ k < 256, P l.val k a.val[k]!) ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => (v r).length = n.val ∧ ∀ l < n.val, ∀ k < 256, P l k ((v r)[l]!).val[k]! ⦄ := by
  refine spec_mono (Rime.Tie.fill_list v body (fun l a => ∀ k < 256, P l k a.val[k]!) _ n s (by simp) hn.le ?_ hd) ?_
  · intro l it it' x _ hl e h1 _ h2
    refine spec_mono (hs l it it' x hl e (h1.trans hn.symm) (h2 _ (.inr le_rfl))) ?_
    rintro _ ⟨y, a, h1, h2, rfl⟩
    exact ⟨y, a, h2, h1, rfl⟩
  · rintro r ⟨h1, h2, -⟩
    exact ⟨h1.trans hn.symm, fun l hl => h2 l (by simp) hl⟩
theorem grid_put (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, h1, h2⟩
  exact ⟨by rw [h1, getElem!_pos], fun y => by rw [h2]; simp⟩
theorem grid_slice_put (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, h1, h2⟩
  exact ⟨by rw [h1, getElem!_pos], fun y => by rw [h2]; simp⟩

variable [X : ogive.Ext]
theorem signed_spec (p : Slice Poly) : group.signed p ⦃ r => r.val.length = p.val.length ∧
    ∀ l < p.val.length, ∀ k < 256, (r.val[l]!).val[k]! = UScalar.hcast .I32 (p.val[l]!).val[k]! ⦄ := by
  unfold group.signed group.signed_loop0
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_array _ (fun _ => rfl) _)) fun z ⟨_, lz⟩ => ?_
  refine spec_mono (rows_loop (·.val) _ (fun l k u => u = UScalar.hcast .I32 (p.val[l]!).val[k]!) _ z lz.symm ?_ ?_) (by simp)
  · intro l it it' x hl e h1 _
    have hl' : l.val < p.val.length := by simpa using hl
    simp only [group.signed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    unfold group.signed_loop0_loop0
    refine spec_bind (row_loop (·.val) _ l.val (fun k u => u = UScalar.hcast .I32 (p.val[l.val]!).val[k]!) x (by omega) ?_ ?_)
      fun y ⟨a, h2, h3⟩ => (spec_ok _).2 ⟨y, a, h2, h3, rfl⟩
    · intro i it it' w hi e h4 _
      simp only [group.signed_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
      refine spec_bind (slice_index p l hl') fun a ha => spec_bind (array_index a i hi) fun u hu => ?_
      refine spec_bind (grid_put w l (by omega)) ?_
      rintro ⟨b, back⟩ ⟨hb, hk⟩
      refine spec_bind (Array.update_spec b i _ (by simpa using hi)) fun c hc => (spec_ok _).2 ?_
      exact ⟨back c, UScalar.hcast .I32 u, by rw [← ha, ← hu], by rw [hk, hc, ← hb], rfl⟩
    · intro it it' w e
      simp [group.signed_loop0_loop0.body, e]
  · intro it it' x e
    simp [group.signed_loop0.body, e]
theorem unsigned_spec (p : Slice SignedPoly) : group.unsigned p ⦃ r => r.val.length = p.val.length ∧
    ∀ l < p.val.length, ∀ k < 256, (r.val[l]!).val[k]! = IScalar.hcast .U32 (p.val[l]!).val[k]! ⦄ := by
  unfold group.unsigned group.unsigned_loop0
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_array _ (fun _ => rfl) _)) fun z ⟨_, lz⟩ => ?_
  refine spec_mono (rows_loop (·.val) _ (fun l k u => u = IScalar.hcast .U32 (p.val[l]!).val[k]!) _ z lz.symm ?_ ?_) (by simp)
  · intro l it it' x hl e h1 _
    have hl' : l.val < p.val.length := by simpa using hl
    simp only [group.unsigned_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    unfold group.unsigned_loop0_loop0
    refine spec_bind (row_loop (·.val) _ l.val (fun k u => u = IScalar.hcast .U32 (p.val[l.val]!).val[k]!) x (by omega) ?_ ?_)
      fun y ⟨a, h2, h3⟩ => (spec_ok _).2 ⟨y, a, h2, h3, rfl⟩
    · intro i it it' w hi e h4 _
      simp only [group.unsigned_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
      refine spec_bind (slice_index p l hl') fun a ha => spec_bind (array_index a i hi) fun u hu => ?_
      refine spec_bind (grid_put w l (by omega)) ?_
      rintro ⟨b, back⟩ ⟨hb, hk⟩
      refine spec_bind (Array.update_spec b i _ (by simpa using hi)) fun c hc => (spec_ok _).2 ?_
      exact ⟨back c, IScalar.hcast .U32 u, by rw [← ha, ← hu], by rw [hk, hc, ← hb], rfl⟩
    · intro it it' w e
      simp [group.unsigned_loop0_loop0.body, e]
  · intro it it' x e
    simp [group.unsigned_loop0.body, e]

/-- Adds weight times x to sum over the integers. -/
theorem add_times_spec (weight : I32) (x sum : rime.arith.Pair) {A B w : ℕ} {y z : Pair} (hw : weight.val = w) (hx : IsVec B x y)
    (hs : IsVec A sum z) (h : A + w * B < 2 ^ 31) : signer.add_times weight x sum ⦃ r => IsVec (A + w * B) r (z + w • y) ⦄ := by
  have word (a b : I32) (ha : |a.val| ≤ A) (hb : |b.val| ≤ B) :
      (core.num.I32.wrapping_add a (core.num.I32.wrapping_mul weight b)).val = a.val + w * b.val ∧ |a.val + w * b.val| ≤ (A + w * B : ℕ) := by
    have m : |(w : ℤ) * b.val| ≤ w * B := by rw [abs_mul, Nat.abs_cast]; gcongr
    have h' : (A : ℤ) + w * B < 2 ^ 31 := by exact_mod_cast h
    rw [abs_le] at ha m
    have e1 : (core.num.I32.wrapping_mul weight b).val = w * b.val := by
      rw [core.num.I32.wrapping_mul_val_eq, hw]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    refine ⟨?_, by rw [abs_le]; push_cast; omega⟩
    rw [core.num.I32.wrapping_add_val_eq, e1]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  obtain ⟨⟨l1, l2⟩, rfl, b1, b2⟩ := hx
  obtain ⟨⟨m1, m2⟩, rfl, c1, c2⟩ := hs
  have small {C : ℕ} {v : List SignedPoly} (hv : In (-C) (C + 1) v) {l k : ℕ} (hl : l < v.length) (hk : k < 256) : |co1 v[l]! k| ≤ C := by
    have := hv _ (Rime.Tie.get_mem hl) k hk; rw [abs_le]; omega
  unfold signer.add_times
  refine spec_bind (parts_spec sum) ?_
  rintro ⟨⟨one, two⟩, back⟩ ⟨p1, p2, p3⟩
  simp only [Std.uncurry_apply_pair] at p1 p2 p3 ⊢
  unfold signer.add_times_loop0 signer.add_times_loop1
  refine spec_bind (rows_loop (·.val) _ (fun l k (u : I32) => u.val = co1 sum.one.val[l]! k + w * co1 x.one.val[l]! k ∧ |u.val| ≤ (A + w * B : ℕ))
    _ one (by simp) ?_ ?_) fun o ⟨o1, o2⟩ => spec_bind (rows_loop (·.val) _
      (fun l k (u : I32) => u.val = co1 sum.two.val[l]! k + w * co1 x.two.val[l]! k ∧ |u.val| ≤ (A + w * B : ℕ)) _ two (by simp) ?_ ?_)
      fun t ⟨t1, t2⟩ => (spec_ok _).2 ?_
  · intro l it it' s hl e h1 h2
    have hl' : l.val < 5 := by simpa [p1, m1] using hl
    simp only [signer.add_times_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    unfold signer.add_times_loop0_loop0
    refine spec_bind (row_loop (·.val) _ l.val (fun k (u : I32) => u.val = co1 sum.one.val[l.val]! k + w * co1 x.one.val[l.val]! k ∧
      |u.val| ≤ (A + w * B : ℕ)) s (by omega) ?_ ?_) fun y ⟨a, h2, h3⟩ => (spec_ok _).2 ⟨y, a, h2, h3, rfl⟩
    · intro i it it' v hi e h4 h5
      simp only [signer.add_times_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift, one_eq]
      refine spec_bind (slice_index v l (by omega)) fun a ha => spec_bind (array_index a i hi) fun u hu =>
        spec_bind (slice_index _ l (by rw [deref_val]; omega)) fun a' ha' => spec_bind (array_index a' i hi) fun u' hu' => ?_
      refine spec_bind (grid_slice_put v l (by omega)) ?_
      rintro ⟨b, back⟩ ⟨hb, hk⟩
      step as ⟨c, hc⟩
      have e1 : u.val = co1 sum.one.val[l.val]! i.val := by rw [hu, ha, h5, h2, p1]; rfl
      have e2 : u'.val = co1 x.one.val[l.val]! i.val := by rw [hu', ha', deref_val]; rfl
      have := word u u' (e1 ▸ small c1 (by omega) hi) (e2 ▸ small b1 (by omega) hi)
      exact ⟨back c, core.num.I32.wrapping_add u (core.num.I32.wrapping_mul weight u'),
        by rw [← e1, ← e2]; exact this.1, by rw [this.1]; exact this.2, by rw [hk, hc, ← hb], rfl⟩
    · intro it it' v e
      simp [signer.add_times_loop0_loop0.body, e]
  · intro it it' s e
    simp [signer.add_times_loop0.body, e]
  · intro l it it' s hl e h1 h2
    have hl' : l.val < 6 := by simpa [p2, m2] using hl
    simp only [signer.add_times_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    unfold signer.add_times_loop1_loop0
    refine spec_bind (row_loop (·.val) _ l.val (fun k (u : I32) => u.val = co1 sum.two.val[l.val]! k + w * co1 x.two.val[l.val]! k ∧
      |u.val| ≤ (A + w * B : ℕ)) s (by omega) ?_ ?_) fun y ⟨a, h2, h3⟩ => (spec_ok _).2 ⟨y, a, h2, h3, rfl⟩
    · intro i it it' v hi e h4 h5
      simp only [signer.add_times_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift, two_eq]
      refine spec_bind (slice_index v l (by omega)) fun a ha => spec_bind (array_index a i hi) fun u hu =>
        spec_bind (slice_index _ l (by rw [deref_val]; omega)) fun a' ha' => spec_bind (array_index a' i hi) fun u' hu' => ?_
      refine spec_bind (grid_slice_put v l (by omega)) ?_
      rintro ⟨b, back⟩ ⟨hb, hk⟩
      step as ⟨c, hc⟩
      have e1 : u.val = co1 sum.two.val[l.val]! i.val := by rw [hu, ha, h5, h2, p2]; rfl
      have e2 : u'.val = co1 x.two.val[l.val]! i.val := by rw [hu', ha', deref_val]; rfl
      have := word u u' (e1 ▸ small c2 (by omega) hi) (e2 ▸ small b2 (by omega) hi)
      exact ⟨back c, core.num.I32.wrapping_add u (core.num.I32.wrapping_mul weight u'),
        by rw [← e1, ← e2]; exact this.1, by rw [this.1]; exact this.2, by rw [hk, hc, ← hb], rfl⟩
    · intro it it' v e
      simp [signer.add_times_loop1_loop0.body, e]
  · intro it it' s e
    simp [signer.add_times_loop1.body, e]
  · have n1 : (Slice.len one).val = 5 := by simp [p1, m1]
    have n2 : (Slice.len two).val = 6 := by simp [p2, m2]
    rw [n1] at o1 o2; rw [n2] at t1 t2
    obtain ⟨q1, q2⟩ := p3 o t
    have g1 (p : Fin (5 * 256)) := o2 (p.val / 256) (by have := p.isLt; omega) (p.val % 256) (by omega)
    have g2 (p : Fin (6 * 256)) := t2 (p.val / 256) (by have := p.isLt; omega) (p.val % 256) (by omega)
    have e : pair (back (o, t)) = pair sum + w • pair x := by
      refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
      · show coef (rime.arith.Pair.one (back (o, t))).val p = coef _ p + w • coef _ p
        rw [q1, nsmul_eq_mul]; exact (g1 p).1
      · show coef (rime.arith.Pair.two (back (o, t))).val p = coef _ p + w • coef _ p
        rw [q2, nsmul_eq_mul]; exact (g2 p).1
    refine isVec_of ⟨by rw [q1]; exact o1, by rw [q2]; exact t1⟩ e (fun p => ?_) fun p => ?_
    · rw [← e]; show |coef (rime.arith.Pair.one (back (o, t))).val p| ≤ _
      rw [q1]; exact (g1 p).2
    · rw [← e]; show |coef (rime.arith.Pair.two (back (o, t))).val p| ≤ _
      rw [q2]; exact (g2 p).2
end Refine.Ogive
