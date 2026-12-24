import Refine.LargeEngine.Proof.Handed.Pieces
import Refine.LargeEngine.Proof.Framed
/-! Reading columns from a text, and the slices at a holder. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Slices
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (sget vget)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}

theorem vat {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e]
theorem sat {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  rw [e]
theorem filter_succ (p : ℕ → Bool) (n : ℕ) : (List.range (n + 1)).filter p = (List.range n).filter p ++ if p n then [n] else [] := by
  rw [List.range_succ, List.filter_append, List.filter_singleton]; cases p n <;> rfl

/-! ## Columns from a text -/
theorem scatter_snoc (P n c : ℕ) {cols : List ℕ} {v : List (List ℕ)} (h : v.length = cols.length) (y : List ℕ) (a i : ℕ) :
    (scatter P (cols ++ [c]) (.ofLists n (v ++ [y]))).val a i = (scatter P cols (.ofLists n v)).val a i + if a = c then (y.getD i 0 : ℤ) else 0 := by
  simp only [scatter, List.length_append, List.length_singleton, sum_range_succ, ofLists_val]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [List.getD_append _ _ _ _ (mem_range.1 hk), List.getD_append _ _ _ _ (h ▸ mem_range.1 hk)]
  · rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ h.le]
    simp [h, eq_comm]
/-- The planes x are g with len values for each of these columns added from lane a on. -/
def Taken (ρ : Ring) (r : core.result.Result Unit Abort) (src : text.Text) (x : Planes Self (UScalar ty)) (g : Grid) (a len : ℕ) (l : Bits)
    (cols : List ℕ) : Prop := Took r src (takeGrid ρ (bitsOf ρ) cols.length len l) fun v => Holds ρ x (g.addAt a (scatter g.planes cols v))
section
variable {src : text.Text} {x : Planes Self (UScalar ty)} {g : Grid} {l : Bits} {cols : List ℕ}
theorem Taken.nil (hs : Reads src l) (hx : Holds ρ x g) (a len : ℕ) : Taken ρ (.Ok ()) src x g a len l [] :=
  ⟨rfl, hs, hx.congr_int rfl rfl fun c _ i _ => by simp [scatter]⟩
theorem Taken.err {e : Abort} {a len : ℕ} (h : Taken ρ (.Err e) src x g a len l cols) (c : ℕ) : Taken ρ (.Err e) src x g a len l (cols ++ [c]) := by
  simp only [Taken, takeGrid_eq, List.length_append, List.length_singleton, takeLists_succ] at h ⊢
  cases k : takeLists ρ (bitsOf ρ) len l cols.length <;> rw [k] at h
  · exact h
  · cases h.1
theorem take_col (B : base.Base Self (UScalar ty)) [L : Laws B ρ] (a len bits c : Usize) (h : Taken ρ (.Ok ()) src x g a.val len.val l cols)
    (hb : bits.val = bitsOf ρ) (hc : c.val < g.planes) (ha : a.val + len.val ≤ g.count) : Planes.plane_mut B x c ⦃ s back =>
      text.Text.take B src s a len bits ⦃ r src' s' => Taken ρ r src' (back s') g a.val len.val l (cols ++ [c.val]) ⦄ ⦄ := by
  simp only [Taken, takeGrid_eq, List.length_append, List.length_singleton, takeLists_succ] at h ⊢
  cases k : takeLists ρ (bitsOf ρ) len.val l cols.length <;> rw [k] at h
  · cases h
  rename_i z
  obtain ⟨-, hs, hx⟩ := h
  have cap := hx.caps.2
  simp only [addAt_count] at cap
  refine spec_mono (Planes.plane_mut_spec B x _ hx c hc) fun ⟨s, back⟩ ⟨h1, h2⟩ => ?_
  refine spec_mono (Text.take_spec B src _ hs s a len bits (hb ▸ Supply.width ρ) (by omega) (ha.trans h1.room) (by omega) h1.reduced)
    fun ⟨r, src', s'⟩ ⟨_, h⟩ => ?_
  rw [hb] at h
  simp only [Functor.map, Except.map, Bind.bind, Except.bind]
  cases k' : takeValues ρ (bitsOf ρ) len.val z.2 <;> rw [k'] at h
  · exact h.1
  rename_i y
  refine ⟨h.1, h.2.1, (h2 _ (fun i => (g.addAt a.val (scatter g.planes cols (.ofLists len.val z.1))).val c.val i +
    if a.val ≤ i ∧ i < a.val + len.val then (y.1.getD (i - a.val) 0 : ℕ) else 0) (h1.add h.2.2 (fun i _ => ?_) fun i hi _ => if_neg ?_)).congr_int
    rfl rfl fun p _ i _ => ?_⟩
  · split <;> simp
  · simp only [addAt_count] at hi; omega
  · rw [setPlane_val, addAt_val, scatter_snoc _ _ _ (takeLists_ok (v := z.1) (r := z.2) k).1]
    by_cases e : p = c.val <;> by_cases e' : a.val ≤ i ∧ i < a.val + len.val <;> simp [e, e', scatter, add_assoc]
end

/-! ## Left columns -/
theorem left_at {x : supply.Frame} {F : Frame} (h : IsFrame ρ x F) (r : Usize) (hr : r.val < F.others) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) x.left r ⦃ m => ∀ c : Usize, c.val < coords ρ →
      m >>> c ⦃ b => (b &&& 1#u8 = 1#u8 ↔ F.Left ρ (r.val * coords ρ + c.val)) ⦄ ⦄ := by
  have lt : r.val < x.left.val.length := h.length ▸ hr
  rw [vget _ _ lt]
  refine (spec_ok _).2 fun c hc => ?_
  have := coords_le ρ
  have e := h.left r.val hr c.val (by omega)
  rw [Roots.nats_get lt, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at e
  step as ⟨b, hb⟩
  rw [Roots.eq_val, UScalar.val_and, hb, Nat.shiftRight_eq_div_pow]
  simpa [hc] using e
/-- The left columns of holder me. -/
def ownCols (F : Frame) (ρ : Ring) (me n : ℕ) : List ℕ := let place := (me + F.t.n.val - F.start) % F.t.n.val
  (List.range n).filter fun c => F.free ≤ place ∧ F.Left ρ ((place - F.free) * coords ρ + c)
theorem frame_take (B : base.Base Self (UScalar ty)) [L : Laws B ρ] {f : supply.Frame} {F : Frame} (hf : IsFrame ρ f F) (ok : F.Ok ρ)
    (me a len : Usize) (hme : me.val < F.t.n.val) {src : text.Text} {l : Bits} (hs : Reads src l) {x : Planes Self (UScalar ty)} {g : Grid}
    (hx : Holds ρ x g) (hg : g.planes = coords ρ) (ha : a.val + len.val ≤ g.count) :
    supply.Frame.take B f (F.t, me) (a, len) src x ⦃ r src' x' => Taken ρ r src' x' g a.val len.val l (ownCols F ρ me.val (coords ρ)) ⦄ := by
  have := Supply.sizes ok.1
  obtain ⟨-, e₁, e₂⟩ := hf.head
  obtain ⟨bits, eb, hb⟩ := Frames.bits_ok ρ
  unfold supply.Frame.take
  refine spec_bind (Frames.Frame.rank_spec f F.t me (e₁ ▸ ok.2.2) (by omega)) fun o ho => ?_
  rw [e₁, e₂] at ho
  have lt := Nat.mod_lt (me.val + F.t.n.val - F.start) (by omega : 0 < F.t.n.val)
  unfold ownCols
  generalize (me.val + F.t.n.val - F.start) % F.t.n.val = place at ho lt
  cases o with
  | none =>
    have : ¬ F.free ≤ place := by simpa using ho
    simpa [this] using Taken.nil hs hx _ _
  | some rank =>
    obtain ⟨le, hr⟩ : F.free ≤ place ∧ rank.val = place - F.free := by simpa using ho
    unfold supply.Frame.take_loop
    simp only [le, true_and, ← hr]
    refine index_loop _ (fun c (s : text.Text × Planes _ _ × core.result.Result Unit Abort) => Taken ρ s.2.2 s.1 s.2.1 g a.val len.val l
      ((List.range c).filter fun c => F.Left ρ (rank.val * coords ρ + c))) _ _ _ _ (by simp) (Taken.nil hs hx _ _) ?_ ?_
    · rintro c it it' ⟨u, y, good⟩ hc nx h
      rw [hx.planes] at hc
      simp only [supply.Frame.take_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, filter_succ, L.ring, eb]
      rcases good with ⟨⟨⟩⟩ | e <;> simp only [core.result.Result.is_ok, bind_tc_ok, if_true, Bool.false_eq_true, if_false]
      · refine spec_bind (left_at hf rank (by rw [Frame.others]; omega)) fun m hm => spec_bind (hm c (hg ▸ hc)) fun b hb' => ?_
        simp only [lift, bind_tc_ok, ← hb', decide_eq_true_eq]
        split
        · refine spec_bind (take_col B a len bits c h hb hc ha) fun ⟨s, back⟩ h => ?_
          simp only [Std.uncurry_apply_pair] at h ⊢
          exact spec_bind h fun ⟨r, u', s'⟩ h => (spec_ok _).2 ⟨(_, _, _), rfl, h⟩
        · exact (spec_ok _).2 ⟨(_, _, _), rfl, by rwa [List.append_nil]⟩
      · refine (spec_ok _).2 ⟨(_, _, _), rfl, ?_⟩
        split
        · exact h.err _
        · rwa [List.append_nil]
    · rintro it it' ⟨u, y, good⟩ nx h
      simp only [supply.Frame.take_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hx.planes, hg] at h⟩

end Refine.LargeEngine.Proof.Slices
