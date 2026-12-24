import Refine.LargeEngine.Proof.Fitted.Huge
import Refine.LargeEngine.Proof.Framed.New
/-! # A new fit -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring} {F : Frame} {x : supply.Frame}

theorem square_rows (h : IsFrame ρ x F) (v : Valid F.t) (inf : F.Informed ρ) {w n : Usize} (hw : w.val = coords ρ) (hn : n.val = (F.extra ρ).length)
    {rest : alloc.vec.Vec Element} (lr : rest.len.val = F.others) {m : base.Matrix} (hm : IsMat ρ m (F.onColumns ρ (F.unknown ρ)))
    (high : m.high.val = []) {s : alloc.vec.Vec U64} (hs : Cells ρ (n.val * n.val) s.val 0) (n' : Usize) (hn' : n'.val = n.val) :
    supply.Fit.new_loop1 ⟨0#usize, n'⟩ F.κ x.extra w rest m n s ⦃ r => r.val.length = n.val * n.val ∧
      ∀ i < n.val, ∀ c < n.val, IsScalar ρ r.val[i * n.val + c]! ((F.square ρ).val i c) ⦄ := by
  have big := @usize_big
  have := sizes v
  have caps := hm.caps
  have cols : (F.onColumns ρ (F.unknown ρ)).cols = n.val := (hn.trans inf.length).symm
  have := Gauss.square_lt (cols ▸ caps.2)
  unfold supply.Fit.new_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = n.val * n.val ∧ ∀ i < n.val, ∀ c < n.val,
    IsScalar ρ r.val[i * n.val + c]! (if i < k then (F.square ρ).val i c else 0)) _ _ _ _ (by simp)
    ⟨hs.1, fun i hi c hc => hs.at (index_lt hi hc)⟩ ?_ ?_
  · rintro k it it' s hk nx ⟨p1, p2⟩
    rw [hn'] at hk
    obtain ⟨l, e, l1, l2⟩ := extra_at h (hn ▸ hk)
    simp only [supply.Fit.new_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget x.extra k l, kind_eq]
    rw [unc]
    generalize x.extra.val[k.val]!.1 = r at e l1 ⊢
    generalize x.extra.val[k.val]!.2 = c at e l2 ⊢
    have l3 := succ_mul_le (n := n.val) hk
    have l4 : r.val * coords ρ + c.val < (F.onColumns ρ (F.unknown ρ)).rows := index_lt l1 l2
    have copy (nc : ¬ F.Cover r.val) : (do
        let i4 ← k * n
        let i5 ← k + 1#usize
        let i6 ← i5 * n
        let (a, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) s ⟨i4, i6⟩
        let i7 ← r * w
        let i8 ← i7 + c
        let s1 ← base.Matrix.row m i8
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 a s1
        ok (cont (it', back s2)) : Result (ControlFlow (Span × alloc.vec.Vec U64) (alloc.vec.Vec U64))) ⦃ z => ∃ s', z = cont (it', s') ∧
          s'.val.length = n.val * n.val ∧ ∀ i < n.val, ∀ c < n.val,
            IsScalar ρ s'.val[i * n.val + c]! (if i < k.val + 1 then (F.square ρ).val i c else 0) ⦄ := by
      refine spec_bind (Usize.mul_spec (by omega)) fun i4 e4 => spec_bind (Usize.add_spec (by simp; omega)) fun i5 e5 => ?_
      have e5 : i5.val * n.val = k.val * n.val + n.val := by rw [e5]; simp [Nat.succ_mul]
      refine spec_bind (Usize.mul_spec (by omega)) fun i6 e6 => spec_bind (alloc.vec.Vec.index_mut_Range_spec s ⟨i4, i6⟩
        ((UScalar.le_equiv ..).2 (by dsimp only; omega)) (by simp; omega)) fun ⟨a, back⟩ ⟨_, la, eb⟩ =>
        spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i7 e7 => ?_
      rw [hw] at e7
      refine spec_bind (Usize.add_spec (by omega)) fun i8 e8 => spec_bind (Matrix.row_spec m _ hm i8 (by omega)) fun row er => ?_
      have lrow : row.val.length = n.val := by rw [er, hm.row_length (by omega), cols]
      have hrow : IsRow ρ row.val _ := er ▸ hm.row (fun _ => high) (r := i8.val) (by omega)
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ a row (by simp at la ⊢; omega)) fun b e' => ?_
      rw [e']
      refine (spec_ok _).2 ⟨_, rfl, by simp [eb, p1], fun i hi d hd => ?_⟩
      rw [show (back row).val = s.val.setSlice! i4.val row.val by rw [eb]; exact alloc.vec.Vec.from_val .., List.getElem!_eq_getElem?_getD]
      rcases lt_trichotomy i k.val with t | rfl | t
      · have := succ_mul_le (n := n.val) t
        rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega), ← List.getElem!_eq_getElem?_getD, if_pos (by omega)]
        simpa [t] using p2 i hi d hd
      · rw [List.setSlice!_getElem?_middle _ _ _ _ (by omega), ← List.getElem!_eq_getElem?_getD, if_pos (by omega), e4, Nat.add_sub_cancel_left]
        simpa only [Frame.square, e, Frame.row, if_neg nc, e8, e7] using hrow.bang (lrow ▸ hd)
      · have := succ_mul_le (n := n.val) t
        rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega), ← List.getElem!_eq_getElem?_getD, if_neg (by omega)]
        simpa [Nat.not_lt.2 t.le] using p2 i hi d hd
    by_cases gate : F.κ = .Gate
    · rw [decide_eq_true gate, if_pos rfl]
      refine spec_bind (Usize.add_spec (by simp; omega)) fun i2 e2 => ?_
      split
      · rename_i t
        have cover : F.Cover r.val := ⟨gate, by rw [← lr, ← t, e2]; rfl⟩
        have l5 : c.val < n.val := by simpa [hn, inf.length, Frame.unknown, gate, unknowns] using l2
        refine spec_bind (Usize.mul_spec (by omega)) fun i4 e4 => spec_bind (Usize.add_spec (by omega)) fun i5 e5 => ?_
        simp only [vmut s i5 (by omega), bind_tc_ok, Std.uncurry_apply_pair]
        refine (spec_ok _).2 ⟨_, rfl, by simpa using p1, fun i hi d hd => ?_⟩
        rw [alloc.vec.Vec.set_val_eq, bang_set _ (by omega), e5, e4]
        have old := p2 i hi d hd
        by_cases t : i = k.val
        · subst t
          simp only [Frame.square, e, Frame.row, if_pos cover, Nat.lt_succ_self, if_true, Nat.add_left_cancel_iff]
          split
          exacts [scalar_one ρ, by simpa using old]
        · rw [if_neg fun z => t (by rw [← block_div i hd, z, block_div _ l5]), if_congr (show i < k.val + 1 ↔ i < k.val by omega) rfl rfl]
          exact old
      · rename_i t
        exact copy fun z => t ((eq_val _ _).2 (by rw [e2, lr, ← z.2]; rfl))
    · rw [decide_eq_false gate, if_neg (by simp)]
      exact copy fun z => gate z.1
  · rintro it it' s nx ⟨p1, p2⟩
    simp only [supply.Fit.new_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p1, fun i hi c hc => by simpa [hn', hi] using p2 i hi c hc⟩
theorem given_tame (ne : ρ ≠ .Huge) (h : InUse F.t ρ F.κ) : F.given ρ = [] ∨
    ∃ s, Tame F.t ρ (.Wire s) ∧ slotsOf F.t (.Wire s) = slotsOf F.t F.κ ∧ F.given ρ = unknowns F.t ρ (.Wire s) [] := by
  have lanes : Tame F.t ρ (.Wire .Lanes) := ⟨fun e => absurd e ne, nofun, nofun⟩
  unfold Frame.given
  split
  · rename_i s e
    exact .inr ⟨s, tame_of (by rwa [e] at h), by rw [e]; rfl, rfl⟩
  · rename_i e
    exact .inr ⟨_, lanes, by simp [e, slotsOf, Single], rfl⟩
  · rename_i e
    exact .inr ⟨_, lanes, by simp [e, slotsOf, Single], rfl⟩
  · exact .inl rfl
theorem fit_new [L : Laws B ρ] (ok : F.Ok ρ) (inf : F.Informed ρ) (start : Usize) (hs : start.val = F.start) :
    supply.Fit.new B F.t F.κ start ⦃ r => IsFit ρ r F ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  obtain ⟨s, es, e⟩ := slots_ok F.κ F.t
  have big := @usize_big
  have v := ok.1
  have := sizes v
  have ln := Informs.nodes_length (σ := ρ) (F := F)
  have tame := tame_of ok.2.1
  unfold supply.Fit.new
  simp only [L.ring, ew, bind_tc_ok, Ring.eq_eq, kind_eq, es]
  refine spec_bind (frame_new ok inf start hs) fun x h => ?_
  by_cases ne : ρ = .Huge
  · subst ne
    rw [decide_eq_true rfl, if_pos rfl]
    exact huge_spec h ok inf
  rw [decide_eq_false ne, if_neg (by simp)]
  refine spec_bind (nodes_spec h.head v ok.2.2) ?_
  rintro ⟨nodes, rest⟩ ⟨hl, hr⟩
  have lr : rest.len.val = F.others := by simpa using (elems_length hr).trans rest_length
  have ll : nodes.len.val = (F.nodes ρ).length := by simpa using elems_length hl
  refine spec_bind (points.lagrange_spec B ne _ _ _ _ (by simpa using hl) (by simpa using hr) (by omega) (by rw [rest_length]; omega))
    fun all hA => ?_
  refine spec_bind (Pₘ := fun r => AreElems ρ r.val ([] ++ (List.range rest.len.val).flatMap fun r =>
    (List.range F.free).map fun i => F.weight ρ r (slotsOf F.t F.κ + i))) ?_ fun free hfree => ?_
  · unfold supply.Fit.new_loop0
    refine flat_loop _ _ _ _ _ _ .nil (fun i it it' y hi nx hy => ?_) fun it it' y nx => ?_
    all_goals simp only [supply.Fit.new_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    · refine free_turn _ (fun a => ?_) v hA ll e (lr ▸ hi) hy
      obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl)
      exact e
    · exact (spec_ok _).2 rfl
  rw [lr, List.nil_append] at hfree
  refine spec_bind (Pₘ := fun r => r.1 = F.t ∧ AreElems ρ r.2.val (F.last ρ)) ?_ ?_
  · unfold Frame.last
    by_cases g : F.κ = .Gate
    · rw [decide_eq_true g, if_pos rfl, if_pos g]
      refine spec_bind (Usize.sub_spec (by simp; omega)) fun i ⟨ei, _⟩ => spec_bind (holder_of h ok i (by omega)) fun j hj =>
        spec_bind (weights_spec v ne j (hj ▸ holder_lt v _)) fun l hl => (spec_ok _).2 ⟨rfl, by rwa [hj, ei] at hl⟩
    · rw [decide_eq_false g, if_neg g]; exact (spec_ok _).2 ⟨rfl, .nil⟩
  rintro ⟨_, last⟩ ⟨rfl, hla⟩
  have lanes : supply.Kind.unknowns B (.Wire .Lanes) F.t last.deref ⦃ r => AreUnknowns ρ r.val (unknowns F.t ρ (.Wire .Lanes) []) ⦄ :=
    unknowns_spec (κ := .Wire .Lanes) v ⟨fun e => absurd e ne, nofun, nofun⟩ _ _ nofun
  refine spec_bind (Pₘ := fun r => r.1 = F.κ ∧ AreUnknowns ρ r.2.val (F.given ρ)) ?_ ?_
  · have use := ok.2.1
    unfold Frame.given
    generalize F.κ = κ at use ⊢
    rcases κ with k | k | k | _
    · exact (spec_ok _).2 ⟨rfl, .nil⟩
    · exact spec_bind (unknowns_spec v (tame_of (κ := .Wire k) use) _ [] nofun) fun _ h => (spec_ok _).2 ⟨rfl, h⟩
    · cases k
      · exact spec_bind lanes fun _ h => (spec_ok _).2 ⟨rfl, h⟩
      · exact spec_bind ((spec_ok _).2 rfl) fun _ h => (spec_ok _).2 ⟨rfl, h ▸ .nil⟩
    · exact spec_bind lanes fun _ h => (spec_ok _).2 ⟨rfl, h⟩
  rintro ⟨_, given⟩ ⟨rfl, hg⟩
  have columns {l : alloc.vec.Vec (alloc.vec.Vec (Usize × Element))} {U} (hu : AreUnknowns ρ l.val U) (cap : U.length ≤ 2048)
      (lt : ∀ u ∈ U, ∀ e ∈ u, e.1 < slotsOf F.t F.κ) : supply.columns B all.deref (rest.len, nodes.len) l.deref ⦃ r =>
        IsMat ρ r (F.onColumns ρ U) ∧ r.high.val = [] ⦄ := by
    refine spec_mono (columns_spec (A := weightTable (F.nodes ρ) (restOf F ρ)) ne (by simpa using hA) _ _
      (by rw [weightTable_length, rest_length, lr, ll]) (by omega) (by omega)
      (by simpa using hu) cap fun u hu e he => by have := lt u hu e he; omega) fun r ⟨h1, h2⟩ => ⟨?_, h2⟩
    rw [lr, ll] at h1
    exact h1.congr rfl rfl fun r hr c hc => columnsOf_val (fun u hu e he => by have := lt u hu e he; omega) hr hc
  have cap : (F.unknown ρ).length ≤ 2048 := unknowns_le v tame _
  have le : x.extra.len.val = (F.extra ρ).length := by simp [← h.extra]
  have len := inf.length
  refine spec_bind (columns hg ?_ ?_) fun values ⟨hv, _⟩ => spec_bind (unknowns_spec v tame _ (F.last ρ) fun g =>
    ⟨by simpa using hla, by simp [Frame.last, g, weightsOf, slotsAt]⟩) fun us hu => spec_bind (columns hu cap (unknowns_slot tame _))
    fun m ⟨hm, high⟩ => spec_bind (Matrix.new_spec _ _ (by omega) (by omega)) fun sq ⟨hsq, sh⟩ => ?_
  · rcases given_tame ne ok.2.1 with e | ⟨s, t, -, e⟩ <;> rw [e]
    exacts [by simp, unknowns_le v t _]
  · rcases given_tame ne ok.2.1 with e | ⟨s, t, e', e⟩ <;> rw [e]
    exacts [by simp, e' ▸ unknowns_slot t _]
  have hsq := hsq ρ
  have sc : sq.cols.val = x.extra.len.val := hsq.cols
  refine spec_bind (square_rows h v inf hw (sc.trans le) lr hm high (sc ▸ cells_of_zero hsq sh) sq.rows (hsq.rows.trans sc.symm))
    fun a ⟨a1, a2⟩ => ?_
  rw [sc, le] at a1 a2
  refine spec_bind (Matrix.inverse_spec B _ (F.square ρ) (isMat_of_entries (m := { sq with «at» := a }) (hsq.rows.trans le) (sc.trans le)
    ⟨(len.trans_le cap).trans_lt (by norm_num), (len.trans_le cap).trans_lt (by norm_num)⟩ a1 sh a2) ne rfl) fun o ho => ?_
  rcases o with _ | solve
  · exact absurd inf.unit ho
  simp only [core.option.Option.expect, Result.ofOption, bind_tc_ok]
  exact spec_bind (points.expand_spec B ne _ _ _ (by simpa using hfree) (by rw [h.head.2.2]; omega) (by rw [h.head.2.2]; omega)
    (by rw [fromFree_list, h.head.2.2]; simp) (by rw [fromFree_list, h.head.2.2, Nat.mul_div_cancel _ (by omega)]; omega)) fun f hf =>
    (spec_ok _).2 ⟨h, by rw [h.head.2.2] at hf; exact hf.1, hv, hm, ho.2.1⟩

end Refine.LargeEngine.Proof.Frames
