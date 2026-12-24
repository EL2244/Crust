import Refine.LargeEngine.Proof.Handed.Turns
import Refine.LargeEngine.Proof.Fitted
import Refine.LargeEngine.Proof.Informs.Frames
/-! The slices of one piece at the coordinator. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Slices
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (sget vget)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {F : Frame}

theorem complete_shape (F : Frame) (ρ : Ring) (x v : Option Grid) (count : ℕ) : (F.complete ρ x v count).1.planes = F.others * coords ρ ∧
    (F.complete ρ x v count).1.count = count ∧ (F.complete ρ x v count).2.planes = (F.extra ρ).length ∧ (F.complete ρ x v count).2.count = count := by
  cases x <;> cases v <;> exact ⟨rfl, rfl, rfl, rfl⟩
/-- The left columns of holder j among the first n. -/
def leftCols (F : Frame) (ρ : Ring) (j n : ℕ) : List ℕ := (List.range n).filter fun k => F.Left ρ k ∧ F.holder (F.free + k / coords ρ) = j
theorem leftCols_length (v : Valid F.t) (j : ℕ) {n : ℕ} (hn : n ≤ F.others * coords ρ) : (leftCols F ρ j n).length ≤ coords ρ := by
  have nd : (leftCols F ρ j n).Nodup := List.nodup_range.filter _
  have c := (Informs.counts v).1
  rw [← List.toFinset_card_of_nodup nd]
  refine (card_le_card_of_injOn (· % coords ρ) (fun k _ => mem_range.2 (Nat.mod_lt _ (coords_pos ρ))) fun a ha b hb e => ?_).trans (card_range _).le
  simp only [leftCols, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha hb
  have lt {k : ℕ} (h : k < n) : k / coords ρ < F.others := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have := lt ha.1
  have := lt hb.1
  have : a / coords ρ = b / coords ρ := by
    by_contra ne
    exact Informs.holder_ne (F := F) (by omega) (by omega) (by omega) (ha.2.2.trans hb.2.2.symm)
  rw [← Nat.div_add_mod a (coords ρ), ← Nat.div_add_mod b (coords ρ), this, show a % coords ρ = b % coords ρ from e]
theorem cols_text (v : Valid F.t) (j : ℕ) {n : ℕ} (hn : n ≤ F.others * coords ρ) (count : ℕ) (f : ℕ → ℕ → ℤ) :
    ((leftCols F ρ j n).flatMap fun k => planeText ρ count (f k)).length ≤ 832 * count := by
  simp only [List.length_flatMap, Supply.planeText_length, List.map_const', List.sum_replicate, smul_eq_mul]
  calc _ ≤ 8 * (count * 104) := Nat.mul_le_mul ((leftCols_length v j hn).trans (coords_le ρ)) (Nat.mul_le_mul_left _ (Supply.bits_le ρ).2)
    _ = _ := by ring
theorem plane_lt (v : Valid F.t) (k : ℕ) : F.plane ρ k < F.t.n.val * coords ρ := index_lt (Informs.holder_lt v _) (Nat.mod_lt _ (coords_pos ρ))

/-- Texts that have taken the bits S. -/
def Written (v : List text.Text) (n : ℕ) (S : ℕ → Bits) : Prop := v.length = n ∧ ∀ i (h : i < v.length), Wrote v[i] (S i)
theorem written_iff {v : List text.Text} {b : List Bits} : AreWritten v b ↔ Written v b.length (b.getD · []) := by
  rw [AreWritten, List.forall₂_iff_get]
  refine and_congr_right fun e => ⟨fun h i hi => ?_, fun h i hi hi' => ?_⟩
  · simpa [List.getD_eq_getElem?_getD, show i < b.length by omega] using h i hi (by omega)
  · simpa [List.getD_eq_getElem?_getD, hi'] using h i hi
theorem Written.congr {v n S S'} (h : Written v n S) (e : ∀ i < n, S i = S' i) : Written v n S' := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem lend_text {v : Slice text.Text} {n S} (h : Written v.val n S) (i : Usize) (hi : i.val < n) :
    Slice.index_mut_usize v i ⦃ x back => Wrote x (S i.val) ∧ ∀ y s, Wrote y s → Written (back y).val n (Function.update S i.val s) ⦄ := by
  have := h.1
  step as ⟨x, back, hx, hb⟩
  refine ⟨hx ▸ h.2 _ _, fun y s hy => ?_⟩
  rw [hb, Slice.set_val_eq]
  refine ⟨by simpa using h.1, fun j hj => ?_⟩
  rw [List.getElem_set, Function.update_apply]
  split
  · rwa [if_pos (by omega)]
  · rw [if_neg (by omega)]; exact h.2 j _

/-- The holder of column k, and whether the column is left. -/
theorem column [Fact Words64] {x : supply.Frame} (hf : IsFrame ρ x F) (ok : F.Ok ρ) (w k : Usize) (hw : w.val = coords ρ)
    (hk : k.val < F.others * coords ρ) {β : Type} (f : Usize → U8 → Result β) (P : β → Prop)
    (h : ∀ j b, j.val = F.holder (F.free + k.val / coords ρ) → (b = 1#u8 ↔ F.Left ρ k.val) → f j b ⦃ P ⦄) :
    (do let a ← k / w
        let b ← x.free + a
        let j ← supply.Frame.holder x F.t b
        let r ← k / w
        let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) x.left r
        let c ← k % w
        let s ← m >>> c
        let u ← lift (s &&& 1#u8)
        f j u) ⦃ P ⦄ := by
  have := Calls.wide
  have := Supply.sizes ok.1
  have := (Informs.counts ok.1).1
  have := coords_pos ρ
  have := hf.head.2.2
  have lt : k.val / coords ρ < F.others := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  step as ⟨a, ha⟩
  rw [hw] at ha
  step as ⟨b, hb⟩
  refine spec_bind (Frames.holder_of hf ok b (by omega)) fun j hj => ?_
  step as ⟨r, hr⟩
  rw [hw] at hr
  refine spec_bind (left_at hf r (hr ▸ lt)) fun m hm => ?_
  step as ⟨c, hc⟩
  rw [hw] at hc
  refine spec_bind (hm c (hc ▸ Nat.mod_lt _ ‹_›)) fun s hs => ?_
  rw [hr, hc, Nat.div_add_mod'] at hs
  simp only [lift, bind_tc_ok]
  exact h j _ (by rw [hj, hb, ha, this]) hs

variable (B : base.Base Self (UScalar ty)) [L : Laws B ρ] {fit : supply.Fit}
theorem less_spec (hf : IsFrame ρ fit.frame F) (ok : F.Ok ρ) {word x : Planes Self (UScalar ty)} {g h : Grid} (hg : Holds ρ word g) (hx : Holds ρ x h)
    (e₁ : g.planes = F.others * coords ρ) (e₂ : h.planes = F.t.n.val * coords ρ) (e₃ : h.count = g.count) :
    supply.Fit.less B fit F.t word x ⦃ r => Holds ρ r ⟨g.planes, g.count, fun k i => g.val k i - if F.Left ρ k then h.val (F.plane ρ k) i else 0⟩ ⦄ := by
  have := Calls.wide
  have := coords_pos ρ
  obtain ⟨w, ew, hw⟩ := Frames.planes_ok ρ
  simp only [supply.Fit.less, supply.Fit.less_loop, L.ring, ew, bind_tc_ok]
  refine index_loop _ (fun n (s : Planes _ _) => Holds ρ s ⟨g.planes, g.count, fun k i =>
    g.val k i - if k < n ∧ F.Left ρ k then h.val (F.plane ρ k) i else 0⟩) _ _ _ _ (by simp) (hg.congr_int rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · intro k it it' s hk nx hs
    rw [hg.planes] at hk
    simp only [supply.Fit.less_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine column hf ok w k hw (e₁ ▸ hk) _ _ fun j b hj hb => ?_
    split
    · rename_i c
      have lt := plane_lt (ρ := ρ) ok.1 k.val
      have cap := hx.caps.1
      rw [Frame.plane, ← hj, ← hw] at lt
      rw [e₂, ← hw] at cap
      refine spec_bind (Planes.plane_mut_spec B _ _ hs k hk) fun ⟨u, back⟩ ⟨hu, hb'⟩ => ?_
      simp only [Std.uncurry_apply_pair]
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have e : i3.val = F.plane ρ k.val := by rw [h3, h1, h2, hj, hw]; rfl
      refine spec_bind (Planes.plane_spec B x h hx i3 (by rw [e₂, ← hw]; omega)) fun y hy => spec_bind L.minus fun m hm =>
        spec_bind (Supply.add_scaled_plane B u y hu (e₃ ▸ hy) hm) fun z hz =>
        (spec_ok _).2 ⟨_, rfl, (hb' _ _ hz).congr_int rfl rfl fun p _ i _ => ?_⟩
      rw [setPlane_val]
      split
      · subst_vars; simp [hb.1 rfl, e, sub_eq_add_neg]
      · exact congrArg (g.val p i - ·) (if_congr (and_congr_left fun _ => by omega) rfl rfl)
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, hs.congr_int rfl rfl fun p _ i _ => congrArg (g.val p i - ·) (if_congr (and_congr_left fun l => ?_) rfl rfl)⟩
      have : p ≠ k.val := fun e => c (hb.2 (e ▸ l))
      omega
  · intro it it' s nx hs
    simp only [supply.Fit.less_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs.congr_int rfl rfl fun p hp i _ => by simp [hg.planes, show p < g.planes from hp]⟩
theorem put_spec (hf : IsFrame ρ fit.frame F) (ok : F.Ok ρ) {word : Planes Self (UScalar ty)} {g : Grid} (hg : Holds ρ word g) (count w : Usize)
    (hw : w.val = coords ρ) (e₁ : g.planes = F.others * coords ρ) (e₂ : g.count = count.val) {out : Slice text.Text} {S : ℕ → Bits}
    (ho : Written out.val F.t.n.val S) (hS : ∀ j < F.t.n.val, (S j).length + 832 * count.val < 2 ^ 60) :
    supply.Fit.slices_loop B ⟨0#usize, word.planes⟩ fit F.t count out w word.planes word.count word.data ⦃ r => Written r.val F.t.n.val fun j =>
      S j ++ (leftCols F ρ j (F.others * coords ρ)).flatMap fun k => planeText ρ count.val (g.val k) ⦄ := by
  obtain ⟨bits, eb, hb⟩ := Frames.bits_ok ρ
  unfold supply.Fit.slices_loop
  refine index_loop _ (fun n (s : Slice text.Text) => Written s.val F.t.n.val fun j =>
    S j ++ (leftCols F ρ j n).flatMap fun k => planeText ρ count.val (g.val k)) _ _ _ _ (by simp) (ho.congr fun _ _ => by simp [leftCols]) ?_ ?_
  · intro k it it' s hk nx hs
    rw [hg.planes] at hk
    simp only [supply.Fit.slices_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring, eb]
    refine column hf ok w k hw (e₁ ▸ hk) _ _ fun j b hj hb' => ?_
    split
    · rename_i c
      have lt : j.val < F.t.n.val := hj ▸ Informs.holder_lt ok.1 _
      have := hS _ lt
      have := cols_text (ρ := ρ) ok.1 j.val (e₁ ▸ hk.le) count.val g.val
      have := hg.caps.2
      refine spec_bind (lend_text hs j lt) fun ⟨u, back⟩ ⟨hu, hb''⟩ => ?_
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (Planes.plane_spec B word g hg k hk) fun y hy => spec_bind (Supply.put_text B hu y count bits (e₂ ▸ hy) hb
        (by rw [List.length_append]; omega) (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, (hb'' _ _ hz).congr fun p _ => ?_⟩
      rw [Function.update_apply, leftCols, leftCols, leftCols, filter_succ]
      split
      · subst_vars; simp [hb'.1 rfl, ← hj]
      · simp [← hj, Ne.symm ‹¬ p = j.val›]
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, hs.congr fun p _ => by simp [leftCols, filter_succ, ← hb', c]⟩
  · intro it it' s nx hs
    simp only [supply.Fit.slices_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hg.planes, e₁] at hs⟩
theorem slices_spec (hf : IsFit ρ fit F) (ok : F.Ok ρ) (inf : F.Informed ρ) {x v : Option (Planes Self (UScalar ty))} {g h : Option Grid}
    (count : Usize) (hx : MayHold ρ x g) (hv : MayHold ρ v h) (feeds : F.Feeds ρ g h count.val) {out : Slice text.Text} {S : ℕ → Bits}
    (ho : Written out.val F.t.n.val S) (hS : ∀ j < F.t.n.val, (S j).length + 832 * count.val < 2 ^ 60) :
    supply.Fit.slices B fit F.t x v count out ⦃ u out' => Holds ρ u (F.slices ρ g h count.val).2 ∧
      Written out'.val F.t.n.val fun j => S j ++ (F.slices ρ g h count.val).1 j ⦄ := by
  obtain ⟨w, ew, hw⟩ := Frames.planes_ok ρ
  obtain ⟨e₁, e₂, -⟩ := complete_shape F ρ g h count.val
  simp only [supply.Fit.slices, L.ring, ew, bind_tc_ok]
  refine spec_bind ((fitted_holds B ρ F ok inf).2 fit x v g h count hf hx hv feeds) fun ⟨word, u⟩ ⟨h1, h2⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  rcases x with _ | x <;> rcases g with _ | g <;> try exact hx.elim
  · simp only [bind_tc_ok]
    exact spec_bind (put_spec B hf.frame ok h1 count w hw e₁ e₂ ho hS) fun r hr =>
      (spec_ok _).2 ⟨h2, hr.congr fun j _ => by simp [Frame.slices, leftCols]⟩
  · obtain ⟨a, b⟩ := feeds.2.1 g rfl
    refine spec_bind (less_spec B hf.frame ok h1 hx e₁ a (b.trans e₂.symm)) fun word' h3 =>
      spec_bind (put_spec B hf.frame ok h3 count w hw e₁ e₂ ho hS) fun r hr => (spec_ok _).2 ⟨h2, hr.congr fun j _ => ?_⟩
    refine congrArg _ (List.flatMap_congr fun k hk => ?_)
    have : F.Left ρ k := by simp only [leftCols, List.mem_filter, decide_eq_true_eq] at hk; exact hk.2.1
    simp [this]

end Refine.LargeEngine.Proof.Slices
