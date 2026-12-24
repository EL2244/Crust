import Refine.LargeEngine.Proof.Framed.Nodes
import Refine.LargeEngine.Proof.Supply.Gather
/-! # A fit completes a word -/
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


open Supply (plane_loop copy_plane add_scaled_plane holds_eq)
variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring} {F : Frame} {x : supply.Frame}

theorem fromFree_list (F : Frame) (ρ : Ring) : ((List.range F.others).flatMap fun r =>
    (List.range F.free).map fun i => F.weight ρ r (slotsOf F.t F.κ + i)).length = F.others * F.free := by simp [List.length_flatMap]
theorem fromFree_rows (v : Valid F.t) : (F.fromFree ρ).rows = F.others * coords ρ := by
  rw [Frame.fromFree, expand_rows, fromFree_list, Nat.mul_div_cancel _ (sizes v).1]
theorem extra_at (h : IsFrame ρ x F) {i : ℕ} (hi : i < (F.extra ρ).length) : i < x.extra.val.length ∧
    (F.extra ρ).getD i (0, 0) = (x.extra.val[i]!.1.val, x.extra.val[i]!.2.val) ∧ x.extra.val[i]!.1.val < F.others ∧
    x.extra.val[i]!.2.val < coords ρ := by
  have l : i < x.extra.val.length := by simpa [← h.extra] using hi
  have e : (F.extra ρ).getD i (0, 0) = (x.extra.val[i]!.1.val, x.extra.val[i]!.2.val) := by simp [← h.extra, l, pairOf]
  exact ⟨l, e, mem_extra (y := (_, _)) (e ▸ List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi)⟩

variable [L : Laws B ρ] (h : IsFrame ρ x F) (ok : F.Ok ρ) {a : Planes Self (UScalar ty)} {g : Grid} (ha : Holds ρ a g)
  (hp : g.planes = F.t.n.val * coords ρ) {w : Usize} (hw : w.val = coords ρ)
include h ok ha hp hw
theorem free_spec {y : Planes Self (UScalar ty)} (hy : Holds ρ y (.zero (F.free * coords ρ) g.count)) :
    supply.Fit.complete_loop0 B ⟨0#usize, y.planes⟩ x F.t a w y ⦃ r =>
      Holds ρ r ⟨F.free * coords ρ, g.count, fun k => g.val (F.holder (k / coords ρ) * coords ρ + k % coords ρ)⟩ ⦄ := by
  have := sizes ok.1
  have := coords_pos ρ
  have := ha.caps
  have big := @usize_big
  unfold supply.Fit.complete_loop0
  refine index_loop _ (fun k (s : Planes _ _) => Holds ρ s ⟨F.free * coords ρ, g.count, fun c =>
    if c < k then g.val (F.holder (c / coords ρ) * coords ρ + c % coords ρ) else fun _ => 0⟩) _ _ _ _ (by simp)
    (holds_eq hy rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · rintro k it it' s hk nx hs
    rw [hy.planes, zero_planes] at hk
    have l1 : k.val / coords ρ < F.free := Nat.div_lt_of_lt_mul (mul_comm F.free _ ▸ hk)
    have l2 := index_lt (holder_lt ok.1 (k.val / coords ρ)) (Nat.mod_lt k.val (coords_pos ρ))
    simp only [supply.Fit.complete_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Planes.plane_mut_spec _ _ _ hs k hk) fun ⟨u, back⟩ ⟨hu, hb⟩ => spec_bind (Usize.div_spec _ (by omega)) fun i ei => ?_
    rw [hw] at ei
    refine spec_bind (holder_of h ok i (by omega)) fun j ej => ?_
    rw [ei] at ej
    refine spec_bind (Usize.mul_spec (by rw [ej, hw]; omega)) fun i2 e2 => spec_bind (Usize.rem_spec _ (by omega)) fun i3 e3 => ?_
    rw [ej, hw] at e2
    rw [hw] at e3
    refine spec_bind (Usize.add_spec (by omega)) fun i4 e4 => spec_bind (Planes.plane_spec B a g ha i4 (by omega)) fun p hp =>
      spec_bind (copy_plane B u p hu hp) fun q hq => (spec_ok _).2 ⟨_, rfl, plane_loop (g := .zero (F.free * coords ρ) g.count) _ _ _ ?_⟩
    rw [e4, e2, e3] at hq
    exact hb _ _ hq
  · rintro it it' s nx hs
    simp only [supply.Fit.complete_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq hs rfl rfl fun c hc i _ => by simp only [if_pos (hy.planes ▸ hc : c < y.planes.val)]⟩
theorem gap_spec {b y : Planes Self (UScalar ty)} {word : Grid} (hb : Holds ρ b word) (wp : word.planes = F.others * coords ρ)
    (wc : word.count = g.count) (hy : Holds ρ y (.zero (F.extra ρ).length g.count)) :
    supply.Fit.complete_loop1 B ⟨0#usize, y.planes⟩ x F.t a w b y ⦃ r => Holds ρ r ⟨(F.extra ρ).length, g.count, fun i l =>
      let y := (F.extra ρ).getD i (0, 0)
      g.val (F.plane ρ (y.1 * coords ρ + y.2)) l - if F.Cover y.1 then 0 else word.val (y.1 * coords ρ + y.2) l⟩ ⦄ := by
  have := sizes ok.1
  have := ha.caps
  have := hb.caps
  have big := @usize_big
  have ef := h.head.2.2
  unfold supply.Fit.complete_loop1
  refine index_loop _ (fun k (s : Planes _ _) => Holds ρ s ⟨(F.extra ρ).length, g.count, fun c => if c < k then fun l =>
    let y := (F.extra ρ).getD c (0, 0)
    g.val (F.plane ρ (y.1 * coords ρ + y.2)) l - if F.Cover y.1 then 0 else word.val (y.1 * coords ρ + y.2) l else fun _ => 0⟩) _ _ _ _ (by simp)
    (holds_eq hy rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · rintro k it it' s hk nx hs
    rw [hy.planes, zero_planes] at hk
    obtain ⟨l, e, l1, l2⟩ := extra_at h hk
    simp only [supply.Fit.complete_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget x.extra k l, kind_ne, h.head.1]
    rw [unc]
    generalize x.extra.val[k.val]!.1 = r at e l1 ⊢
    generalize x.extra.val[k.val]!.2 = c at e l2 ⊢
    have l3 := index_lt (holder_lt ok.1 (F.free + r.val)) l2
    have l4 := index_lt l1 l2
    refine spec_bind (Usize.add_spec (by omega)) fun i1 e1 => spec_bind (holder_of h ok i1 (by omega)) fun j ej =>
      spec_bind (Planes.plane_mut_spec _ _ _ hs k hk) fun ⟨u, back⟩ ⟨hu, hk'⟩ => ?_
    rw [e1, ef] at ej
    refine spec_bind (Usize.mul_spec (by rw [ej, hw]; omega)) fun i2 e2 => ?_
    rw [ej, hw] at e2
    refine spec_bind (Usize.add_spec (by omega)) fun i3 e3 => spec_bind (Planes.plane_spec B a g ha i3 (by omega)) fun p hp =>
      spec_bind (copy_plane B u p hu hp) fun q hq => ?_
    have hq := hk' _ _ hq
    have e4 : i3.val = F.plane ρ (r.val * coords ρ + c.val) := by rw [Frame.plane, block_div _ l2, block_mod _ l2, e3, e2]
    have less (nc : ¬ F.Cover r.val) : (do
        let (s3, plane_mut_back1) ← Planes.plane_mut B (back q) k
        let i4 ← r * w
        let i5 ← i4 + c
        let s4 ← Planes.plane B b i5
        let i6 ← B.neg 1#u64
        let s5 ← B.add_scaled s3 s4 i6
        .ok (cont (it', plane_mut_back1 s5)) : Result (ControlFlow (Span × Planes Self (UScalar ty)) (Planes Self (UScalar ty)))) ⦃ z =>
        ∃ s', z = cont (it', s') ∧ Holds ρ s' ⟨(F.extra ρ).length, g.count, fun c => if c < k.val + 1 then fun l =>
          let y := (F.extra ρ).getD c (0, 0)
          g.val (F.plane ρ (y.1 * coords ρ + y.2)) l - if F.Cover y.1 then 0 else word.val (y.1 * coords ρ + y.2) l else fun _ => 0⟩ ⦄ := by
      refine spec_bind (Planes.plane_mut_spec _ _ _ hq k hk) fun ⟨u, back⟩ ⟨hu, hk'⟩ =>
        spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i4 e4' => ?_
      rw [hw] at e4'
      refine spec_bind (Usize.add_spec (by omega)) fun i5 e5 => spec_bind (Planes.plane_spec B b word hb i5 (by omega)) fun p hp =>
        spec_bind L.minus fun m hm => spec_bind (add_scaled_plane B u p hu (wc ▸ hp) hm) fun z hz =>
          (spec_ok _).2 ⟨_, rfl, plane_loop (g := .zero (F.extra ρ).length g.count) _ _ _ (holds_eq (hk' _ _ hz) rfl rfl fun d _ i _ => ?_)⟩
      simp only [setPlane_val]
      split
      · simp only [if_true, e, if_neg nc, e4, e5, e4']; ring
      · rfl
    by_cases gate : F.κ = .Gate
    · simp only [gate, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
      refine spec_bind (Usize.add_spec (by simp; omega)) fun i4 e5 => ?_
      split
      · rename_i c'
        refine less fun k => ?_
        have := k.2
        have := h.length
        scalar_tac
      · rename_i c'
        refine (spec_ok _).2 ⟨_, rfl, plane_loop (g := .zero (F.extra ρ).length g.count) _ _ _ (holds_eq hq rfl rfl fun d _ i _ => ?_)⟩
        simp only [setPlane_val]
        split
        · simp only [e, if_pos (show F.Cover r.val from ⟨gate, by have := h.length; scalar_tac⟩), e4, sub_zero]
        · rfl
    · rw [decide_eq_true gate, if_pos rfl]
      exact less fun k => gate k.1
  · rintro it it' s nx hs
    simp only [supply.Fit.complete_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq hs rfl rfl fun c hc i _ => by simp only [if_pos (hy.planes ▸ hc : c < y.planes.val)]⟩
omit h ha hp hw
theorem complete_spec (inf : F.Informed ρ) {fit : supply.Fit} (hf : IsFit ρ fit F) {a v : Option (Planes Self (UScalar ty))} {g h : Option Grid}
    (count : Usize) (ha : MayHold ρ a g) (hv : MayHold ρ v h) (fe : F.Feeds ρ g h count.val) :
    supply.Fit.complete B fit F.t a v count ⦃ y z => Holds ρ y (F.complete ρ g h count.val).1 ∧ Holds ρ z (F.complete ρ g h count.val).2 ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  have rows := fromFree_rows (ρ := ρ) ok.1
  unfold supply.Fit.complete
  simp only [L.ring, ew, bind_tc_ok]
  refine spec_bind (Planes.new_spec B _ count (hf.free.rows ▸ hf.free.caps.1) fe.1) fun word hword =>
    spec_bind (Planes.new_spec B _ count (hf.solve.rows ▸ hf.solve.caps.1) fe.1) fun gap hgap => ?_
  rw [hf.free.rows, rows] at hword
  rw [hf.solve.rows] at hgap
  refine spec_bind (Pₘ := fun r => ∃ f, f = (h.map fun v => (F.onColumns ρ (F.given ρ)).apply v (.zero (F.others * coords ρ) count.val)).getD
    (.zero (F.others * coords ρ) count.val) ∧ Holds ρ r f ∧ f.planes = F.others * coords ρ ∧ f.count = count.val) ?_ ?_
  · rcases v with _ | v <;> rcases h with _ | h <;> try exact hv.elim
    · exact (spec_ok _).2 ⟨_, rfl, hword, rfl, rfl⟩
    · obtain ⟨p, c⟩ := fe.2.2 h rfl
      exact spec_mono (Matrix.apply_spec B _ _ hf.values v word h _ hv hword p rfl c.symm) fun r hr => ⟨_, rfl, hr, rfl, rfl⟩
  rintro word ⟨f, ef, hword, fp, fc⟩
  rw [Frame.complete, ← ef]
  rcases a with _ | a <;> rcases g with _ | g <;> try exact ha.elim
  · exact spec_bind (Matrix.times_spec B _ _ hf.solve gap _ hgap rfl) fun u hu =>
      spec_bind (Matrix.apply_spec B _ _ hf.unknowns u word _ _ hu hword inf.length fp fc) fun y hy => (spec_ok _).2 ⟨hy, hu⟩
  · obtain ⟨p, c⟩ := fe.2.1 g rfl
    rw [← c] at hgap fc ⊢
    refine spec_bind (Planes.new_spec B _ count (hf.free.cols ▸ hf.free.caps.2) fe.1) fun free hfree => ?_
    rw [hf.free.cols, ← c] at hfree
    exact spec_bind (free_spec hf.frame ok ha p hw hfree) fun free hfree =>
      spec_bind (Matrix.apply_spec B _ _ hf.free free word _ _ hfree hword rfl (fp.trans rows.symm) fc) fun word hword =>
      spec_bind (gap_spec hf.frame ok ha p hw hword fp fc hgap) fun gap hgap => spec_bind (Matrix.times_spec B _ _ hf.solve gap _ hgap rfl) fun u hu =>
      spec_bind (Matrix.apply_spec B _ _ hf.unknowns u word _ _ hu hword inf.length fp fc) fun y hy => (spec_ok _).2 ⟨hy, hu⟩

end Refine.LargeEngine.Proof.Frames
