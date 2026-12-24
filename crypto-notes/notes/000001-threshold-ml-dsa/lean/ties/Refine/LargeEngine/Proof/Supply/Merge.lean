import Refine.LargeEngine.Proof.Supply.Spans
import Refine.LargeEngine.Proof.Supply.Pairs
import Refine.LargeEngine.Proof.Unwedged
import Refine.LargeEngine.Proof.Trios
import Refine.LargeEngine.Proof.Framed
/-! Deal at the coordinator. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls

theorem chosen_columns_spec [Fact Words64] {ρ : Ring} (ne : ρ ≠ .Huge) {m : base.Matrix} {A : Mat} (hm : IsMat ρ m A) (cols : Slice Usize)
    (hl : cols.val.length < 2 ^ 16) (hc : ∀ c ∈ cols.val, c.val < A.cols) :
    supply.chosen_columns m cols ⦃ r => IsMat ρ r ⟨A.rows, cols.val.length, fun r k => A.val r ((nats cols.val).getD k 0)⟩ ⦄ := by
  unfold supply.chosen_columns
  refine spec_bind (Matrix.new_spec m.rows _ (hm.rows ▸ hm.caps.1) (by simpa using hl)) fun out ⟨ho, hh⟩ => ?_
  have ho := ho ρ
  have len : out.at.val.length = A.rows * cols.val.length := by simpa [hm.rows] using ho.length
  have oc : out.cols.val = cols.val.length := by simpa using ho.cols
  unfold supply.chosen_columns_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = out.at.val.length ∧ ∀ i < k,
      IsScalar ρ v.val[i]! (A.val (i / cols.val.length) ((nats cols.val).getD (i % cols.val.length) 0)))
    (fun v => v.val.length = out.at.val.length ∧ ∀ i < out.at.val.length,
      IsScalar ρ v.val[i]! (A.val (i / cols.val.length) ((nats cols.val).getD (i % cols.val.length) 0))) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_)
    fun v ⟨lv, hv⟩ => (spec_ok _).2 (isMat_of_entries (by simpa [hm.rows] using ho.rows) oc ⟨hm.caps.1, hl⟩ (lv.trans len) hh fun r hr c hc => ?_)
  · rintro k it it' v hk nx ⟨lv, hv⟩
    have hk : k.val < A.rows * cols.val.length := by simpa [len] using hk
    have pos : 0 < cols.val.length := Nat.pos_of_ne_zero fun e => by simp [e] at hk
    have d : k.val / cols.val.length < A.rows := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have r := Nat.mod_lt k.val pos
    simp only [supply.chosen_columns_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    rw [oc] at hi
    refine spec_bind (Matrix.row_spec m A hm i (by omega)) fun s hs => ?_
    step as ⟨j, hj⟩
    rw [oc] at hj
    step as ⟨c, hc'⟩
    have lt : c.val < A.cols := hc _ (hc' ▸ List.getElem_mem _)
    have row := hm.row (fun e => absurd e ne) (hi ▸ d)
    have rl := hm.row_length (hi ▸ d)
    rw [← hs] at row rl
    step as ⟨e, he⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, lv], fun a ha => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, Gauss.bang_set _ (by omega)]
    split
    · subst_vars
      rw [← hi, ← hj, nats_getD_of_lt (by omega)]
      exact row _ _
    · exact hv a (by omega)
  · rintro it it' v nx h
    simp only [supply.chosen_columns_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · have := hv _ (len ▸ index_lt hr hc)
    rwa [(block_iff hc).1 rfl |>.1, (block_iff hc).1 rfl |>.2] at this
theorem listed_spec [Fact Words64] {ρ : Ring} {fr : supply.Frame} {F : Frame} (h : IsFrame ρ fr F) (ok : F.Ok ρ) (w n : Usize) (hw : w.val = coords ρ)
    (hn : n.val = (F.others - 1) * coords ρ) : supply.Merge.take_loop0 ⟨0#usize, n⟩ F.t.n F.t.f F.t.slots F.t.base F.t.numbers w fr.kind fr.start
      fr.free fr.extra fr.left (alloc.vec.Vec.new Usize) ⦃ r => nats r.val = (F.listed ρ).map (F.plane ρ) ⦄ := by
  have := Calls.wide
  have t := sizes ok.1
  have cw := coords_pos ρ
  have := coords_le ρ
  have fl := Frames.free_lt ok.1
  have lo : F.others ≤ F.t.n.val := Nat.sub_le _ _
  have le : n.val ≤ F.others * coords ρ := hn ▸ Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have cap : F.others * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) this
  unfold supply.Merge.take_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = ((List.range k).filter fun k => F.Left ρ k).map (F.plane ρ) ∧ v.val.length ≤ k)
    _ _ _ _ (by simp) ⟨by simp [nats], by simp⟩ ?_ ?_
  · rintro k it it' v hk nx ⟨a1, a2⟩
    have d : k.val / coords ρ < F.others := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have m := Nat.mod_lt k.val cw
    simp only [supply.Merge.take_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine left_spec h k w hw (by omega) _ _ fun b hb => ?_
    split
    · rename_i c
      have f := h.head.2.2
      step as ⟨i, hi⟩
      rw [hw] at hi
      step as ⟨i', hi'⟩
      refine spec_bind (Frames.holder_of h ok i' (by omega)) fun j hj => ?_
      have jl : j.val < F.t.n.val := hj ▸ Frames.holder_lt ok.1 _
      have : j.val * w.val ≤ 256 * 8 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      rw [hw] at ha'
      step as ⟨a'', ha''⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_, by simp [hv']; omega⟩
      simp only [hv', nats, List.map_append, List.map_singleton, List.range_succ, List.filter_append, List.filter_singleton,
        decide_eq_true (hb.1 c), cond_true] at a1 ⊢
      rw [a1, ha'', ha, ha', hj, hi', hi, f, hw]; rfl
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by simp [a1, List.range_succ, List.filter_append, mt hb.2 c], by omega⟩
  · rintro it it' v nx ⟨a, -⟩
    simp only [supply.Merge.take_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at a⟩

variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {p : Pool} [L : HeldLaws H p.ρ] (hp : p.Ok)
include hp
theorem scatter_spec {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g h : Grid} (hd : IsDealt d p columns g) (j : Usize) (hj : j.val < p.t.n.val)
    (hj' : p.Deals j.val) (cols : alloc.vec.Vec Usize) (hc : ∀ c ∈ cols.val, c.val < columns) {x : Planes Self (UScalar ty)} (hx : Holds p.ρ x h)
    (e₁ : h.planes = cols.val.length) (e₂ : h.count = p.words) :
    supply.Merge.take_loop1 H ⟨0#usize, x.planes⟩ d p.t.n p.t.f p.t.slots p.t.base p.t.numbers j cols x.planes x.count x.data ⦃ r =>
      IsDealt r p columns (p.add g j.val (scatter columns (nats cols.val) h)) ⦄ := by
  have := L.toLaws
  let S (k : ℕ) : Grid := ⟨columns, h.count, fun a i => ∑ k ∈ range k, if (nats cols.val).getD k 0 = a then h.val k i else 0⟩
  unfold supply.Merge.take_loop1
  refine index_loop _ (fun k (s : supply.Dealt _ _) => IsDealt s p columns (p.add g j.val (S k))) _ _ _ _ (by simp)
    (dealt_congr hd rfl rfl fun a l _ => by simp [S, Pool.add]) ?_ ?_
  · rintro k it it' s hk nx hs
    rw [hx.planes] at hk
    simp only [supply.Merge.take_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨c, hc'⟩
    have lt : c.val < columns := hc _ (hc' ▸ List.getElem_mem _)
    refine spec_bind (Planes.plane_spec _ x h hx k hk) fun y hy => spec_bind (add_spec _ hp hs j c hj hj' lt y (e₂ ▸ hy)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, dealt_congr hr rfl rfl fun a l _ => ?_⟩
    simp only [upToWord, Pool.add, S, sum_range_succ, Nat.mod_lt a (coords_pos p.ρ), true_and, add_assoc, nats_getD_of_lt (e₁ ▸ hk), ← hc']
    congr 1
    by_cases e : a / coords p.ρ = p.rank j.val
    · by_cases e' : l / p.groups = c.val
      · simp [e, e', lt]
      · simp [e, e', Ne.symm e']
    · simp [e]
  · rintro it it' s nx hs
    simp only [supply.Merge.take_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hx.planes, e₁] at hs; simpa [scatter, S, nats] using hs⟩
omit L in
theorem columns_le {κ : Kind} (groups : Bool) : Merging.columns ⟨p, κ, groups⟩ ≤ 2 * p.t.n.val * coords p.ρ := by
  have t := sizes hp.1
  have := Frames.slots_pos hp.1 κ
  have : lanes p.ρ ≤ coords p.ρ := by cases p.ρ <;> simp [lanes, coords]
  unfold Merging.columns Merging.read
  split
  · simp only [Option.map_some, Option.getD_some, expand_rows, allWeights_length, Nat.mul_div_cancel _ (show 0 < p.t.n.val by omega)]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul (show p.t.slots.val ≤ _ by omega) this
  · exact Nat.mul_le_mul_right _ (by dsimp only; split <;> omega)
theorem merge_new (κ : Kind) (use : InUse p.t p.ρ κ) (count first : Usize) (ec : count.val = p.count) (ef : first.val = p.first) (groups : Bool) :
    supply.Merge.new H p.t κ (count, first) groups ⦃ r => IsMerge r ⟨p, κ, groups⟩ (p.empty (Merging.columns ⟨p, κ, groups⟩)) ⦄ := by
  have := L.toLaws
  have W : Fact Words64 := ⟨L.words64⟩
  have := Calls.wide
  have t := sizes hp.1
  have small := words_lt hp
  have ws := weighs_holds H.BaseInst p.ρ p.t hp.1
  have sl := Frames.slots_pos hp.1 κ
  have cl := columns_le hp (κ := κ) groups
  unfold supply.Merge.new
  refine spec_bind (Pₘ := fun (t, k, m) => t = p.t ∧ k = κ ∧ match m, Merging.read ⟨p, κ, groups⟩ with
    | some a, some b => IsMat p.ρ a b | none, none => True | _, _ => False) ?_ fun ⟨_, _, m⟩ ⟨e, e', hm⟩ => ?_
  · rcases κ with s | s | (_ | _) | _
    · exact (spec_ok _).2 ⟨rfl, rfl, trivial⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, trivial⟩
    · obtain ⟨v, ev, hv⟩ := spec_imp_exists (ws.2.2 use).2.1
      obtain ⟨m, em, hm, -⟩ := spec_imp_exists ((ws.2.2 use).2.2 v.deref _ p.t.n.val (by simpa using hv) (allWeights_length _ _) (by omega) (by omega))
      simp only [ev, em, bind_tc_ok, Bool.false_eq_true, if_false, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨rfl, rfl, hm⟩
    · obtain ⟨v, ev, hv⟩ := spec_imp_exists (ws.2.2 use).2.1
      obtain ⟨m, em, hm, -⟩ := spec_imp_exists (points.expand_spec H.BaseInst use v.deref p.t.n _ (by simpa using hv) (by omega) (by omega)
        (allWeights_length .. ▸ Dvd.intro_left _ rfl) (by rw [allWeights_length, Nat.mul_div_cancel _ (by omega)]; omega))
      simp only [ev, em, bind_tc_ok, if_true, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨rfl, rfl, hm⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, trivial⟩
  have e' := e'.symm
  subst e e'
  simp only [L.ring, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨w, hw⟩
  refine spec_bind (Pₘ := fun (c, b) => c = (count, first) ∧ (b = true ↔ Merging.OnGroups ⟨p, κ, groups⟩)) ?_ fun ⟨_, b⟩ ⟨e, hb⟩ => ?_
  · unfold Merging.OnGroups
    split
    · step as ⟨b, hb⟩
      split
      · refine spec_bind (groups_spec _ hp.1 _ count) fun g hg => ?_
        have : w.val * g.val = p.words := by rw [hw, hg, ec]; rfl
        step as ⟨n, hn⟩
        exact spec_bind ((trios_holds W.out p.t hp.1).1 κ n (by omega)) fun c hc => (spec_ok _).2 ⟨rfl, by
          rw [hc, hn, this]; simp [*, hb.1 ‹_›]⟩
      · exact (spec_ok _).2 ⟨rfl, by simp [mt hb.2 ‹_›]⟩
    · exact (spec_ok _).2 ⟨rfl, by simp [*]⟩
  subst e
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun i : Usize => i.val = if Merging.OnGroups ⟨p, κ, groups⟩ then slotsOf p.t κ else 0) ?_ fun i hi => ?_
  · split
    · exact spec_mono (ws.1 κ) fun r hr => by rw [if_pos (hb.1 ‹_›), hr]
    · exact (spec_ok _).2 (by rw [if_neg (mt hb.2 ‹_›)]; rfl)
  have : i.val ≤ 256 := by rw [hi]; split <;> omega
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun (r, c) => r = m ∧ c.val = Merging.columns ⟨p, κ, groups⟩) ?_ fun ⟨_, c⟩ ⟨e, hc⟩ => ?_
  · unfold Merging.columns
    generalize Merging.read _ = M at hm ⊢
    cases m <;> cases M <;> try exact hm.elim
    · have : n.val * w.val ≤ 512 * 8 := Nat.mul_le_mul (by omega) (hw ▸ coords_le _)
      step as ⟨c, hc⟩
      simp [hc, hn, hi, hw]
    · exact (spec_ok _).2 ⟨rfl, hm.rows⟩
  have e := e.symm
  subst e
  exact spec_bind (new_spec _ hp count first c ec ef (hc ▸ cl)) fun d hd => (spec_ok _).2 ⟨⟨rfl, hb⟩, hm, hc ▸ hd⟩
theorem merge_take {κ : Kind} {groups : Bool} (sound : Sound p.t) (use : InUse p.t p.ρ κ) {m : supply.Merge Self (UScalar ty)} {g : Grid}
    (hm : IsMerge m ⟨p, κ, groups⟩ g) (j : Usize) (src : text.Text) (l : Bits) (hj : j.val < p.t.n.val) (hl : Reads src l) :
    supply.Merge.take H m p.t j src ⦃ r m' src' => Took r src' (Merging.take ⟨p, κ, groups⟩ g j.val l) (IsMerge m' ⟨p, κ, groups⟩) ⦄ := by
  have := L.toLaws
  have W : Fact Words64 := ⟨L.words64⟩
  have := Calls.wide
  have t := sizes hp.1
  have small := words_lt hp
  have hd : IsDealt m.dealt p _ g := hm.dealt
  have hk : m.kind = κ := hm.kind.1
  have keep (d g') (h : IsDealt d p (Merging.columns ⟨p, κ, groups⟩) g') : IsMerge ({ m with kind := κ, dealt := d } : supply.Merge Self (UScalar ty)) ⟨p, κ, groups⟩ g' :=
    ⟨⟨rfl, hm.kind.2⟩, hm.read, h⟩
  unfold supply.Merge.take Merging.take
  refine spec_bind (deals_spec _ hp hd.sizes.2.1 hd.sizes.2.2 j hj) fun b hb => ?_
  dsimp only
  split
  · have deals := hb.1 ‹_›
    rw [if_neg (not_not.2 deals), hk]
    split
    · have on := hm.kind.2.1 ‹_›
      rw [if_pos on]
      refine spec_bind (words_spec _ hp hd.sizes.1) fun n hn => spec_bind (unwedged_holds H.BaseInst p.ρ on.2.1 p.t κ j n src l hp.1 use hj (hn ▸ on.2.2)
        (by omega) hl) fun ⟨r, s⟩ h => ?_
      rw [hn] at h
      generalize e : takeWedge p.t p.ρ κ j.val p.words l = y at h ⊢
      rcases r with x | r <;> rcases y with y | y <;> try exact h.elim
      · have sh := takeWedge_shape e
        have c : Merging.columns ⟨p, κ, groups⟩ = (p.t.n.val + slotsOf p.t κ) * coords p.ρ := by
          rcases on.2.2.1 with ⟨_, rfl, -⟩ | rfl <;> simp [Merging.columns, Merging.read, on]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
        exact spec_bind (add_all_spec _ hp hd j hj deals x h.1 (by rw [c, sh.1]) sh.2) fun d h' => (spec_ok _).2 ⟨rfl, h.2, keep _ _ h'⟩
      · cases (show r = y from h)
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Took,
          Functor.map, Except.map]
    · have off := mt hm.kind.2.2 ‹_›
      rw [if_neg off]
      simp only [L.ring, bind_tc_ok]
      step as ⟨w, hw⟩
      step as ⟨i, hi⟩
      step as ⟨s, hs⟩
      rw [hi] at hs
      have ok : Frame.Ok ⟨p.t, κ, s.val⟩ p.ρ := ⟨hp.1, use, hs ▸ Nat.mod_lt _ (by omega)⟩
      refine spec_bind (framed_holds W.out p.t p.ρ κ s ok (sound.1 _ _ _ ok)) fun fr hfr => ?_
      rw [← hs]
      generalize hF : (⟨p.t, κ, s.val⟩ : Frame) = F at ok hfr ⊢
      have eF : F.t = p.t := by subst hF; rfl
      have fl := Frames.free_lt ok.1
      have len := hfr.length
      have o : 1 ≤ F.others ∧ F.others ≤ 256 := by unfold Frame.others; rw [eF] at *; omega
      step as ⟨a, ha⟩
      have ha : a.val = F.others - 1 := by rw [ha, ← len]; simp
      have cap : (F.others - 1) * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) (coords_le _)
      have : a.val * w.val ≤ 256 * 8 := by rw [ha, hw]; omega
      step as ⟨n, hn⟩
      refine spec_bind (eF ▸ listed_spec hfr ok w n hw (by rw [hn, ha, hw])) fun cols hc => ?_
      have lc : cols.val.length = ((F.listed p.ρ).map (F.plane p.ρ)).length := by rw [← hc]; simp [nats]
      have le : cols.val.length ≤ 256 * 8 := by
        rw [lc, List.length_map]; exact (List.length_filter_le ..).trans (by rw [List.length_range]; exact cap)
      have inside : ∀ c ∈ cols.val, c.val < p.t.n.val * coords p.ρ := fun c h => by
        obtain ⟨k, -, e⟩ := List.mem_map.1 (hc ▸ List.mem_map_of_mem h : c.val ∈ (F.listed p.ρ).map (F.plane p.ρ))
        exact e ▸ index_lt (eF ▸ Frames.holder_lt ok.1 _) (Nat.mod_lt _ (coords_pos _))
      have e : w.val * m.dealt.groups.val = p.words := by rw [hw, hd.sizes.1]; rfl
      step as ⟨u, hu⟩
      step as ⟨bits, hbits⟩
      refine spec_bind (Text.take_all_spec _ src l hl cols.len u bits (hbits ▸ width _) (by simp; omega) (by omega)) fun ⟨r, s⟩ ⟨h, _⟩ => ?_
      rw [hbits, hu, e, show cols.len.val = cols.val.length by simp] at h
      rw [← hc, show (nats cols.val).length = cols.val.length by simp [nats]]
      generalize ey : takeGrid p.ρ (bitsOf p.ρ) cols.val.length p.words l = y at h ⊢
      rcases r with x | r <;> rcases y with y | y <;> try exact h.elim
      · have sh := takeGrid_shape ey
        have rd := hm.read
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
        generalize eM : Merging.read ⟨p, κ, groups⟩ = M at rd ⊢
        have c : Merging.columns ⟨p, κ, groups⟩ = (M.map (·.rows)).getD (p.t.n.val * coords p.ρ) := by simp [Merging.columns, eM, off]
        rcases em : m.read with _ | a <;> rcases M with _ | A <;> rw [em] at rd <;> try exact rd.elim
        · exact spec_bind (scatter_spec H hp hd j hj deals cols (c ▸ inside) h.1 sh.1 sh.2) fun d h' => (spec_ok _).2 ⟨rfl, h.2, em ▸ keep _ _ h'⟩
        · have z : p.ρ ≠ .Huge ∧ A.cols = p.t.n.val * coords p.ρ := by
            rcases κ with s | s | (_ | _) | _ <;> cases eM
            · exact ⟨use, by simp only [reader, expand_cols, allWeights_length, Nat.mul_div_cancel_left _ t.2.1]⟩
            · exact ⟨use, rfl⟩
          exact spec_bind (chosen_columns_spec z.1 rd cols.deref (by simp; omega) (by simpa [z.2] using inside)) fun q hq =>
            spec_bind (Matrix.times_spec _ q _ hq x _ h.1 (by simpa using sh.1)) fun v hv =>
            spec_bind (add_all_spec _ hp hd j hj deals v hv c.ge sh.2) fun d h' => (spec_ok _).2 ⟨rfl, h.2, em ▸ keep _ _ (by simpa using h')⟩
      · cases (show r = y from h)
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Took,
          Functor.map, Except.map]
  · rw [if_pos (mt hb.2 ‹_›)]
    exact (spec_ok _).2 ⟨rfl, hl, hm⟩
omit hp in
/-- Planes added to the last planes of x. -/
theorem tail_spec {ρ : Ring} (B : base.Base Self (UScalar ty)) [L : Laws B ρ] {x y : Planes Self (UScalar ty)} {g h : Grid} (hx : Holds ρ x g) (hy : Holds ρ y h)
    {a : ℕ} (e₁ : a + h.planes = g.planes) (e₂ : h.count = g.count) (free : Usize) (hf : free.val = a * wordsFor ρ g.count) {α : Type}
    (f : Planes Self (UScalar ty) → Result α) (P : α → Prop) (k : ∀ z, Holds ρ z (g.addRows a 0 h) → f z ⦃ P ⦄) :
    (do let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice (UScalar ty)) x.data { start := free }
        let s' ← B.add_scaled s y.data.deref 1#u64
        f { x with data := back s' }) ⦃ P ⦄ := by
  have lx := hx.length
  have ly := hy.length
  rw [← e₁, Nat.add_mul, ← hf] at lx
  rw [e₂] at ly
  step as ⟨s, back, hs, hs', hb⟩
  have ls : s.val.length = h.planes * wordsFor ρ g.count := by simp [hs]; omega
  refine spec_bind (L.add_scaled s _ _ 1 (by simp; omega) (hs ▸ hx.reduced.drop _) (by simpa using hy.reduced) (one_scalar ρ)) fun r hr => k _ ?_
  have lr := hr.length
  refine holds_of_see hx.planes hx.count hx.caps (by simp [hb, hx.length, Grid.addRows]) (by rw [hb]; exact hx.reduced.setSlice hr.reduced _) fun c hc i hi => ?_
  simp only [Grid.addRows] at hc hi ⊢
  have u := hx.see hc hi
  have m : per ρ * free.val = a * (per ρ * wordsFor ρ g.count) := by rw [hf]; ring
  have top : c * (per ρ * wordsFor ρ g.count) + i < per ρ * (free.val + r.val.length) := by
    rw [lr, ls, hf, ← Nat.add_mul, e₁, Nat.mul_left_comm (per ρ) g.planes]; exact index_lt hc hi
  rw [hb, see_setSlice _ _ (by omega), m]
  by_cases le : a ≤ c
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
    have v := hy.see (c := c) (by omega) (e₂ ▸ hi)
    rw [e₂] at v
    rw [Nat.add_mul, Nat.add_assoc] at u top ⊢
    rw [if_pos ⟨by omega, top⟩, Nat.add_sub_cancel_left, hr.see (by rw [ls, Nat.mul_left_comm (per ρ) h.planes]; exact index_lt (by omega) hi), hs, see_drop, m, u]
    rw [show y.data.deref.val = y.data.val by simp, v]
    by_cases k : i < g.count <;> simp [k, e₂, show c < h.planes by omega]
  · rw [if_neg fun h => le (by have := index_lt (Nat.lt_of_not_le le) hi; omega), u]
    simp [le]
theorem merge_end {κ : Kind} {groups : Bool} (sound : Sound p.t) {m : supply.Merge Self (UScalar ty)} {g : Grid} (hm : IsMerge m ⟨p, κ, groups⟩ g) (a : U64) :
    supply.Merge.end H m p.t a ⦃ r => IsData r (some (p.ρ, Merging.finish ⟨p, κ, groups⟩ g)) ⦄ := by
  have := L.toLaws
  have := Calls.wide
  have t := sizes hp.1
  have hd : IsDealt m.dealt p _ g := hm.dealt
  have cap : p.t.n.val * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) (coords_le _)
  have cap' : p.t.f.val * coords p.ρ ≤ p.t.n.val * coords p.ρ := Nat.mul_le_mul_right _ (by omega)
  unfold supply.Merge.end Merging.finish
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  refine spec_bind (mix_spec _ hp hd a) fun all hall => ?_
  split
  · have on := hm.kind.2.1 ‹_›
    rw [if_pos on, show m.kind = κ from hm.kind.1]
    have pl : (p.mix g).planes = p.t.n.val * coords p.ρ + slotsOf p.t κ * coords p.ρ := by
      rw [← Nat.add_mul]
      simp only [Pool.mix, hd.shape.2.1, Nat.mul_div_cancel _ (sized hp).groups.1]
      rcases on.2.2.1 with ⟨_, rfl, -⟩ | rfl <;> simp [Merging.columns, Merging.read, on]
    refine spec_bind ((weighs_holds H.BaseInst p.ρ p.t hp.1).1 κ) fun i hi =>
      spec_bind (Pₘ := fun s => s = if slotsOf p.t κ = 1 then Shape.OneWhole else .Whole) (by
        by_cases c : i = 1#usize
        · rw [if_pos c, if_pos (by rw [← hi, c]; rfl)]; simp
        · rw [if_neg c, if_neg fun (e : slotsOf p.t κ = 1) => c (UScalar.eq_of_val_eq (hi.trans e))]; simp) fun s hs => ?_
    rw [← hs]
    have ok : Frame.Ok ⟨p.t, .Aimed s, 0⟩ p.ρ := ⟨hp.1, .inl (by rw [hs]; split <;> simp [Admits, on.2.1]), by dsimp only; omega⟩
    have gl : (Frame.given ⟨p.t, .Aimed s, 0⟩ p.ρ).length = slotsOf p.t κ * coords p.ρ := by
      rw [hs]; split
      · rename_i c
        rw [c, Nat.one_mul]; exact (whole_length _ _ []).2
      · rename_i c
        rw [show slotsOf p.t κ = p.t.slots.val by revert c; cases κ <;> simp only [slotsOf] <;> (try split) <;> simp]; exact (whole_length _ _ []).1
    have : p.t.n.val * w.val ≤ 256 * 8 := hw ▸ cap
    have : p.t.f.val * w.val ≤ 256 * 8 := by rw [hw]; omega
    step as ⟨n, hn⟩
    rw [hw] at hn
    refine spec_bind (Planes.rows_spec _ _ _ hall 0#usize n (by simp; omega)) fun out ho => ?_
    step as ⟨u, hu⟩
    rw [hw] at hu
    refine spec_bind (Calls.Planes.words_spec _ _ _ hall) fun v hv => ?_
    have : u.val * v.val ≤ 2 ^ 11 * 2 ^ 44 := Nat.mul_le_mul (by omega) (hv ▸ (wordsFor_le _ _).trans hall.caps.2.le)
    step as ⟨free, hf⟩
    step as ⟨n', hn'⟩
    step as ⟨n'', hn''⟩
    rw [hw] at hn' hn''
    have := hall.planes
    step as ⟨k, hk⟩
    refine spec_bind (Planes.rows_spec _ _ _ hall n' k (by omega)) fun sl hsl =>
      spec_bind ((fitted_holds H.BaseInst p.ρ _ ok (sound.1 _ _ _ ok)).1 0#usize rfl) fun fit hfit =>
      spec_bind (Matrix.times_spec _ _ _ hfit.values sl _ hsl (by simp only [rows_planes, Frame.onColumns, gl]; omega)) fun mv hmv => ?_
    rw [hn] at ho
    rw [hn', hk, hn'', hall.planes] at hmv
    refine tail_spec _ ho hmv ?_ rfl free (by rw [hf, hu, hv]; rfl) _ _ fun z hz => held H hz
    simp only [times_planes, Frame.onColumns, rows_planes, Frame.others, Frame.free, ← Nat.add_mul]
    congr 1; omega
  · rw [if_neg (mt hm.kind.2.2 ‹_›)]
    exact held H hall

end Refine.LargeEngine.Proof.Supply
