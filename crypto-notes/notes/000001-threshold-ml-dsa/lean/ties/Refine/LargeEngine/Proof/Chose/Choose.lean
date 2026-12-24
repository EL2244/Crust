import Refine.LargeEngine.Proof.Chose.Spread
import Refine.LargeEngine.Proof.Supply.Draws
/-! The draws, drafts and list of a chosen vector at a holder. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Slices
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (sget vget)
open Supply (Taped taped_iff lend drawGrid_steps drawEach_at draw_plane)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} (B : base.Base Self (UScalar ty)) [L : Laws B ρ]

theorem pair_spec {n : ℕ} (me l w bits k : Usize) (runs : Slice (alloc.vec.Vec (Usize × Usize) × Usize)) (hme : me.val < runs.val.length)
    (hl : l.val < n) (hl' : l.val < runs.val.length) (hw : w.val = coords ρ) (hb : bits.val = bitsOf ρ) (hk : k.val ≤ coords ρ)
    {st : supply.Streams} {S T : ℕ → Source} (hS : Taped st.to.val n S) (hT : Taped st.from.val n T) {sent got : Planes Self (UScalar ty)}
    {g : Grid} (hg : Holds ρ sent g) (e₁ : g.planes = n * coords ρ) (e₂ : g.count = runs.val[me.val].2.val)
    (ho : Holds ρ got (.zero (coords ρ) runs.val[l.val].2.val)) {y z : Grid × Source}
    (hy : drawGrid ρ k.val runs.val[me.val].2.val (S l.val) = some y) (hz : drawGrid ρ k.val runs.val[l.val].2.val (T l.val) = some z) :
    supply.choose_loop0_loop0 B ⟨0#usize, k⟩ me st runs w bits sent l got ⦃ st' sent' got' => st'.groups = st.groups ∧
      Taped st'.to.val n (Function.update S l.val y.2) ∧ Taped st'.from.val n (Function.update T l.val z.2) ∧
      Holds ρ sent' ⟨g.planes, g.count, fun a => if a / coords ρ = l.val ∧ a % coords ρ < k.val then y.1.val (a % coords ρ) else g.val a⟩ ∧
      Holds ρ got' ⟨coords ρ, runs.val[l.val].2.val, z.1.val⟩ ⦄ := by
  have := Calls.wide
  have c₁ := hg.caps
  have c₂ := ho.caps.2
  rw [zero_count] at c₂
  obtain ⟨-, -, -, U, u0, u1, u2⟩ := drawGrid_steps hy
  obtain ⟨-, -, past, V, v0, v1, v2⟩ := drawGrid_steps hz
  unfold supply.choose_loop0_loop0
  refine index_loop _ (fun c (s : supply.Streams × Planes _ _ × Planes _ _) => s.1.groups = st.groups ∧
    Taped s.1.to.val n (Function.update S l.val (U c)) ∧ Taped s.1.from.val n (Function.update T l.val (V c)) ∧
    Holds ρ s.2.1 ⟨g.planes, g.count, fun a => if a / coords ρ = l.val ∧ a % coords ρ < c then y.1.val (a % coords ρ) else g.val a⟩ ∧
    Holds ρ s.2.2 ⟨coords ρ, runs.val[l.val].2.val, fun a i => if a < c then z.1.val a i else 0⟩) _ _ _ _ (by simp)
    ⟨rfl, by simpa [u0] using hS, by simpa [v0] using hT, hg.congr_int rfl rfl fun _ _ _ _ => by simp, ho.congr_int rfl rfl fun _ _ _ _ => by simp⟩ ?_ ?_
  · rintro c it it' ⟨s, p, o⟩ hc nx ⟨a1, a2, a3, a4, a5⟩
    obtain ⟨u, hu, hu'⟩ := u2 c.val hc
    obtain ⟨v, hv, hv'⟩ := v2 c.val hc
    have hc' : c.val < coords ρ := by omega
    have lt : l.val * coords ρ + c.val < g.planes := e₁ ▸ index_lt hl hc'
    have : l.val * w.val < 2 ^ 16 := by rw [hw]; omega
    simp only [supply.choose_loop0_loop0.body, nx, bind_tc_ok, Frames.unc, sat runs me hme, sat runs l hl']
    refine spec_bind (lend a2 l hl) fun ⟨x, back⟩ ⟨hx, hb₁⟩ => ?_
    simp only [Function.update_self] at hx
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hi, hw] at hj
    have next := lend a3 l hl
    rw [alloc.vec.Vec.index_mut_slice_index] at next
    refine spec_bind (Planes.plane_mut_spec B _ _ a4 j (hj ▸ lt)) fun ⟨q, back₂⟩ ⟨hq, hb₂⟩ =>
      spec_bind (draw_plane B x _ q _ bits hx hb (by omega) (e₂ ▸ hq.length) hu) fun ⟨x', q'⟩ ⟨hx', hq'⟩ =>
      spec_bind next fun ⟨x₂, back₃⟩ ⟨hx₂, hb₃⟩ => ?_
    simp only [Function.update_self] at hx₂
    refine spec_bind (Planes.plane_mut_spec B _ _ a5 c hc') fun ⟨r, back₄⟩ ⟨hr, hb₄⟩ =>
      spec_bind (draw_plane B x₂ _ r _ bits hx₂ hb (by omega) hr.length hv) fun ⟨x₂', r'⟩ ⟨hx₂', hr'⟩ =>
      (spec_ok _).2 ⟨(_, _, _), rfl, a1, by simpa using hb₁ _ _ hx', by simpa using hb₃ _ _ hx₂',
        (hb₂ _ _ (e₂ ▸ hq')).congr_int rfl rfl fun a _ i _ => ?_, (hb₄ _ _ hr').congr_int rfl rfl fun a _ i _ => ?_⟩
    · have m := Nat.div_add_mod' a (coords ρ)
      rw [setPlane_val, hj]
      split
      · rename_i e
        simp [e, block_div _ hc', block_mod _ hc', hu']
      · refine congrFun (if_congr (and_congr_right fun h => ⟨by omega, fun h' => ?_⟩) rfl rfl) i
        rw [h] at m; omega
    · rw [setPlane_val]
      split
      · subst_vars; simp [hv']
      · exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, p, o⟩ nx ⟨a1, a2, a3, a4, a5⟩
    simp only [supply.choose_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, a1, u1 ▸ a2, v1 ▸ a3, a4, a5.congr_int rfl rfl fun a _ i _ => ?_⟩
    dsimp only
    split
    · rfl
    · exact (past a (by omega) i).symm
omit L in
theorem runs_at {runs : List (alloc.vec.Vec (Usize × Usize) × Usize)} {l : ℕ} (h : l < runs.length) :
    (runs.map runsOf).getD l ([], 0) = runsOf runs[l] := by simp [h]
omit L in
theorem drafts_shape (f : ℕ → Grid) (R : ℕ → List (ℕ × ℕ)) (all : List ℕ) (g : Grid) :
    (all.foldl (fun g l => spread (f l) (R l) 0 g) g).planes = g.planes ∧ (all.foldl (fun g l => spread (f l) (R l) 0 g) g).count = g.count := by
  induction all generalizing g with
  | nil => exact ⟨rfl, rfl⟩
  | cons y all ih => exact ⟨(ih _).1.trans (spread_shape ..).1, (ih _).2.trans (spread_shape ..).2⟩
theorem draws_spec (n me w bits : Usize) (runs : Slice (alloc.vec.Vec (Usize × Usize) × Usize)) (hr : runs.val.length = n.val)
    (hme : me.val < n.val) (hw : w.val = coords ρ) (hb : bits.val = bitsOf ρ) {count : ℕ} (hc : count < 2 ^ 44)
    (ok : ∀ x ∈ runs.val, RunsOk count (runsOf x)) {st : supply.Streams} {s : Taps} (hs : IsStreams st s) (f₁ : s.out.length = n.val)
    (f₂ : s.inn.length = n.val) {drafts sent : Planes Self (UScalar ty)} (hd : Holds ρ drafts (.zero (coords ρ) count))
    (hg : Holds ρ sent (.zero (n.val * coords ρ) (runs.val[me.val]'(hr ▸ hme)).2.val)) {out inn : List (Grid × Source)}
    (ho : drawEach ρ (fun l => if l = me.val then 0 else coords ρ) (fun _ => (runs.val[me.val]'(hr ▸ hme)).2.val) s.out = some out)
    (hi : drawEach ρ (fun l => if l = me.val then 0 else coords ρ) (fun l => ((runs.val.map runsOf).getD l ([], 0)).2) s.inn = some inn) :
    supply.choose_loop0 B ⟨0#usize, n⟩ me st runs w bits drafts sent ⦃ st' drafts' sent' =>
      IsStreams st' { s with out := out.map (·.2), inn := inn.map (·.2) } ∧
      Holds ρ drafts' ((List.range n.val).foldl (fun g l => spread (drawnAt inn l) ((runs.val.map runsOf).getD l ([], 0)).1 0 g) (.zero (coords ρ) count)) ∧
      Holds ρ sent' ⟨n.val * coords ρ, (runs.val[me.val]'(hr ▸ hme)).2.val, fun k => (drawnAt out (k / coords ρ)).val (k % coords ρ)⟩ ⦄ := by
  obtain ⟨lo, ho⟩ := drawEach_at ho
  obtain ⟨li, hi⟩ := drawEach_at hi
  rw [f₁] at lo ho
  rw [f₂] at li hi
  have := coords_le ρ
  unfold supply.choose_loop0
  refine index_loop _ (fun l (x : supply.Streams × Planes _ _ × Planes _ _) => x.1.groups = st.groups ∧
    Taped x.1.to.val n.val (fun j => if j < l then (out.map (·.2)).getD j default else s.out.getD j default) ∧
    Taped x.1.from.val n.val (fun j => if j < l then (inn.map (·.2)).getD j default else s.inn.getD j default) ∧
    Holds ρ x.2.1 ((List.range l).foldl (fun g l => spread (drawnAt inn l) ((runs.val.map runsOf).getD l ([], 0)).1 0 g) (.zero (coords ρ) count)) ∧
    Holds ρ x.2.2 ⟨n.val * coords ρ, (runs.val[me.val]'(hr ▸ hme)).2.val, fun k i =>
      if k / coords ρ < l then (drawnAt out (k / coords ρ)).val (k % coords ρ) i else 0⟩) _ _ _ _ (by simp)
    ⟨rfl, by simpa [f₁] using taped_iff.1 hs.1, by simpa [f₂] using taped_iff.1 hs.2.1, hd, hg.congr_int rfl rfl fun _ _ _ _ => by simp⟩ ?_ ?_
  · rintro l it it' ⟨u, d, x⟩ hl nx ⟨a1, a2, a3, a4, a5⟩
    have hl' : l.val < runs.val.length := hr ▸ hl
    obtain ⟨fit, sum, le⟩ := ok _ (List.getElem_mem hl')
    have ho := ho l.val hl
    have hi := hi l.val hl
    obtain ⟨s₁, s₂⟩ := drafts_shape (drawnAt inn) (fun l => ((runs.val.map runsOf).getD l ([], 0)).1) (List.range l.val) (.zero (coords ρ) count)
    simp only [supply.choose_loop0.body, nx, bind_tc_ok, Frames.unc, sat runs l hl', deref_eq]
    refine spec_bind (Planes.new_spec B w _ (by omega) (lt_of_le_of_lt le hc)) fun got hg => ?_
    refine spec_bind (Pₘ := fun k : Usize => k.val = if l.val = me.val then 0 else coords ρ) (by
      simp only [← Roots.eq_val]; split <;> simp [hw]) fun k hk => ?_
    rw [← hk] at ho hi
    rw [runs_at hl'] at hi
    refine spec_bind (pair_spec B me l w bits k runs (hr ▸ hme) hl hl' hw hb (by rw [hk]; split <;> omega) a2 a3 a5 rfl rfl (hw ▸ hg)
      ((congrArg _ (if_neg (Nat.lt_irrefl _))).trans ho) ((congrArg _ (if_neg (Nat.lt_irrefl _))).trans hi)) fun ⟨u', x', got'⟩ ⟨b1, b2, b3, b4, b5⟩ =>
      spec_bind (spread_spec B a4 b5 _ s₁.le (by rw [s₂]; exact fit) sum.le) fun d' hd' =>
      (spec_ok _).2 ⟨(_, _, _), rfl, b1.trans a1, b2.congr fun j _ => ?_, b3.congr fun j _ => ?_, ?_, b4.congr_int rfl rfl fun a _ i _ => ?_⟩
    · rw [Function.update_apply]; split
      · subst_vars; simp
      · exact if_congr (by omega) rfl rfl
    · rw [Function.update_apply]; split
      · subst_vars; simp
      · exact if_congr (by omega) rfl rfl
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, runs_at hl',
        spread_congr (x := drawnAt inn l.val) (x' := ⟨coords ρ, runs.val[l.val].2.val, (drawnAt inn l.val).val⟩) rfl]
      exact hd'
    · have past := (drawGrid_steps ho).2.2.1 (a % coords ρ)
      by_cases c : a / coords ρ = l.val
      · simp only [c, true_and, Nat.lt_irrefl, if_false, Nat.lt_succ_self, if_true]
        split
        · rfl
        · exact (past (by omega) i).symm
      · simp only [c, false_and, if_false]
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨u, d, x⟩ nx ⟨a1, a2, a3, a4, a5⟩
    simp only [supply.choose_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ⟨taped_iff.2 ?_, taped_iff.2 ?_, a1 ▸ hs.2.2⟩, a4,
      a5.congr_int rfl rfl fun a ha i _ => if_pos (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))⟩
    · rw [List.length_map, lo]; exact a2.congr fun j hj => if_pos hj
    · rw [List.length_map, li]; exact a3.congr fun j hj => if_pos hj
omit L in
theorem list_length (m count : ℕ) (f : ℕ → ℕ → ℤ) (hm : m ≤ 256 * 8) :
    ((List.range m).flatMap fun k => planeText ρ count (f k)).length ≤ 2 ^ 18 * count := by
  simp only [List.length_flatMap, Supply.planeText_length, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  calc _ ≤ 256 * 8 * (count * 104) := Nat.mul_le_mul hm (Nat.mul_le_mul_left _ (Supply.bits_le ρ).2)
    _ ≤ _ := by omega
theorem gaps_spec {F : Frame} {fit : supply.Fit} (hf : IsFrame ρ fit.frame F) (ok : F.Ok ρ) (free : F.free = F.t.f.val) (m w bits : Usize)
    (hw : w.val = coords ρ) (hb : bits.val = bitsOf ρ) {sent word : Planes Self (UScalar ty)} {g h : Grid} (hg : Holds ρ sent g) (hh : Holds ρ word h)
    (e₁ : g.planes = F.t.n.val * coords ρ) (e₂ : h.count = g.count) (hm : m.val ≤ h.planes) (hm' : m.val ≤ 256 * 8) (hc : g.count < 2 ^ 37)
    {out : text.Text} {l : Bits} (ho : Wrote out l) (hl : l.length < 2 ^ 59) :
    supply.choose_loop2 B ⟨0#usize, m⟩ out F.t.n F.t.f F.t.slots F.t.base F.t.numbers w bits sent.planes sent.count sent.data fit word.planes
      word.count word.data ⦃ r => Wrote r (l ++ (List.range m.val).flatMap fun k =>
        planeText ρ g.count fun i => g.val (F.plane ρ k) i - h.val k i) ⦄ := by
  have := Calls.wide
  have := Supply.sizes ok.1
  have := coords_pos ρ
  unfold supply.choose_loop2
  refine index_loop _ (fun n (s : text.Text) => Wrote s (l ++ (List.range n).flatMap fun k =>
    planeText ρ g.count fun i => g.val (F.plane ρ k) i - h.val k i)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro k it it' s hk nx hs
    have lt := plane_lt (ρ := ρ) ok.1 k.val
    have cap := hg.caps.1
    have := Nat.div_le_self k.val w.val
    have len := list_length (ρ := ρ) k.val g.count (fun k i => g.val (F.plane ρ k) i - h.val k i) (by omega)
    simp only [supply.choose_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    refine spec_bind (Frames.holder_of hf ok a2 (by omega)) fun j hj => ?_
    have e : F.plane ρ k.val = j.val * w.val + k.val % w.val := by rw [hj, e2, e1, hw, ← free]; rfl
    rw [e, ← e₁] at lt
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    step as ⟨a5, e5⟩
    refine spec_bind (Planes.rows_spec B sent g hg a5 1#usize (by simp; omega)) fun gap hp => ?_
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Planes.plane_spec B word h hh k (by omega)) fun y hy => spec_bind L.minus fun a ha =>
      spec_bind (Supply.add_scaled_plane B gap.data.slice y (Supply.one_plane hp rfl) (e₂ ▸ hy) ha) fun z hz =>
      spec_bind (Text.put_all_spec B s _ hs _ _ (Supply.of_one_plane hp rfl (v := ⟨z⟩) hz) bits (by rw [List.length_append]; omega)
        (hb ▸ Supply.width ρ) (by simp; omega)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, planeText, e, ← e3, ← e4, ← e5, ← hb]
    simpa [sub_eq_add_neg] using hs'
  · intro it it' s nx hs
    simp only [supply.choose_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem choose_spec (ne : ρ ≠ .Huge) {t : Terms} (v : Valid t) (me : Usize) (hme : me.val < t.n.val) {st : supply.Streams} {s : Taps} {shape : Shape}
    {runs : Slice (alloc.vec.Vec (Usize × Usize) × Usize)} {x : Planes Self (UScalar ty)} {values : Grid} {out : text.Text} {l : Bits}
    {y : Grid × Bits × Taps} (laned : Laned' shape) (hs : IsStreams st s) (fit : s.Fit t) (hr : runs.val.length = t.n.val) (hx : Holds ρ x values)
    (hp : values.planes = (unknowns t ρ (.Wire shape) []).length) (hc : values.count < 2 ^ 37) (ok : ∀ x ∈ runs.val, RunsOk values.count (runsOf x))
    (ho : Wrote out l) (hl : l.length < 2 ^ 59) (hy : choose t ρ me.val shape (runs.val.map runsOf) values s = some y) :
    supply.choose B (t, me) st (shape, runs) x out ⦃ r st' out' => Holds ρ r y.1 ∧ Wrote out' (l ++ y.2.1) ∧ IsStreams st' y.2.2 ⦄ := by
  have := Calls.wide
  have := Supply.sizes v
  have := coords_le ρ
  have := hx.caps.1
  have hme' : me.val < runs.val.length := hr ▸ hme
  obtain ⟨w, ew, hw⟩ := Frames.planes_ok ρ
  obtain ⟨bits, eb, hb⟩ := Frames.bits_ok ρ
  obtain ⟨mine, sum, le⟩ := ok _ (List.getElem_mem hme')
  have le' : runs.val[me.val].2.val ≤ values.count := le
  simp only [choose, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, runs_at hme'] at hy
  obtain ⟨o, h₁, i, h₂, rfl⟩ := hy
  have cap : t.n.val * w.val ≤ 256 * 8 := Nat.mul_le_mul (by omega) (by omega)
  simp only [supply.choose, L.ring, ew, eb, bind_tc_ok, sat runs me hme', Frames.unc, deref_eq]
  refine spec_bind (Planes.new_spec B w x.count (by omega) (hx.count ▸ by omega)) fun drafts hd => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (Planes.new_spec B i1 _ (by omega) (by omega)) fun sent hg =>
    spec_bind (Planes.new_spec B x.planes _ (hx.planes ▸ this) (by omega)) fun own hn => ?_
  rw [hw, hx.count] at hd
  rw [h1, hw] at hg
  rw [hx.planes] at hn
  refine spec_bind (draws_spec B t.n me w bits runs hr hme hw hb (by omega) ok hs fit.1 fit.2 hd hg h₁ h₂) fun ⟨st', d, sent'⟩ ⟨a₁, a₂, a₃⟩ => ?_
  have cnt : sent'.count.val = runs.val[me.val].2.val := a₃.count
  obtain ⟨s₁, s₂⟩ := drafts_shape (drawnAt i) (fun l => ((runs.val.map runsOf).getD l ([], 0)).1) (List.range t.n.val) (.zero (coords ρ) values.count)
  by_cases c : (runsOf runs.val[me.val]).2 = 0
  · rw [if_pos c]
    simp only [Std.uncurry_apply_pair]
    rw [if_neg (by simpa [cnt, runsOf] using c)]
    exact (spec_ok _).2 ⟨a₂, by simpa using ho, a₁⟩
  · rw [if_neg c]
    simp only [Std.uncurry_apply_pair]
    rw [if_pos (by simpa [cnt, runsOf] using Nat.pos_of_ne_zero c)]
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [h4] at h5
    let F : Frame := ⟨t, .Aimed shape, (me.val + 1) % t.n.val⟩
    have okF : F.Ok ρ := ⟨v, by rcases laned with rfl | rfl <;> simp [F, InUse, CodeOk, Admits, ne], Nat.mod_lt _ (by omega)⟩
    have calls := fitted_holds B ρ F okF (Informs.informed okF)
    refine spec_bind (calls.1 i5 h5) fun f hf => spec_bind (collect_spec B hn hx me runs hme' le_rfl mine sum.le) fun own' hn' => ?_
    obtain ⟨c₁, c₂⟩ := collect_shape values (runsOf runs.val[me.val]).1 0 (.zero values.planes runs.val[me.val].2.val)
    refine spec_bind (calls.2 f (some sent') (some own') (some _) (some _) sent'.count hf a₃ hn' ⟨by omega, ?_, ?_⟩) fun ⟨word, _⟩ ⟨hw₁, _⟩ => ?_
    · rintro _ ⟨⟩; exact ⟨rfl, cnt.symm⟩
    · rintro _ ⟨⟩; exact ⟨c₁.trans hp, c₂.trans cnt.symm⟩
    rw [cnt] at hw₁
    obtain ⟨e₁, e₂, -⟩ := complete_shape F ρ (some ⟨t.n.val * coords ρ, runs.val[me.val].2.val, fun k => (drawnAt o (k / coords ρ)).val (k % coords ρ)⟩)
      (some (collect values (runsOf runs.val[me.val]).1 0 (.zero values.planes runs.val[me.val].2.val))) runs.val[me.val].2.val
    have others : 1 ≤ F.others ∧ F.others ≤ 256 := by simp only [Frame.others, Frame.free, F]; omega
    have split : F.others * coords ρ = (F.others - 1) * coords ρ + coords ρ := by rw [← Nat.succ_mul]; congr 1; omega
    have small : (F.others - 1) * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) (by omega)
    have p := hw₁.planes.trans e₁
    step as ⟨i7, h7⟩
    have e7 : i7.val = (F.others - 1) * coords ρ := by omega
    refine spec_bind (Planes.rows_spec B word _ hw₁ i7 w (by omega)) fun last hlast =>
      spec_bind (spread_spec B a₂ hlast _ (s₁.trans hw.symm).le (by rw [s₂]; exact mine) (sum.trans e₂.symm).le) fun d' hd' => ?_
    step as ⟨i8, h8⟩
    have e8 : i8.val = (F.others - 1) * coords ρ := by omega
    refine spec_bind (gaps_spec B hf.frame okF rfl i8 w bits hw hb a₃ hw₁ rfl e₂ (by omega) (by omega) (by dsimp only; omega) ho hl)
      fun out' ho' => (spec_ok _).2 ⟨?_, ?_, a₁⟩
    · rw [e7, hw] at hd'; exact hd'
    · rw [e8] at ho'; exact ho'

end Refine.LargeEngine.Proof.Slices
