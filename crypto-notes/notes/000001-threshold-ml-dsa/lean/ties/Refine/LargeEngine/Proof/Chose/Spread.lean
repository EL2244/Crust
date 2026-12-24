import Refine.LargeEngine.Proof.Handed.Slices
/-! Runs of lanes, and the list of a chosen vector at the coordinator. -/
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

theorem spread_shape (x : Grid) : ∀ (l : List (ℕ × ℕ)) (a : ℕ) (g : Grid), (spread x l a g).planes = g.planes ∧ (spread x l a g).count = g.count
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: l, _, _ => spread_shape x l _ _
theorem collect_shape (x : Grid) : ∀ (l : List (ℕ × ℕ)) (a : ℕ) (g : Grid), (collect x l a g).planes = g.planes ∧ (collect x l a g).count = g.count
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: l, _, _ => collect_shape x l _ _
theorem spread_congr {x x' : Grid} (e : x.val = x'.val) : ∀ (l : List (ℕ × ℕ)) (a : ℕ) (g : Grid), spread x l a g = spread x' l a g
  | [], _, _ => rfl
  | y :: l, a, g => by
    rw [spread, spread, spread_congr e]
    simp only [Grid.addAt, Grid.part, e]
    rfl
theorem deref_eq {T : Type} (v : alloc.vec.Vec T) : v.deref = v.slice := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
theorem drop_pairs {v : List (Usize × Usize)} {i : ℕ} (h : i < v.length) : (v.map pairOf).drop i = pairOf v[i] :: (v.map pairOf).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_map]

variable (B : base.Base Self (UScalar ty)) [L : Laws B ρ]
theorem spread_spec {y x : Planes Self (UScalar ty)} {g h : Grid} (hy : Holds ρ y g) (hx : Holds ρ x h) (runs : Slice (Usize × Usize))
    (hp : g.planes ≤ h.planes) (fit : ∀ p ∈ runs.val.map pairOf, p.1 + p.2 ≤ g.count) (sum : ((runs.val.map pairOf).map (·.2)).sum ≤ h.count) :
    supply.spread B y x runs ⦃ r => Holds ρ r (spread h (runs.val.map pairOf) 0 g) ⦄ := by
  have := Calls.wide
  have := hx.caps.2
  unfold supply.spread supply.spread_loop
  refine index_loop _ (fun i (s : Planes _ _ × Usize) => ∃ g', Holds ρ s.1 g' ∧ g'.planes = g.planes ∧ g'.count = g.count ∧
    s.2.val + (((runs.val.map pairOf).drop i).map (·.2)).sum ≤ h.count ∧
    spread h ((runs.val.map pairOf).drop i) s.2.val g' = spread h (runs.val.map pairOf) 0 g) _ _ _ _ (by simp) ⟨g, hy, rfl, rfl, by simpa using sum, rfl⟩ ?_ ?_
  · rintro i it it' ⟨s, a⟩ hi nx ⟨g', h1, h2, h3, h4, h5⟩
    have hi : i.val < runs.val.length := by simpa using hi
    have := fit _ (List.mem_map_of_mem (List.getElem_mem hi))
    rw [drop_pairs hi] at h4 h5
    simp only [List.map_cons, List.sum_cons, pairOf] at h4 this
    simp only [supply.spread_loop.body, nx, bind_tc_ok, Frames.unc, sat runs i hi]
    refine spec_bind (Planes.part_spec B x h hx a _ (by omega)) fun p hp' =>
      spec_bind (Planes.add_at_spec B s g' h1 p _ hp' _ (h2.trans_le hp) (h3 ▸ this)) fun s' hs' => ?_
    step as ⟨a', ha'⟩
    exact ⟨(_, _), rfl, _, hs', h2, h3, by rw [ha']; omega, by rw [ha']; exact h5⟩
  · rintro it it' ⟨s, a⟩ nx ⟨g', h1, -, -, -, h5⟩
    simp only [supply.spread_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.drop_of_length_le (by simp)] at h5
    exact (spec_ok _).2 ⟨_, rfl, h5 ▸ h1⟩
theorem collect_spec {y x : Planes Self (UScalar ty)} {g h : Grid} (hy : Holds ρ y g) (hx : Holds ρ x h) (me : Usize)
    (runs : Slice (alloc.vec.Vec (Usize × Usize) × Usize)) (hme : me.val < runs.val.length) (hp : g.planes ≤ h.planes)
    (fit : ∀ p ∈ (runsOf runs.val[me.val]).1, p.1 + p.2 ≤ h.count) (sum : ((runsOf runs.val[me.val]).1.map (·.2)).sum ≤ g.count) :
    supply.choose_loop1 B ⟨0#usize, runs.val[me.val].1.len⟩ me x.planes x.count x.data runs y 0#usize ⦃ r =>
      Holds ρ r (collect h (runsOf runs.val[me.val]).1 0 g) ⦄ := by
  have := Calls.wide
  have := hy.caps.2
  unfold supply.choose_loop1
  simp only [runsOf] at fit sum ⊢
  refine index_loop _ (fun i (s : Planes _ _ × Usize) => ∃ g', Holds ρ s.1 g' ∧ g'.planes = g.planes ∧ g'.count = g.count ∧
    s.2.val + (((runs.val[me.val].1.val.map pairOf).drop i).map (·.2)).sum ≤ g.count ∧
    collect h ((runs.val[me.val].1.val.map pairOf).drop i) s.2.val g' = collect h (runs.val[me.val].1.val.map pairOf) 0 g) _ _ _ _ (by simp)
    ⟨g, hy, rfl, rfl, by simpa using sum, rfl⟩ ?_ ?_
  · rintro i it it' ⟨s, a⟩ hi nx ⟨g', h1, h2, h3, h4, h5⟩
    have hi : i.val < runs.val[me.val].1.val.length := by simpa using hi
    have := fit _ (List.mem_map_of_mem (List.getElem_mem hi))
    rw [drop_pairs hi] at h4 h5
    simp only [List.map_cons, List.sum_cons, pairOf] at h4 this
    simp only [supply.choose_loop1.body, nx, bind_tc_ok, Frames.unc, sat runs me hme, vat _ i hi]
    refine spec_bind (Planes.part_spec B x h hx _ _ this) fun p hp' =>
      spec_bind (Planes.add_at_spec B s g' h1 p _ hp' a (h2.trans_le hp) (by rw [h3, part_count]; omega)) fun s' hs' => ?_
    step as ⟨a', ha'⟩
    exact ⟨(_, _), rfl, _, hs', h2, h3, by rw [ha']; omega, by rw [ha']; exact h5⟩
  · rintro it it' ⟨s, a⟩ nx ⟨g', h1, -, -, -, h5⟩
    simp only [supply.choose_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.drop_of_length_le (by simp)] at h5
    exact (spec_ok _).2 ⟨_, rfl, h5 ▸ h1⟩

theorem chosen_spec {t : Terms} (v : Valid t) (j : Usize) (hj : j.val < t.n.val) (runs : alloc.vec.Vec (Usize × Usize) × Usize) {src : text.Text}
    {l : Bits} {x : Planes Self (UScalar ty)} {g : Grid} (hs : Reads src l) (hx : Holds ρ x g) (hg : g.planes = t.n.val * coords ρ)
    (ok : RunsOk g.count (runsOf runs)) :
    supply.chosen B t (j, runs) src x ⦃ r src' x' => Took r src' (chosen t ρ j.val (runsOf runs) g l) (Holds ρ x') ⦄ := by
  have := Calls.wide
  have := Supply.sizes v
  have cw := coords_pos ρ
  have := coords_le ρ
  have caps := hx.caps
  obtain ⟨w, ew, hw⟩ := Frames.planes_ok ρ
  obtain ⟨bits, eb, hb⟩ := Frames.bits_ok ρ
  obtain ⟨runs, len⟩ := runs
  obtain ⟨fit, sum, le⟩ := ok
  simp only [runsOf] at fit sum le
  simp only [supply.chosen, supply.chosen_loop, L.ring, ew, bind_tc_ok, Std.uncurry_apply_pair, chosen, runsOf]
  refine spec_bind (Planes.new_spec B x.planes len (hx.planes ▸ caps.1) (by omega)) fun all ha => ?_
  rw [hx.planes] at ha
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have cap : i2.val * w.val ≤ 256 * 8 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, h3⟩
  rw [← h1, ← h2, ← hw, ← h3]
  let F : Frame := ⟨t, .Aimed .Lanes, (j.val + 1) % t.n.val⟩
  refine spec_bind (Pₘ := fun s : text.Text × Planes Self (UScalar ty) × core.result.Result Unit Abort =>
    Taken ρ s.2.2 s.1 s.2.1 (.zero g.planes len.val) (0#usize : Usize).val len.val l ((List.range i3.val).map (F.plane ρ)))
    (index_loop _ (fun k (s : text.Text × Planes _ _ × core.result.Result Unit Abort) => Taken ρ s.2.2 s.1 s.2.1 (.zero g.planes len.val)
      (0#usize : Usize).val len.val l ((List.range k).map (F.plane ρ))) _ _ _ _ (by simp) (Taken.nil hs ha _ _) ?_ ?_) ?_
  · rintro k it it' ⟨u, y, good⟩ hk nx h
    have lt := plane_lt (F := F) (ρ := ρ) v k.val
    have := Nat.div_le_self k.val w.val
    simp only [supply.chosen_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, List.range_succ, List.map_append, List.map_singleton, L.ring, eb]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    step as ⟨a5, e5⟩
    have e : F.plane ρ k.val = a5.val * w.val + k.val % w.val := by
      rw [e5, e4, e3, e2, e1, hw, Frame.plane, Frame.holder, Nat.mod_add_mod, ← Nat.add_assoc]; rfl
    rcases good with ⟨⟨⟩⟩ | e <;> simp only [core.result.Result.is_ok, bind_tc_ok, if_true, Bool.false_eq_true, if_false]
    · rw [e, ← hg] at lt
      step as ⟨a6, e6⟩
      step as ⟨a7, e7⟩
      step as ⟨a8, e8⟩
      rw [e, ← e6, ← e7, ← e8]
      refine spec_bind (take_col B 0#usize len bits a8 h hb (by rw [zero_planes]; omega) (by simp)) fun ⟨s, back⟩ h => ?_
      simp only [Std.uncurry_apply_pair] at h ⊢
      exact spec_bind h fun ⟨r, u', s'⟩ h => (spec_ok _).2 ⟨(_, _, _), rfl, h⟩
    · exact (spec_ok _).2 ⟨(_, _, _), rfl, h.err _⟩
  · rintro it it' ⟨u, y, good⟩ nx h
    simp only [supply.chosen_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨u, y, good⟩ h
    simp only [Taken] at h
    cases k : takeGrid ρ (bitsOf ρ) ((List.range i3.val).map (F.plane ρ)).length len.val l <;> rw [k] at h
    · cases h
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        Took, Functor.map, Except.map]
    rename_i z
    obtain ⟨rfl, h1, h2⟩ := h
    have c := (takeGrid_ok (g := z.1) (r := z.2) k).2.1
    have h3 : Holds ρ y (scatter g.planes ((List.range i3.val).map (F.plane ρ)) z.1) :=
      h2.congr_int rfl c fun p _ i hi => by simpa [scatter, c] using fun h => absurd hi (Nat.not_lt.2 h)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair, deref_eq]
    exact spec_bind (spread_spec B hx h3 runs.slice le_rfl fit (sum.trans c.symm).le) fun r hr => (spec_ok _).2 ⟨rfl, h1, hr⟩

end Refine.LargeEngine.Proof.Slices
