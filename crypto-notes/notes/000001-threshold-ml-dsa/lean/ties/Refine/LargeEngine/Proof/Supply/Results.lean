import Refine.LargeEngine.Proof.Supply.Spans
/-! Planes, lanes and lengths of what Deal gives. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls
variable {p : Pool} {me : ℕ}

/-- Each part has its ring and lanes. -/
def Parts (count : ℕ) (l : List Vector) (code : Code) : Prop :=
  List.Forall₂ (fun (v : Vector) (x : Ring × Option Kind) => ∃ g, v = some (x.1, g) ∧ g.planes = coords x.1 ∧ g.count = count) l (partsOf code)
theorem either (c : Prop) [Decidable c] (g x : Grid) : (if c then p.add g me x else g).count = g.count := by split <;> rfl
theorem onPairs_shape (hp : p.Ok) {code : Code} (hρ : ringOf code = p.ρ) {s : Taps} {y} (fit : s.Fit p.t) (h : p.onPairs me code s = some y) :
    Parts p.count y.1 code ∧ y.2.1.length ≤ 2 ^ 22 * (p.count + 1) ∧ y.2.2.Fit p.t ∧ y.2.2.trio.length = s.trio.length := by
  have := hp.2.1
  simp only [Pool.onPairs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  have r := read_shape fit hx
  have ls := fun sent κ v => list_shape (me := me) hp sent κ v r.2.2.1
  rcases code with ⟨ρ, a⟩ | ρ | ⟨ρ, b⟩ | ρ <;> simp only [Option.pure_def, Option.some.injEq, Option.bind_eq_some_iff] at h <;> cases hρ
  · subst h
    exact ⟨.cons ⟨_, rfl, (ls ..).1, (ls ..).2.1⟩ .nil, (ls ..).2.2.2.1.trans (by omega), r.2.2.2.1, by rw [r.2.2.2.2]⟩
  · obtain ⟨c, hc, rfl⟩ := h
    have r' := read_shape r.2.2.2.1 hc
    exact ⟨.cons ⟨_, rfl, (ls ..).1, (ls ..).2.1⟩ (.cons ⟨_, rfl, mix_shape hp ((either ..).trans r'.2.2.1)⟩ .nil), (ls ..).2.2.2.1.trans (by omega),
      r'.2.2.2.1, by rw [r'.2.2.2.2, r.2.2.2.2]⟩
  · subst h
    exact ⟨.cons ⟨_, rfl, (ls ..).1, (ls ..).2.1⟩ .nil, (ls ..).2.2.2.1.trans (by omega), r.2.2.2.1, by rw [r.2.2.2.2]⟩
  · obtain ⟨z, hz, rfl⟩ := h
    have zs := zeroCover_shape hp r.2.2.2.1 hz
    have := (ls x.1 (.Wire .Lanes) none).2.2.2.1
    have := zs.2.1
    exact ⟨.cons ⟨_, rfl, (ls ..).1, (ls ..).2.1⟩ (.cons zs.1 .nil), by rw [List.length_append]; omega, zs.2.2.1, by rw [zs.2.2.2, r.2.2.2.2]⟩
theorem onGroups_shape (hp : p.Ok) {code : Code} (hρ : ringOf code = p.ρ) {s : Taps} {y} (fit : s.Fit p.t)
    (trio : s.trio.length = (groupsOf p.t.n.val me).length) (h : p.onGroups me code s = some y) :
    Parts p.count y.1 code ∧ y.2.1.length ≤ 2 ^ 22 * (p.count + 1) ∧ y.2.2.Fit p.t ∧ y.2.2.trio.length = s.trio.length := by
  have := hp.2.1
  simp only [Pool.onGroups, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  have w := wedge_shape hp trio hx
  have := w.2.1
  have m := mix_shape hp (g := x.1) w.1
  have a (c) : ((x.2.1.map fun slots => aimed p.t p.ρ (kindOf code) me slots c).getD (.zero (p.t.slots.val * lanes p.ρ) p.words, [])).2.length ≤
      1664 * p.count + 2 ^ 21 := by
    have := w.2.2.2
    split at this
    · obtain ⟨g, e, -, e'⟩ := this
      rw [e]; exact (aimed_shape hp e' c).2.2
    · simp [this]
  rcases code with ⟨ρ, b⟩ | ρ | ⟨ρ, b⟩ | ρ <;> simp only [Option.pure_def, Option.some.injEq, Option.bind_eq_some_iff] at h <;> cases hρ
  · subst h
    have := a none
    exact ⟨.cons ⟨_, rfl, m⟩ .nil, by rw [List.length_append]; omega, fit, w.2.2.1⟩
  · obtain ⟨c, hc, rfl⟩ := h
    have r := read_shape (s := { s with trio := x.2.2.2 }) fit hc
    have := a (some (p.covered me c.1, c.1.rows (me * coords p.ρ) (coords p.ρ)))
    exact ⟨.cons ⟨_, rfl, m⟩ (.cons ⟨_, rfl, mix_shape hp ((either ..).trans r.2.2.1)⟩ .nil), by rw [List.length_append]; omega, r.2.2.2.1,
      by rw [r.2.2.2.2]; exact w.2.2.1⟩
  · subst h
    have := a none
    exact ⟨.cons ⟨_, rfl, m⟩ .nil, by rw [List.length_append]; omega, fit, w.2.2.1⟩
  · obtain ⟨z, hz, rfl⟩ := h
    have zs := zeroCover_shape hp (s := { s with trio := x.2.2.2 }) fit hz
    have := a none
    have := zs.2.1
    exact ⟨.cons ⟨_, rfl, m⟩ (.cons zs.1 .nil), by rw [List.length_append, List.length_append]; omega, zs.2.2.1, by rw [zs.2.2.2]; exact w.2.2.1⟩
theorem merge_take_shape {M : Merging} {g j l y} (h : M.take g j l = .ok y) : y.1.planes = g.planes ∧ y.1.count = g.count := by
  unfold Merging.take at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h <;> obtain ⟨_, -, rfl⟩ := map_ok h <;> exact ⟨rfl, rfl⟩
theorem merge_finish_shape {M : Merging} {g} (hp : M.p.Ok) (hg : g.count = M.columns * M.p.groups) :
    (M.finish g).count = M.p.count ∧ (M.finish g).planes = match M.κ with
      | .Zero true => M.p.t.slots.val * coords M.p.ρ
      | .Zero false => M.p.t.slots.val * lanes M.p.ρ
      | _ => M.p.t.n.val * coords M.p.ρ := by
  have t := sizes hp.1
  unfold Merging.finish
  dsimp only
  split
  · rename_i on
    refine ⟨rfl, ?_⟩
    rcases on.2.2.1 with ⟨_, e, -⟩ | e <;> rw [e] <;> rfl
  · rename_i off
    refine ⟨rfl, (show _ = M.columns by simp only [Pool.mix, hg, Nat.mul_div_cancel _ (sized hp).groups.1]).trans ?_⟩
    unfold Merging.columns Merging.read
    rcases M.κ with s | s | (_ | _) | _ <;>
      simp [off, reader, allWeights_length, Nat.mul_div_cancel _ (show 0 < M.p.t.n.val by omega)]

end Refine.LargeEngine.Proof.Supply
