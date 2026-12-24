import Graupel.Proof.OnLuck
/-! Luck at the evaluator that keeps its streams lies below luck at the evaluator. -/
open Common.Hop Graupel.Out Graupel.Proof.Sign.Table
noncomputable section
namespace Graupel.Luck.KeptSide
open Classical Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Out Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map)
open Graupel.Proof.Text (map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Luck.Keep
open scoped ENNReal
set_option maxRecDepth 20000
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes)

theorem cond_drop (a) (κ : Keys) (r : Record) (st : Party → State (keeping E)) (w k ct c v' B kept α view)
    (h : cond t a (ignoring F) κ r st w k ct c v' B kept α view) :
    cond t a F κ r (fun i => Keeping.state (st i)) w k ct c v' B (fun j => Keeping.kept (kept j)) α view := by
  obtain ⟨clause, acc, quiet, fits⟩ := h
  refine ⟨fun j hj => ?_, acc, quiet, fits⟩
  obtain ⟨hb, live, hr, hl⟩ := clause j hj
  refine ⟨congrArg Prod.fst hb, fun a => (live a).map (Prod.map Keeping.kept id), ?_, ?_⟩
  · show Keeping.run ((st j).run 1) = _
    rw [hr]; rfl
  · show (live a).map _ = _
    rw [hl]; rfl

theorem last_drop (g : (z : Oracle) → z.Ans) (κ : Keys) (r : Record) (c : Config (scheme (ignoring F) T N)) :
    fixed g ((fun b => decide b) <$> luckLast (ignoring F) T N t κ r c) true ≤
      fixed g ((fun b => decide b) <$> luckLast F T N t κ r (Keeping.config F T N c)) true := by
  rw [luckLast, luckLast, fixed_map, fixed_map, fixed_map, fixed_map,
    fixed_each' fun a' => lucky_fixed (T := T) (N := N) (t := t) (a := a') (F0 := ignoring F) (g := g) (κ := κ) (r := r) (gc := c),
    fixed_each' fun a' => lucky_fixed (T := T) (N := N) (t := t) (a := a') (F0 := F) (g := g) (κ := κ) (r := r)
      (gc := Keeping.config F T N c),
    PMF.pure_map (fun ok : Fin 56 → Prop => ∃ a, ok a), PMF.pure_map (fun ok : Fin 56 → Prop => ∃ a, ok a)]
  refine pure_le fun h => ?_
  obtain ⟨a, h⟩ := h
  refine ⟨a, ?_⟩
  revert h
  rcases r.picks a with _ | ⟨w, k, ct, ch⟩ <;> rcases r.values a with _ | v' <;> intro h
  · exact h
  · exact h
  · exact h
  · obtain ⟨kept, α, view, hc⟩ := h
    exact ⟨_, α, view, cond_drop F t a κ r c.state w k ct ch v' _ kept α view hc⟩

/-- Keeping the streams does not raise luck. -/
theorem luck_kept_le : luck (ignoring F) T N C t I msg ≤ luck F T N C t I msg := by
  rw [luck_lazy, luck_lazy]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [luckRun, then_map, fixed_bind, fixed_sample, bind_true]
  refine avg_le_avg fun κ _ => avg_le_avg fun co _ => avg_le_avg fun K _ => ?_
  have start : (⟨⟨κ.table, C.toList.map .corrupt⟩, seated F T N κ co K, ()⟩ : Config (scheme F T N)) =
      Keeping.config F T N ⟨⟨κ.table, C.toList.map .corrupt⟩, seated (ignoring F) T N κ co K, ()⟩ := by
    simp only [Keeping.config, Keeping.log, List.map_map]; rfl
  rw [← Keeping.first_moved F T N]
  erw [start, Keeping.served, fixed_map, avg_map]
  exact avg_le_avg fun x _ => last_drop F T N t g κ x.1 x.2

theorem lift {B B' : Bound} (h : ∀ n r l, B n r l → B' n r l) : AtRates B → AtRates B' :=
  fun ⟨⟨a, b, c, d⟩, ⟨e, f, g, i, j⟩, k, l, m, n, o⟩ => ⟨⟨h _ _ _ a, h _ _ _ b, h _ _ _ c, h _ _ _ d⟩,
    ⟨h _ _ _ e, h _ _ _ f, h _ _ _ g, h _ _ _ i, h _ _ _ j⟩, h _ _ _ k, h _ _ _ l, h _ _ _ m, h _ _ _ n, h _ _ _ o⟩
theorem onLuck (g : 0.035 ≤ filterRate) : OnLuck := by
  have o := atItself g
  refine ⟨lift (fun n r l b E F T N C t I msg h1 h2 h3 h4 h5 ε a hN hn ha hε hE _ hR => ?_) o.1,
    lift (fun n r l b E F T N C t I msg h1 h2 h3 h4 h5 ε P p η a hN hn ha hε hE _ hP => ?_) o.2⟩
  · obtain ⟨-, right, -, -⟩ := Keeping.unchanged E F
    exact b (keeping E) (ignoring F) T N C t I msg h1 h2 h3 h4 h5 ε a hN hn ha hε ((right ε).2 hE) hR
  · obtain ⟨-, right, pass, -⟩ := Keeping.unchanged E F
    exact b (keeping E) (ignoring F) T N C t I msg h1 h2 h3 h4 h5 ε P p η a hN hn ha hε ((right ε).2 hE) ((pass ..).2 hP)
theorem keptLuck : KeptLuck := fun _ F T N C t I msg => luck_kept_le F T N C t I msg
end Graupel.Luck.KeptSide
