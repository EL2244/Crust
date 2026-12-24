import Graupel.Flat.Tamper.Proof.Outer
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Flat Graupel after a choice and a change: two messages with one μ -/
noncomputable section
namespace Graupel.Flat.Tamper.Outward
open Classical Finset Function Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Flat.Outside (Scene Hashed ends watch marks last_split hosts host_calls calls_ends calls_lower calls_cell calls_deal
  opens_leaves)
open Graupel.Out.Mu (play_logged logged_chance spends_more)
open scoped ENNReal
variable (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

abbrev marked : Keygen.Call G F T N → Bool := onBelow (onBelow Move.isOracle)
abbrev starts := begun F T N C Outside.cell ([] : Hashed E)
abbrev serves := both G F T N C Outside.cell (hosts F T N C)
theorem ended_split (g : (z : Cell) → z.Ans) (f) (s : Stage F T N (Hashed E)) (lg : Hop.Seen Cell.Ans)
    (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) :
    fixed g (ended F T N (ends F T N false) false f s) true ≤ fixed g (ended F T N (ends F T N true) false f s) true +
      fixed g ((fun r => @decide _ (inst r.2)) <$> (ended F T N (ends F T N false) false f s).serve (logger watch) lg) true := by
  obtain ⟨c, _ | _ | _, s⟩ := s
  · exact le_self_add
  · exact le_add_right (by simp [ended])
  have e (b) : ended F T N (ends F T N b) false f (c, some true, s) = ends F T N b f s := id_map _
  rw [e, e]
  exact last_split F T N g f s lg inst
theorem chance_split (A : Keygen.Adversary G F T N) : (onCells G F T N C false).chance A ≤ (onCells G F T N C true).chance A +
    ((onCells G F T N C false).logged (marked G F T N) watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  have e (b : Bool) := chance_on Cell.dist (starts F T N C) (serves G F T N C) (ended F T N (ends F T N b) false) A
  have e' := logged_chance Cell.dist (starts F T N C) (serves G F T N C) (ended F T N (ends F T N false) false) (marked G F T N) watch
    (fun _ _ l => ¬ Hop.Apart marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (starts F T N C) (serves G F T N C) (ended F T N (ends F T N false) false) (marked G F T N) watch,
    ← play_logged (starts F T N C) (serves G F T N C) (ended F T N (ends F T N true) false) (marked G F T N) watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 g, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 g,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 g, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => ended_split F T N g r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _
theorem serves_calls (x) (s : Stage F T N (Hashed E)) (hx : ¬ marked G F T N x) : Law.Calls watch (serves G F T N C x s) 1792 ∧
    Leaves (fun y => y.2.2.2.1.1.events.length ≤ s.2.2.1.1.events.length + 1) (serves G F T N C x s) := by
  rcases x with (x | d) | c <;> simp only [serves, both] <;> split_ifs
  any_goals exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact ⟨Law.calls_map.2 (host_calls F T N C x s.2.2 hx).1, leaves_bind (host_calls F T N C x s.2.2 hx).2 fun _ h => h⟩
  · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => Nat.le_succ _⟩
  · exact ⟨fun _ _ => trivial, fun _ => Nat.le_succ _⟩
theorem budget (M : ℕ) : (onCells G F T N C false).Budget (marked G F T N) (onSide watch)
    (fun s m => 1800 * m + 2 * s.2.2.1.1.events.length + 6) M (2 ^ 13 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y => y.2.2.2.1.1.events.length ≤ 128)
    (calls_lower (Law.calls_map.2 (Law.calls_map.2 (calls_cell (calls_deal F T N)))))
    (Text.leaves_via (Text.leaves_then (opens_leaves F T N C) fun _ => id) _) (Nat.zero_le _) fun y r h e => by
      have : 2 ^ 13 * (M + 2) = 8192 * M + 16384 := (by ring); omega
  host x s m hx := spends_more (calls_lower (serves_calls G F T N C x s (by simpa using hx)).1)
    (Text.leaves_via (serves_calls G F T N C x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := by
    obtain ⟨c, _ | b, s⟩ := s
    · exact calls_pure _
    · exact Law.calls_mono (calls_lower (Law.calls_map.2 (calls_ends F T N false a s))) (by dsimp only; omega)
theorem profile : (onCells G F T N C false).Profile (marked G F T N) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), congrArg lower (if_pos (.inr rfl)), fun _ => weigh_side _ le_rfl⟩
theorem spread : Hop.Spread (onCells G F T N C false) watch marks (1 / 2 ^ 512) := Outside.spread F T N C
end Outward
open Outward in
theorem mus_holds : Mus := fun G _ F T N C A _ _ _ q M h => by
  rw [randomised_eq, randomised_eq]
  have own : (onCells G F T N C false).Own (marked G F T N) (onSide Outside.watch) A (2 ^ 13 * (M + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ (onCells G F T N C false) (marked G F T N) _ A M fun i => (h i).2).2.1 _ _ (budget G F T N C M)
  refine (chance_split G F T N C A).trans (add_le_add le_rfl (le_trans
    ((((tools.collides _ _ _ _ (onCells G F T N C false) (marked G F T N) Outside.watch A).2 (.counted q) 1 (2 ^ 13 * (M + 2))
      (profile G F T N C) ((Pass.meets _ _ _ _ _).1 A q fun i => (h i).1)).1 (Fin 64 → Fin 256) Outside.marks (1 / 2 ^ 512)
      (by positivity) (spread G F T N C)).1 own) ?_))
  simp only [Gains.counted, Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, mul_one_div]
  have : (0 : ℝ) ≤ q + 2 ^ 13 * (M + 2) := by positivity
  generalize (q + 2 ^ 13 * (M + 2) : ℝ) = n at this ⊢
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
end Graupel.Flat.Tamper
