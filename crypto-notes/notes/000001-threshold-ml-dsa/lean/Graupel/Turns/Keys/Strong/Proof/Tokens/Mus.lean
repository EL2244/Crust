import Graupel.Turns.Keys.Strong.Proof.Tokens.Beyond
import Graupel.Turns.Keys.Strong.Proof.Tokens.Outer
/-! # After key generation, the strong forms with tokens: two messages with one μ -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Hops.Tool
open Graupel.Out.Mu (play_logged logged_chance spends_more)
open Graupel.Turns.Whole (cell)
open Graupel.Turns.Whole.Mu (watch last0 calls_lower calls_ora)
open Graupel.Turns.Keys.FormZero
open WithTokens.Upper (hosted hosted_calls calls_opening)
attribute [local irreducible] Tamper.Short
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)

/-- The parts of the game ideal. -/
abbrev closed (strict : Bool) := Runs.closing false fun f (l : List Whole.Pass.Entry) g => last0 F Z (beyond F Z l) strict f g
abbrev parts (strict : Bool) :=
  Game.on Whole.Cell.dist ((WithTokens.dealt F Z C).begun C cell []) (hosted F Z o C) (closed F Z strict)
theorem chance_split (A : Forger F Z o) : (ideal F Z o C false).chance A ≤ (ideal F Z o C true).chance A +
    Game.chance ((parts F Z o C false).logged (isOracle o) watch fun _ _ l => ¬ Hop.Apart Whole.Mu.marks l) A := by
  refine le_of_le_of_eq ?_ (congrArg (_ + ·) (logged_chance Whole.Cell.dist _ (hosted F Z o C) (closed F Z false) (isOracle o) watch
    (fun _ _ l => ¬ Hop.Apart Whole.Mu.marks l) A).symm)
  rw [chance_ideal, chance_ideal, WithTokens.Upper.listing, WithTokens.Upper.listing, Runs.run, Runs.run,
    ← play_logged _ _ _ (isOracle o) watch, ← play_logged _ _ (closed F Z true) (isOracle o) watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Whole.Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Whole.Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Whole.Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Whole.Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Hyb.avg_add]
  refine avg_le_avg ?_
  rintro ⟨f, ⟨t, _ | _ | _, s⟩, l⟩ -
  · exact le_self_add
  · exact ((fixed_ended ..).trans (if_neg nofun)).trans_le zero_le
  have e (b) : closed F Z b f (t, some true, s) = last0 F Z (beyond F Z s.2) b f s.1.2 := id_map _
  simp only [e]
  exact Whole.Mu.last_split F Z _ G f _ l fun _ => Classical.propDecidable _
theorem calls_last (l strict f s) : Law.Calls watch (last0 F Z (beyond F Z l) strict f s)
    (1792 * steps F Z s.1.log + 4 * s.1.log.events.length + 6) :=
  calls_le (Law.calls_map.2 (calls_ora (calls_beyond F Z (j := 0) (fun _ _ _ _ => le_rfl) l f s.1)))
    (fun _ => calls_le (Whole.Mu.calls_mu ..) (fun _ => calls_add (m := 0) (Whole.Mu.calls_list (Whole.Mu.calls_mu F Z _) _) fun _ =>
      calls_pure _) le_rfl) (by have := Whole.Mu.others_length F Z f s.1; omega)
theorem budget (M : ℕ) : (parts F Z o C false).Budget (isOracle o) (onSide watch) (fun s m =>
    3600 * m + 1792 * steps F Z s.2.2.1.2.1.log + 4 * s.2.2.1.2.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (Law.calls_map.2 (calls_ora (calls_opening F Z C))))
    (Text.leaves_via (begun_empty F Z C _ _) _) (Nat.zero_le _) fun y r h e => by obtain ⟨a, b⟩ := h; omega
  host x s m hx := spends_more (calls_lower (hosted_calls F Z o C x s hx).1)
    (Text.leaves_via (by unfold hosted Whole.listed; exact hosted_grows F Z o C _ _ _ x s) _) (by omega) fun y r h e => by obtain ⟨a, b⟩ := h; omega
  last a s m := by
    obtain ⟨t, _ | b, s⟩ := s
    exacts [trivial, calls_lower (Law.calls_map.2 (Law.calls_mono (calls_last F Z s.2 false a s.1.2) (by dsimp only; omega)))]
theorem profile : (parts F Z o C false).Profile (isOracle o) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), congrArg lower (staged_live (.inr rfl)), fun _ => weigh_side _ le_rfl⟩
theorem mus : Mus := fun _ F Z o C A _ _ v M gains sends => by
  have own := (tools.owns _ _ _ _ _ _ _ _ (parts F Z o C false) (isOracle o) _ A M sends).2.1 _ _ (budget F Z o C M)
  refine le_trans (chance_split F Z o C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (parts F Z o C false) (isOracle o) watch A).2 v 1 (2 ^ 14 * (M + 2))
    (profile F Z o C) gains).1 (Fin 64 → Fin 256) Whole.Mu.marks (1 / 2 ^ 512) (by positivity)
    fun z z' y' h h' n => Whole.Mu.spread F Z C (Whole.barred F Z) z z' y' h h' n).1 own)
end Graupel.Turns.Keys.Strong.Tokens
