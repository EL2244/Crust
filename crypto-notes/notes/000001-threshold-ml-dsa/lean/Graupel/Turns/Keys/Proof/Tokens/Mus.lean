import Graupel.Turns.Keys.Proof.Tokens.Outer
/-! # After key generation, Graupel with tokens: two messages with one μ -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Upper
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Out.Mu (play_logged logged_chance spends_more)
open Graupel.Turns.Whole (Conf cell)
open Graupel.Turns.Whole.Mu (watch host_calls calls_lower calls_ora)
open Graupel.Turns.Whole.Pass.Twice (last1 split1)
open Graupel.Turns.Keys.FormZero
open Graupel.Tamper.Release (Opens)
open scoped ENNReal
attribute [local irreducible] Tamper.Short
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)

/-- The parts of the game ideal. -/
abbrev hosted := (dealt F Z C).hosted o (Whole.listed F Z C cell Whole.freshly) (noting F Z Opens) fun _ u => u
abbrev closed (strict : Bool) := Runs.closing false fun f l g => last1 F Z strict f (g, l)
abbrev parts (strict : Bool) := Game.on Whole.Cell.dist ((dealt F Z C).begun C cell []) (hosted F Z o C) (closed F Z strict)
theorem chance_split (A : Forger F Z o) : (ideal F Z o C false).chance A ≤ (ideal F Z o C true).chance A +
    Game.chance ((parts F Z o C false).logged (isOracle o) watch fun _ _ l => ¬ Hop.Apart Whole.Mu.marks l) A := by
  refine le_of_le_of_eq ?_ (congrArg (_ + ·) (logged_chance Whole.Cell.dist _ (hosted F Z o C) (closed F Z false) (isOracle o) watch
    (fun _ _ l => ¬ Hop.Apart Whole.Mu.marks l) A).symm)
  rw [chance_ideal, chance_ideal, listing, listing, Runs.run, Runs.run, ← play_logged _ _ _ (isOracle o) watch,
    ← play_logged _ _ (closed F Z true) (isOracle o) watch, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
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
  have e (b) : closed F Z b f (t, some true, s) = last1 F Z b f (s.1.2, s.2) := id_map _
  simp only [e]
  exact split1 F Z G f _ l fun _ => Classical.propDecidable _
theorem hosted_calls (x s) (hx : ¬ isOracle o x) : Law.Calls watch (hosted F Z o C x s) 1792 ∧
    Leaves (fun y => y.2.2.2.1.2.1.log.events.length ≤ s.2.2.1.2.1.log.events.length + 1) (hosted F Z o C x s) := by
  rcases x with (x | d) | c <;> simp only [staged] <;> split_ifs
  · have u := host_calls F Z C x s.2.2.1.2 hx
    exact ⟨Law.calls_map.2 (Law.calls_map.2 u.1), Text.leaves_then (Text.leaves_then u.2 fun _ => id) fun _ => id⟩
  exacts [⟨trivial, Nat.le_succ _⟩, ⟨trivial, Nat.le_succ _⟩, ⟨trivial, Nat.le_succ _⟩, ⟨fun _ _ => trivial, fun _ => Nat.le_succ _⟩,
    ⟨trivial, Nat.le_succ _⟩]
theorem begun_short {Q σ N : Type} {R : Q → Type} (ora : (z : Whole.Oracle) → Prog Q R z.Ans) (u : σ) :
    Leaves (·.2.2.2.1.2.1.log.events.length ≤ 128) ((dealt F Z C).begun (N := N) C ora u) :=
  Out.leaves_mono (Barred.leaves_begun ora u) fun _ ⟨_, _, h, e⟩ => by simpa [e, h.1] using Finset.card_le_univ C
theorem calls_opening : Law.Calls Whole.Mu.isHO ((dealt F Z C).opening C) 0 :=
  Law.calls_map.2 (calls_add (m := 0) (calls_via (k := 1) (n := 0) (c := Out.Mu.isHO) (by
    unfold keyGen
    repeat' first | exact calls_pure _ | exact calls_sample _ | exact calls_call _ le_rfl | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_)
    fun z => calls_call _ (by cases z <;> exact le_rfl)) fun _ _ _ _ _ _ _ => trivial)
theorem budget (M : ℕ) : (parts F Z o C false).Budget (isOracle o) (onSide watch)
    (fun s m => 1800 * m + 4 * s.2.2.1.2.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (Law.calls_map.2 (calls_ora (calls_opening F Z C))))
    (Text.leaves_via (begun_short F Z C _ _) _) (Nat.zero_le _) fun y r h e => by
      have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := spends_more (calls_lower (hosted_calls F Z o C x s hx).1)
    (Text.leaves_via (hosted_calls F Z o C x s hx).2 _) (by omega) fun y r h e => by omega
  last a s m := by
    obtain ⟨t, _ | b, s⟩ := s
    exacts [trivial, calls_lower (Law.calls_map.2 (Law.calls_mono
      (Whole.Mu.calls_last F Z _ (Whole.Pass.Twice.brief F Z s.2) false a s.1.2) (by dsimp only; omega)))]
theorem profile : (parts F Z o C false).Profile (isOracle o) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), congrArg lower (staged_live (.inr rfl)), fun _ => weigh_side _ le_rfl⟩
end Upper
open Common Upper Graupel.Proof.Hops in
theorem mus : Mus := fun _ F Z o C A _ _ v M gains sends => by
  have own := (tools.owns _ _ _ _ _ _ _ _ (parts F Z o C false) (isOracle o) _ A M sends).2.1 _ _ (budget F Z o C M)
  refine le_trans (chance_split F Z o C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (parts F Z o C false) (isOracle o) Whole.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2)) (profile F Z o C)
    gains).1 (Fin 64 → Fin 256) Whole.Mu.marks (1 / 2 ^ 512) (by positivity)
    fun z z' y' h h' n => Whole.Mu.spread F Z C (Whole.barred F Z) z z' y' h h' n).1 own)
end Graupel.Turns.Keys.WithTokens
