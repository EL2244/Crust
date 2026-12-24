import Graupel.Resets.Keys.Proof.OuterBase
import Graupel.Resets.Proof.OuterMarks
/-! # Graupel under copies, after influenced keys: collisions of the hash, two messages with one μ, and two openers for one
commitment -/
noncomputable section
namespace Graupel.Resets.After.Events
open Classical Finset Function Common Common.Hop Graupel.Proof
open Common (Game Gains avg onSide Nothing)
open Graupel.Proof.Text (map_twice leaves_via leaves_then lazy_of_fixed)
open Graupel.Proof.Whole (costs_map costs_add costs_via)
open Graupel.Out (play_le listing_via tabled)
open Graupel.Out.Mu (watch marks spends_more)
open Graupel.Resets.Upper (mu noting_hashed found costs_ora costs_mu costs_mus calls_lower noDraw_mu noDraw_mus le_logged twin_hit
  seals stems Logged hosting_code leaves_nested)
open Graupel.Falls.Mirror (odds_run)
open scoped ENNReal
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (signed : Rule E)

/-! ## Collisions of the hash -/
theorem collision_le (A : Adversary S E) :
    (event S F T N C signed fun r => ¬ Apart F r.1.2.notes.hashed).chance A ≤ advCollision F T N C A := by
  have a : raise ((toCollision S F T N C).first ()) = (fun y => (y.1, y.2, [])) <$> opening F T N C ora :=
    (raise_map ..).trans (congrArg _ (opening_via ..))
  have b : (fun x s => raise ((toCollision S F T N C).host x s)) = answering S F T N C ora (listing F C ora tabled) :=
    funext₂ fun _ _ => (answering_via ..).trans (congrArg (answering S F T N C ora · _ _) (funext₃ fun _ _ _ => listing_via ..))
  rw [advCollision, collision]
  erw [odds_run, a, b, event, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  refine play_le g (fun (s : Real E) (t : Play E × List (HashInput E)) => t = (s.play, s.notes.hashed))
    (fun G G' le => ?_) (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
  · rw [first, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · rw [e, ← answering_onto S F T N C ora (noting F C) (·.hashed) (noting_hashed F C) x s.play s.notes, fixed_map, avg_map]
    exact avg_host S F T N C g x s fun _ _ _ _ => le _ _ _ rfl
  · cases e
    exact event_state C signed g a s _ _ fun r e _ h => found F (by simpa only [e] using h)

/-! ## Counts of the game's own oracle calls -/
theorem costs_host (x : Call S) (s : Real E) (hx : ¬ isOracle x) : Whole.Costs Upper.rate (host S F N C T x s) 8960 := by
  rcases host_cases S F T N C x hx s with ⟨m, hm, late, rfl⟩ | q
  · rw [host_late S F T N C m s late]; exact costs_map (Upper.costs_host F C m _ hm)
  · exact q.costs _ _
theorem leaves_host (x : Call S) (s : Real E) (hx : ¬ isOracle x) :
    Leaves (fun y => y.2.msgs.length ≤ s.msgs.length + 1) (host S F N C T x s) := by
  rcases host_cases S F T N C x hx s with ⟨m, hm, late, rfl⟩ | q
  · rw [host_late S F T N C m s late]; exact leaves_then (Upper.leaves_host F C m _) fun _ h => h
  · exact Out.leaves_mono q.leaves fun _ h => h.2.1 ▸ Nat.le_succ _
theorem costs_closing (f s) : Whole.Costs Upper.rate (closing C signed f s) (2 * s.msgs.length + 6) :=
  Whole.costs_le (n := 4) ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ =>
    ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩ (fun _ => Whole.costs_le (costs_mu ..) (fun _ => costs_add (m := 0) (costs_mus ..)
      fun _ => costs_pure) le_rfl) (by have := List.length_filter_le (· ≠ f.1) s.msgs; omega)
theorem costs_first : Whole.Costs Upper.rate (first F T N C) (1 * 3) :=
  costs_map (costs_map (costs_via (w := fun _ => 1) costs_ora (Whole.costs_of_calls (c := fun _ => true)
    (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => le_rfl)))
theorem leaves_first : Leaves (fun y => y.2.notes = ⟨[], [], []⟩ ∧ y.2.msgs = []) (first F T N C) := leaves_map _ fun _ => ⟨rfl, rfl⟩
variable {look : Cell → Bool} (hl : ∀ c, (look c).toNat ≤ Upper.rate c)
include hl in
theorem budget (P) (M : ℕ) : (event S F T N C signed P).Budget isOracle (onSide look)
    (fun s m => 9000 * m + 2 * s.msgs.length + 6) M (2 ^ 15 * (M + 2)) where
  first _ := spends_more (calls_lower hl (costs_first F T N C))
    (leaves_via (leaves_first F T N C) _) (by omega) fun y r h e => by rw [h.2, List.length_nil]; omega
  host x s m hx := spends_more (calls_lower hl (costs_host S F T N C x s (by simpa using hx)))
    (leaves_via (leaves_host S F T N C x s (by simpa using hx)) _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower hl (costs_map (costs_closing C signed a s))) (by omega)
theorem profile (P) : (event S F T N C signed P).Profile isOracle (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), congrArg lower (host_oracle ..), fun _ => weigh_side _ le_rfl⟩

/-! ## An event that needs two equal marks among these calls -/
theorem noDraw_closing (f s) : NoDraw (closing C signed f s) :=
  noDraw_bind (fun _ _ _ _ => trivial) fun _ => noDraw_bind (noDraw_mu _ _) fun _ => noDraw_bind (noDraw_mus ..) fun _ => noDraw_pure _
set_option exponentiation.threshold 600 in
include hl in
theorem marked_le {D : Type} (mark : (z : Cell) → z.Ans → D) (P : Read E → Prop) (Inv : Notes E → Hop.Seen Cell.Ans → Prop)
    (spread : ∀ z z' y', look z → look z' → z ≠ z' → (Cell.dist z).toOuterMeasure {y | mark z y = mark z' y'} ≤ .ofReal (1 / 2 ^ 512))
    (start : ∀ l, Inv ⟨[], [], []⟩ l)
    (keep : ∀ p x n l, Inv n l → Leaves (fun r => Inv r.1.2 r.2) ((noting F C p x n).serve (logger look) l))
    (fin : ∀ g f s l, Inv s.notes l → P (Hop.eval g (closing C signed f s)) →
      ¬ Hop.Apart mark (((asked g (closing C signed f s)).filter look).map (fun z => ⟨z, g z⟩) ++ l))
    (A : Adversary S E) (q M : ℕ) (b : Bounded A q M) : let n : ℝ := q + 2 ^ 15 * (M + 2)
    (event S F T N C signed P).chance A ≤ n * (n - 1) / 2 / 2 ^ 512 := by
  intro n
  have := (((collides _ _ _ _ (event S F T N C signed P) isOracle look A).2 (.counted q) 1 (2 ^ 15 * (M + 2))
    (profile S F T N C signed P) ((meets _ _ _ _ _).1 A q fun x => (b x).1)).1 _ mark (1 / 2 ^ 512) (by positivity) spread).1
    ((owns _ _ _ _ _ _ _ _ (event S F T N C signed P) isOracle (onSide look) A M fun x => (b x).2).2.1 _ _
      (budget S F T N C signed hl P M))
  refine (le_trans ?_ this).trans_eq (by simp only [Gains.counted, n]; push_cast; ring)
  refine le_logged Cell.dist isOracle look _ (fun s l => Inv s.notes l) ?_ (fun x s l hx i => ?_) (fun x s l hx i => ?_)
    (fun g f s l i => ⟨noDraw_map _ (noDraw_closing C signed f s), fun h => ?_⟩) A
  · exact Out.leaves_mono (Text.leaves_serve (leaves_first F T N C) _ _) fun r h => h.1 ▸ start _
  · rcases x with ((z | _ | _ | _) | _) | _ <;> try cases hx
    rw [host_oracle]; exact fun _ => i
  · rcases host_cases S F T N C x hx s with ⟨m, hm, late, rfl⟩ | q
    · rw [host_late S F T N C m s late, Upper.host_eq, hosting_code C _ _ m hm, map_twice, map_twice, Text.serve_map]
      exact leaves_then (leaves_nested Inv (keep _) _ _ _ i) fun _ h => h
    · exact Out.leaves_mono (q.serve _ l) fun r h => by rw [h.1.1, h.2]; exact i
  · rw [eval_map, decide_eq_true_eq] at h
    rw [asked_map]
    exact fin g f s l i h
theorem twin_le (A : Adversary S E) (q M : ℕ) (b : Bounded A q M) : let n : ℝ := q + 2 ^ 15 * (M + 2)
    (event S F T N C signed fun r => r.2.2.1 ∈ r.2.2.2).chance A ≤ n * (n - 1) / 2 / 2 ^ 512 := by
  refine marked_le S F T N C signed (look := watch) (by rintro (z | _); exacts [Bool.toNat_le _, le_rfl]) marks _ (fun _ _ => True)
    (Out.Mu.spread F T N .opened C) (fun _ => trivial) (fun _ _ _ _ _ => leaves_true _) (fun g f s l _ h => ?_) A q M b
  simp only [closing, eval_bind, eval_pure] at h
  refine twin_hit g s.play.world.table.pk f.1 s.msgs l (fun z m => ?_) (fun z m => ?_) h <;>
    simp only [closing, asked_bind, List.mem_append]
  exacts [.inl (.inr m), .inl (.inl (.inr m))]
theorem binding_le (A : Adversary S E) (q M : ℕ) (b : Bounded A q M) : let n : ℝ := q + 2 ^ 15 * (M + 2)
    (event S F T N C signed fun r => ¬ r.1.2.notes.Binding).chance A ≤ n * (n - 1) / 2 / 2 ^ 512 :=
  marked_le S F T N C signed (look := seals) (by rintro (z | _); exacts [Bool.toNat_le _, le_rfl]) stems _ Logged
    (Upper.spread_stems F T N C .opened fun _ => True) (fun _ => nofun) (Logged.keep F C)
    (fun g f s l i h apart => h (by simpa only [closing, eval_bind, eval_pure] using i.binding apart)) A q M b
end Graupel.Resets.After.Events
