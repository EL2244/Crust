import Potluck.Spec.PreGame
import Faest.Proof.Early
/-! An inequality that holds for every fixed hash function holds for the random oracle. -/
namespace Faest
open Prog
namespace Transfer
variable {m : Nat} {α : Type}

/-- Every query on every path. -/
noncomputable def queries : Prog (RO m) α → List Query
  | .pure _ => []
  | .unif n k => (List.finRange (n + 1)).flatMap fun i => queries (k i)
  | .query q k => q :: (Enum.elems : List (BitVec m)).flatMap fun a => queries (k a)

theorem wp_full (p : Prog (RO m) α) (f : α → Rat) {c : Cache m} (h : ∀ q ∈ queries p, (c.lookup q).isSome) :
    wp p c (fun r => f r.1) =
      (p.lift (S := RO m) (S' := Sig.empty) fun q => .pure ((c.lookup q).getD 0)).expect f := by
  induction p with
  | pure a => simp only [wp_pure, lift_pure, expect_pure]
  | unif n k ih =>
    simp only [wp_unif, lift_unif, expect_unif]
    exact avg_congr fun i => ih i fun q hq => h q (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hq⟩)
  | query q k ih =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h q List.mem_cons_self)
    change wp ((ask (S := RO m) q).bind k) c _ = _
    rw [wp_bind, wp_ask_hit ha, lift_query, pure_bind', ha]
    exact ih a fun q' hq => h q' (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, Enum.complete a, hq⟩))

end Transfer
open Transfer

theorem probROM_le_of_probWith {m : Nat} {p p₁ p₂ : Prog (RO m) Bool} {ε : Rat}
    (h : ∀ H, probWith H p ≤ probWith H p₁ + probWith H p₂ + ε) :
    probROM p ≤ probROM p₁ + probROM p₂ + ε := by
  let f : Bool → Rat := fun b => ind (b = true)
  suffices ∀ (l : List Query) (c : Cache m),
      (∀ q ∈ queries p ++ queries p₁ ++ queries p₂, q ∈ l ∨ (c.lookup q).isSome) →
      wp p c (fun r => f r.1) ≤ wp p₁ c (fun r => f r.1) + wp p₂ c (fun r => f r.1) + ε by
    simp only [probROM_eq]; exact this _ [] fun q hq => .inl hq
  intro l
  induction l with
  | nil =>
    intro c hc
    rw [wp_full p f (by grind), wp_full p₁ f (by grind), wp_full p₂ f (by grind)]
    simpa only [probWith, prob_eq] using h fun q => (c.lookup q).getD 0
  | cons x l ih =>
    intro c hc
    cases hx : c.lookup x with
    | some a => exact ih c (by grind)
    | none =>
      rw [wp_early p f hx, wp_early p₁ f hx, wp_early p₂ f hx, ← avg_add,
        ← avg_const (α := BitVec m) ε, ← avg_add]
      refine avg_mono fun b => ih _ fun q hq => ?_
      by_cases e : q = x
      · subst e; simp
      · rw [lookup_cons_ne e]; grind

end Faest
