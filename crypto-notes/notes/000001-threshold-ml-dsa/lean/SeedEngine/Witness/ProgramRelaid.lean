import SeedEngine.Proof.PlainSeparates
import SeedEngine.Proof.PlainRun

/-! # Other layouts of the check

The rules on masks, claims and gaps do not read the order of a tree, the weights of rows or the folds. So a program that meets
all rules meets them with another layout, if the new weights separate false rows and keep the sums of joined
products, and the folds stay, or go among `3f + 1`. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Setting Proof.Plain

variable {G : Setting} [G.Chosen] (P : G.Program) (order : G.H → ℕ → ℕ) (pair : G.Line → G.A × Option G.B)
  (scale : (c : G.Rg) → G.Line → (G.ring c).Λ) (blocks : G.Rg → List ℕ)

/-- The program with other orders of trees, weights of rows and folds. -/
def relaid : G.Program := { P with order := order, pair := pair, scale := scale, blocks := blocks }

theorem relaid_run (h x named r) : (relaid P order pair scale blocks).run h x named r = P.run h x named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    rw [run_succ, run_succ, ih]
    rfl

theorem relaid_prods (c o W v l) : ((relaid P order pair scale blocks).row c o W v l).prods = (P.row c o W v l).prods := by
  cases l with
  | layer j i =>
    cases c with
    | two =>
      simp only [Program.row, Program.linkRow, Program.stage, ends_iff]
      by_cases e : j ∈ P.dealers ∧ ∃ k < P.layers j, i.val + 1 = parts (k + 1)
      · rw [if_pos e, if_pos (by exact e)]
        rfl
      · rw [if_neg e, if_neg (by exact e)]
    | _ => rfl
  | _ => cases c <;> rfl

theorem relaid_entries (c o W v s) :
    ((relaid P order pair scale blocks).entries c o W v s).length = (P.entries c o W v s).length := by
  simp only [Program.entries, List.length_flatMap, List.length_map, relaid_prods]
  rfl

theorem relaid_products (c o W v s) :
    ((relaid P order pair scale blocks).products c o W v s).length = (P.products c o W v s).length := by
  rw [Program.products, Program.products, show (relaid P order pair scale blocks).joins = P.joins from rfl]
  cases P.joins c s
  exacts [relaid_entries .., (List.length_map _).trans (List.length_map _).symm]

variable {P order pair scale blocks} {X X' : G.Profile} {M : G.Matching}

theorem shape_relaid (h : P.Shape X) (rowed : X.rowed = X'.rowed) (used : X.used = X'.used)
    (hb : blocks = P.blocks ∨ (blocks = fun _ => []) ∧ 3 * G.f + 1 ≤ #P.preparers)
    (joins : (relaid P order pair scale blocks).Joins := by exact SeedEngine.Setting.Program.joins_alone rfl) :
    (relaid P order pair scale blocks).Shape X' :=
  { h with
    joins := joins
    link := rowed ▸ used ▸ h.link
    rowed := rowed ▸ h.rowed
    blocks := fun c => by
      rcases hb with rfl | ⟨rfl, -⟩
      exacts [rowed ▸ h.blocks c, ⟨Nat.zero_le _, nofun, fun e => absurd rfl e⟩]
    folds := fun c o W v s => by
      rcases hb with rfl | ⟨rfl, many⟩
      · have := h.folds c o W v s
        by_cases e : P.Folds c
        · rw [if_pos e] at this
          rwa [if_pos (by exact e), relaid_products]
        · rw [if_neg e] at this
          rw [if_neg (by exact e)]
          exact this.imp_left fun z => List.eq_nil_of_length_eq_zero (by rw [relaid_entries, z]; rfl)
      · rw [if_neg fun e => e rfl]
        exact .inr many
    rings := fun R e => ⟨(h.rings R e).1, used ▸ (h.rings R e).2.1, fun c hc => (h.rings R e).2.2 c <| by
      rcases hb with rfl | ⟨rfl, -⟩
      exacts [hc, hc.imp_right fun a => .inr (a.resolve_left fun f => f rfl)]⟩ }

/-- The rules carry over to another layout. -/
theorem good_relaid (h : P.Good M X) (rowed : X.rowed = X'.rowed) (used : X.used = X'.used)
    (hb : blocks = P.blocks ∨ (blocks = fun _ => []) ∧ 3 * G.f + 1 ≤ #P.preparers)
    (sep : (relaid P order pair scale blocks).Separates)
    (joins : (relaid P order pair scale blocks).Joins := by exact SeedEngine.Setting.Program.joins_alone rfl) :
    (relaid P order pair scale blocks).Good M X' :=
  { h with
    shape := shape_relaid h.shape rowed used hb joins
    separates := sep
    cancels := fun a b x named r => by
      rw [relaid_run, relaid_run]
      exact h.cancels a b x named r }

end SeedEngine.Witness
