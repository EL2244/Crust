import Ogive.Statement.Adaptive
import Ogive.Proof.Shared.Approvals
/-! # Adaptive corruption: the games between, the steps, and the join -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
variable {f : Form} {slots : Bool} {Γ : Setting}

namespace Adaptive
/-- The guess u fits the corruption, and the goal of the static game beside u holds. -/
def fits (u : Γ.Party) (new : Goal f (Γ.beside u)) : Aim f Γ := fun bad log msg => (∀ v ∈ bad, v = u) ∧ new (log.map (Entry.recast u)) msg
/-- The goal holds on each part of a log on which it holds. -/
def Falls (new : Goal f Γ) : Prop := ∀ log log' msg, (∀ e ∈ log', e ∈ log) → new log msg → new log' msg
/-- The relations between the goals. -/
def Goals : Prop := ∀ (f : Form) (Γ : Setting), Falls (f := f) (Γ := Γ) Ogive.Unopened ∧ Falls (f := f) (Γ := Γ) Ogive.Unapproved ∧
  ∀ bad log msg, (Unopened (f := f) (Γ := Γ) bad log msg ↔ ∃ u, fits u Ogive.Unopened bad log msg) ∧
    (2 ≤ Γ.T → Unapproved bad log msg → ∃ u, fits u Ogive.Unapproved bad log msg) ∧
    ∀ u, bad = some u → fits u Ogive.Unapproved bad log msg → Unapproved bad log msg
theorem sum_le_card {c : ℝ} {x : Γ.Party → ℝ} (h : ∀ u, x u ≤ c) : ∑ u, x u ≤ Γ.N * c :=
  (sum_le_card_nsmul _ _ _ fun u _ => h u).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
end Adaptive
open Adaptive

namespace Three.Adaptive
abbrev World (Γ : Setting) := (Rho × Mat) × (Γ.Party → Option Pair) × State Γ
def first {Z : Type} {V : Z → Type} : Prog Z V ((Rho × Mat) × World Γ) := do
  let a ← sample (unif (Rho × Mat)); let x ← sample (each Γ.N fun _ => Γ.D.piece); pure (a, a, x, .start)
def host : (c : Ora .three Γ ⊕ Act Γ) → World Γ → Code Γ (Reply Γ c × World Γ)
  | .inl z, w => (·, w) <$> shown w.2.2.bad z
  | .inr c, w => (fun r => (r.1, w.1, w.2.1, r.2)) <$> answer w.1 w.2.1 c w.2.2
def verdict (new : Aim .three Γ) (o : Forgery) (w : World Γ) : Code Γ Bool :=
  w.2.2.key.elim (pure false) fun s => wins (new w.2.2.bad) (.of w.1 (vector w.1.2 s)) w.2.2.log o
variable (u : Γ.Party)
/-- The adaptive game on the oracles of the static game beside u. -/
def moved (new : Aim .three Γ) : Game (Rho × Mat) (Reply Γ) Forgery :=
  .on Ora.law first (fun c w => recast u (host c w)) fun o w => recast u (verdict new o w)
/-- A kit from the number E and the uniform values y. -/
def kitOf (hid : Fin 3 → Prop) (x : Kit Γ) (E : ℕ) (y : Kit Γ) : Kit Γ :=
  let r (g : Fin 3) := if hid g then y.1 g else x.1 g
  let b (g : Fin 3) := if hid g then y.2 g else x.2 g
  let l : Fin 3 := if hid 0 then 0 else if hid 1 then 1 else 2
  (r, update b l fun v => Γ.ρ.verdict E (∑ g, r g) v + b (l + 1) v + b (l + 2) v)
/-- The kits of a pool, from the cells of the static game. -/
def cellKits (v : Γ.Party) (pid : Hash) (S : Seats Γ) (x : Named Γ) : Code (Γ.beside u) (Named Γ) := listed <$> each 4096 fun n => do
  let E ← F (.number pid n); let r ← each (β := Γ.ρ.Circle) 3 fun g => F (.mask pid n g)
  let b ← each (β := Γ.ρ.Circle → ZMod 2) 3 fun g => F (.piece pid n g)
  pure (kitOf (v ∉ S.group ·) (x.mask n, x.piece n) E (r, b))
/-- The toss draws the values of the groups of u as the reduction does, and reads all else from cells. -/
def cellHost : (c : Ora .three Γ ⊕ Act Γ) → World Γ → Code (Γ.beside u) (Reply Γ c × World Γ)
  | .inr (.move (.toss pid named)), w => let σ := w.2.2
    ((σ.making pid).filter fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa).elim (pure (none, w)) fun P => do
      let x ← if σ.bad.isSome then pure named else listed <$> sample (unif _)
      let y ← cellKits u (σ.bad.getD u) pid P.S x; let toss ← sample (unif Hash)
      pure (some toss, w.1, w.2.1, { σ with making := update σ.making pid (some { P with tossed := some (toss, y) }), attempts := σ.attempts + P.J })
  | c, w => recast u (host c w)
def celled (new : Aim .three Γ) : Game (Rho × Mat) (Reply Γ) Forgery := .on Ora.law first (cellHost u) fun o w => recast u (verdict new o w)

def Sums : Prop := ∀ (Γ : Setting) (𝒜 : Adversary Γ) (new : Aim .three Γ),
  (∀ news : Γ.Party → Aim .three Γ, (∀ b l m, new b l m → ∃ u, news u b l m) → (game new).chance 𝒜 ≤ ∑ u, (game (news u)).chance 𝒜) ∧
  ∀ new' : Aim .three Γ, (∀ b l m, new b l m → new' b l m) → (game new).chance 𝒜 ≤ (game new').chance 𝒜
def Moves : Prop := ∀ (Γ : Setting) u (𝒜 : Adversary Γ) new, (game new).chance 𝒜 = (moved u new).chance 𝒜
def Cells : Prop := ∀ (Γ : Setting) u (𝒜 : Adversary Γ) new, (moved u new).chance 𝒜 = (celled u new).chance 𝒜
def Follows : Prop := ∀ (Γ : Setting) u (𝒜 : Adversary Γ) new, Falls new → (celled u (fits u new)).chance 𝒜 ≤ (Three.game new).chance (guess u 𝒜)
def Leads : Prop := ∀ (Γ : Setting) (B : Three.Adversary Γ) (new : Goal .three Γ),
  (Three.game new).chance B ≤ (celled Γ.u fun bad log msg => bad = some Γ.u ∧ fits Γ.u new bad log msg).chance (early B)

theorem guess_of (goals : Goals) (sums : Sums) (moves : Moves) (cells : Cells) (follows : Follows) : Guess := fun Γ 𝒜 =>
  have step (u) (new) (h : Falls new) : (game (fits u new)).chance 𝒜 ≤ (Three.game new).chance (guess u 𝒜) :=
    ((moves Γ u 𝒜 _).trans (cells Γ u 𝒜 _)).trans_le (follows Γ u 𝒜 new h)
  ⟨((sums Γ 𝒜 _).1 _ fun b l m => ((goals _ Γ).2.2 b l m).1.1).trans (sum_le_sum fun u _ => step u _ (goals _ _).1),
    fun T => ((sums Γ 𝒜 _).1 _ fun b l m => ((goals _ Γ).2.2 b l m).2.1 T).trans (sum_le_sum fun u _ => step u _ (goals _ _).2.1)⟩
theorem unforgeable_of (g : Guess) (costs : Costs) (static : Three.Unforgeable) : Unforgeable := fun Γ κ δ fit near 𝒜 q n c =>
  have s (u) := static (Γ.beside u) κ δ fit near (guess u 𝒜) _ n (costs Γ 𝒜 q n u c)
  ⟨(g Γ 𝒜).1.trans (sum_le_sum fun u _ => s u), fun T => ((g Γ 𝒜).2 T).trans (sum_le_sum fun u _ => (approvals _ _).trans (s u))⟩
theorem inNumbers_of (g : Guess) (costs : Costs) (static : Three.InNumbers) : InNumbers := fun r hr Γ row cap 𝒜 q n c x low lv =>
  have s (u) := static r hr (Γ.beside u) row cap (guess u 𝒜) _ n (costs Γ 𝒜 q n u c) x low (lv u)
  ⟨(g Γ 𝒜).1.trans (sum_le_card s), fun T => ((g Γ 𝒜).2 T).trans (sum_le_card fun u => (approvals _ _).trans (s u))⟩
theorem covers_of (goals : Goals) (sums : Sums) (moves : Moves) (cells : Cells) (leads : Leads) : Covers := fun Γ B =>
  have step (new : Goal .three Γ) := (leads Γ B new).trans_eq ((moves Γ Γ.u _ _).trans (cells Γ Γ.u _ _)).symm
  ⟨(step _).trans ((sums Γ _ _).2 _ fun b l m h => ((goals _ Γ).2.2 b l m).1.2 ⟨_, h.2⟩),
    (step _).trans ((sums Γ _ _).2 _ fun b l m h => ((goals _ Γ).2.2 b l m).2.2 _ h.1 h.2)⟩
end Three.Adaptive

namespace Pairs.Adaptive
abbrev World (slots : Bool) (Γ : Setting) := (Rho × Mat) × (Fin 2 → Option Pair) × State slots Γ
def first {Z : Type} {V : Z → Type} : Prog Z V ((Rho × Mat) × World slots Γ) := do
  let a ← sample (unif (Rho × Mat)); let x ← sample (each 2 fun _ => Γ.D.piece); pure (a, a, x, .start)
def host : (c : Ora (.pairs slots) Γ ⊕ Act slots Γ) → World slots Γ → Code slots Γ (Reply slots Γ c × World slots Γ)
  | .inl z, w => (·, w) <$> shown w.2.2.bad z
  | .inr c, w => (fun r => (r.1, w.1, w.2.1, r.2)) <$> answer w.1 w.2.1 c w.2.2
def verdict (new : Aim (.pairs slots) Γ) (o : Forgery) (w : World slots Γ) : Code slots Γ Bool :=
  w.2.2.key.elim (pure false) fun s => wins (new w.2.2.bad) (.of w.1 (vector w.1.2 s)) w.2.2.log o
/-- The adaptive game on the oracles of the static game beside u. -/
def moved (u : Γ.Party) (new : Aim (.pairs slots) Γ) : Game (Rho × Mat) (Reply slots Γ) Forgery :=
  .on Ora.law first (fun c w => recast u (host c w)) fun o w => recast u (verdict new o w)

def Sums : Prop := ∀ slots (Γ : Setting) (𝒜 : Adversary slots Γ) (new : Aim (.pairs slots) Γ),
  (∀ news : Γ.Party → Aim (.pairs slots) Γ, (∀ b l m, new b l m → ∃ u, news u b l m) → (game new).chance 𝒜 ≤ ∑ u, (game (news u)).chance 𝒜) ∧
  ∀ new' : Aim (.pairs slots) Γ, (∀ b l m, new b l m → new' b l m) → (game new).chance 𝒜 ≤ (game new').chance 𝒜
def Moves : Prop := ∀ slots (Γ : Setting) u (𝒜 : Adversary slots Γ) new, (game new).chance 𝒜 = (moved u new).chance 𝒜
def Follows : Prop := ∀ slots (Γ : Setting) u (𝒜 : Adversary slots Γ) new, Falls new →
  (moved u (fits u new)).chance 𝒜 ≤ (Pairs.game new).chance (guess u 𝒜)
def Leads : Prop := ∀ slots (Γ : Setting) (B : Pairs.Adversary slots Γ) (new : Goal (.pairs slots) Γ),
  (Pairs.game new).chance B ≤ (moved Γ.u fun bad log msg => bad = some Γ.u ∧ fits Γ.u new bad log msg).chance (early B)

theorem guess_of (goals : Goals) (sums : Sums) (moves : Moves) (follows : Follows) : Guess := fun slots Γ 𝒜 =>
  have step (u) (new) (h : Falls new) : (game (fits u new)).chance 𝒜 ≤ (Pairs.game new).chance (guess u 𝒜) :=
    (moves slots Γ u 𝒜 _).trans_le (follows slots Γ u 𝒜 new h)
  ⟨((sums slots Γ 𝒜 _).1 _ fun b l m => ((goals _ Γ).2.2 b l m).1.1).trans (sum_le_sum fun u _ => step u _ (goals _ _).1),
    fun T => ((sums slots Γ 𝒜 _).1 _ fun b l m => ((goals _ Γ).2.2 b l m).2.1 T).trans (sum_le_sum fun u _ => step u _ (goals _ _).2.1)⟩
theorem unforgeable_of (g : Guess) (costs : Costs) (static : Pairs.Unforgeable) : Unforgeable := fun slots Γ K α δp δn row α2 near 𝒜 q n c =>
  have s (u) := static slots (Γ.beside u) K α δp δn row α2 near (guess u 𝒜) _ n (costs slots Γ 𝒜 q n u c)
  ⟨(g slots Γ 𝒜).1.trans (sum_le_sum fun u _ => s u), fun T => ((g slots Γ 𝒜).2 T).trans (sum_le_sum fun u _ => (approvals _ _ _).trans (s u))⟩
theorem inNumbers_of (g : Guess) (costs : Costs) (static : Pairs.InNumbers) : InNumbers := fun r hr slots Γ row cap 𝒜 q n c key target k0 t0 lk lt =>
  have s (u) := static r hr slots (Γ.beside u) row cap (guess u 𝒜) _ n (costs slots Γ 𝒜 q n u c) key target k0 t0 (lk u) (lt u)
  ⟨(g slots Γ 𝒜).1.trans (sum_le_card s), fun T => ((g slots Γ 𝒜).2 T).trans (sum_le_card fun u => (approvals _ _ _).trans (s u))⟩
theorem covers_of (goals : Goals) (sums : Sums) (moves : Moves) (leads : Leads) : Covers := fun slots Γ B =>
  have step (new : Goal (.pairs slots) Γ) := (leads slots Γ B new).trans_eq (moves slots Γ Γ.u _ _).symm
  ⟨(step _).trans ((sums slots Γ _ _).2 _ fun b l m h => ((goals _ Γ).2.2 b l m).1.2 ⟨_, h.2⟩),
    (step _).trans ((sums slots Γ _ _).2 _ fun b l m h => ((goals _ Γ).2.2 b l m).2.2 _ h.1 h.2)⟩
end Pairs.Adaptive
end Ogive
