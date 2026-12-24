import Rime.Estimates.Repair.Proof.KeyGeneration.NameTool
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {Q Q' α β γ σ Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
abbrev Move (V : Z → Type) (V' : Z' → Type) := (z : Z) → (z' : Z') × (V' z' → V z)
def Move.route (m : Move V V') (z : Z) : Prog Z' V' (V z) := (m z).2 <$> call (m z).1
theorem on_move (tl : Tools) {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (m : Move V V') (back : Z' → Z)
    (inv : ∀ z, back (m z).1 = z) (law : ∀ z, (ν' (m z).1).map (m z).2 = ν z) (μ : PMF γ) (init : γ → σ)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (B : Unit → Prog Q R α) :
    (Game.on ν' (begin μ init) (fun x s => (h x s).via m.route) fun a s => (l a s).via m.route).chance B =
      (Game.on ν (begin μ init) h l).chance B :=
  on_via m.route (fun p => tl.tables.1 _ _ _ _ _ ν ν' (fun z => (m z).1) (fun z => (m z).2) p (LeftInverse.injective inv) law)
    (begin μ init) h l B
theorem serve_unit (H : (z : Z) → Unit → Prog Z' V' (V z × Unit)) (p : Prog Z V β) (t : Unit) :
    Prod.fst <$> p.serve H t = p.via fun z => Prod.fst <$> H z () := serve_fst (fun _ _ => rfl) p t
theorem via_self (p : Prog Z V β) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
def spoil (ν : (z : Z) → PMF (V z)) (c : Z → Prop) (z : Z) : Prog Z V (V z) := if c z then call z else sample (ν z)
theorem asks_of_via {ν : (z : Z) → PMF (V z)} {c : Z → Prop} {p : Prog Z V β} (h : p.via call = p.via (spoil ν c)) : Asks c p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (congrFun (eq_of_heq (Prog.draw.inj h).2.2) b)
  | ask z k ih =>
    by_cases e : c z
    · refine ⟨e, fun b => ih b ?_⟩
      have : Prog.ask z (fun y => (k y).via call) = (spoil ν c z).bind fun y => (k y).via (spoil ν c) := h
      rw [spoil, if_pos e] at this; exact congrFun (eq_of_heq (Prog.ask.inj this).2) b
    · have : Prog.ask z (fun y => (k y).via call) = (spoil ν c z).bind fun y => (k y).via (spoil ν c) := h
      rw [spoil, if_neg e] at this; exact nomatch this
theorem calls_move (c : Z' → Bool) (m : Move V V') (z : Z) : Law.Calls c (m.route z) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem weigh_move {o' : Q' → Bool} {Z₀ : Type} {V₀ : Z₀ → Type} (m : Move V (Two R' V₀)) (z : Z) (h : ∀ x, (m z).1 = .inl x → o' x) (k : ℕ) :
    Weigh o' k (m.route z) (max k 1) := by
  unfold Move.route; rcases e : m z with ⟨x | y, f⟩
  · exact weigh_map _ (weigh_below (h x (by rw [e])) (le_max_left ..))
  · exact weigh_map _ (weigh_side _ (le_max_right ..))
theorem card_bytes (n : ℕ) : (Fintype.card (B n) : ℝ) = 2 ^ (8 * n) := by
  simp only [Fintype.card_fun, Fintype.card_fin, pow_mul]; norm_num
end Rime.Estimates.Repair.Still.Keygen.NP
