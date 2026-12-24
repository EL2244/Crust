import Ml87.Glaze.Centred.Proof.Plants.SessionsTie
import Ml87.Glaze.Centred.Proof.Plants.SessionsSums
-- A copy of `Glaze.Centred.Proof.Plants.SessionsTurns` at the constants of ML-DSA-87.
/-! # Each call keeps the tie -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Keyed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {test : ℕ → Pair → Prop} {n : Numbers} {Qr : ℕ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ} {i : Party Γ.ρ} {run : ℕ}

variable (C test X) in
def After (y : Inner π Γ) (a a' : y.Ans × Mach π D R) (g : Configs D R) (T : Table π Γ R₀) : Prop :=
  a.1 = a'.1 ∧ ∃ c, a'.2 = shade a.2 c ∧ Tie C test X (a.2.after C y a.1) c g T
variable (D C U test n Qr z u X) in
def Turn (y : Inner π Γ) : Prop := ∀ (m : Mach π D R) c g T b, Tidy C m b → Tie C test X m c g T → m.Fits C n Qr y →
  Side C z u test n Qr X (After C test X y) (answer test C U 5 z X y m) (answer test C U 6 z X y (shade m c)) g T
theorem note_same {m : Mach π D R} {c g} {T T' : Table π Γ R₀} (h : Tie C test X m c g T) (k : Keeps T T') (y) : Tie C test X (m.note y) c g T' := by
  cases y <;> exact h.same k (e₃ := fun _ a => by first | exact a | exact .inr a)

/-! ## Calls that are answered alike -/
theorem turn_hash (y) : Turn D C U test n Qr z u X (.hash y) := fun _ c _ _ _ _ h _ => .both (.hash _) fun _ _ k => ⟨rfl, c, rfl, h.same k⟩
theorem turn_ora (y) : Turn D C U test n Qr z u X (.ora y) := fun _ c _ _ _ _ h _ => .both (.safe _) fun _ _ k => ⟨rfl, c, rfl, note_same h k y⟩
theorem turn_read (y) : Turn D C U test n Qr z u X (.act i run (.ora y)) := fun _ c _ _ _ _ h _ => .both (.safe _) fun _ _ k => ⟨rfl, c, rfl, note_same h k y⟩
theorem turn_certified (kid s) : Turn D C U test n Qr z u X (.certified kid s) := fun _ c _ _ _ _ h _ => .pure ⟨rfl, c, rfl, h⟩
theorem turn_describe : Turn D C U test n Qr z u X (.act i run .describe) := fun _ c _ _ _ _ h _ => .pure ⟨rfl, c, rfl, h.same fun _ _ _ a => a⟩
theorem turn_toss : Turn D C U test n Qr z u X (.act i run .toss) := fun _ c _ _ _ _ h _ => .both (.sample _) fun _ _ k => ⟨rfl, c, rfl, h.same k⟩
theorem turn_deal (cm k keys) : Turn D C U test n Qr z u X (.act i run (.deal cm k keys)) := fun _ c _ _ _ _ h _ => by
  simp only [answer, acting, stopIf, false_and, if_false, pure_bind, reduceCtorEq, OfNat.ofNat_ne_zero]
  exact .both (.safe _) fun _ _ k => ⟨rfl, c, rfl, h.same k⟩
theorem turn_take (cm cms p) : Turn D C U test n Qr z u X (.act i run (.take cm cms p)) := fun _ c _ _ _ _ h _ => .both (.safe _) fun _ _ k => ⟨rfl, c, rfl, h.same k⟩
theorem turn_greet (cm sid) : Turn D C U test n Qr z u X (.act i run (.greet cm sid)) := fun _ c _ _ _ _ h _ => by
  simp only [answer, acting, stopIf, false_and, if_false, pure_bind, reduceCtorEq, OfNat.ofNat_ne_zero]
  exact .both (.safe _) fun _ _ k => ⟨rfl, c, rfl, h.same k⟩
theorem turn_meet (r s) : Turn D C U test n Qr z u X (.act i run (.meet r s)) := fun _ c _ _ _ _ h _ => .both (.safe _) fun _ _ k =>
  ⟨rfl, c, rfl, by simp only [Mach.after]; split <;> exact h.same k⟩
theorem turn_commit (r) : Turn D C U test n Qr z u X (.act i run (.commit r)) := fun _ c _ _ _ _ h _ => .both (.sample _) fun _ _ k => ⟨rfl, c, rfl, h.same k⟩
theorem turn_sign (t) : Turn D C U test n Qr z u X (.act i run (.sign t)) := fun _ c _ _ _ _ h _ => .both (.closed _) fun _ _ k => ⟨rfl, c, rfl, h.same k⟩
theorem turn_verify (l vk t s) : Turn D C U test n Qr z u X (.act i run (.verify l vk t s)) := fun _ c _ _ _ _ h _ => .pure ⟨rfl, c, rfl, h⟩
theorem turn_load (kid) : Turn D C U test n Qr z u X (.act i run (.load kid)) := fun _ c _ _ _ _ h _ => .pure ⟨rfl, c, rfl, h.same fun _ _ _ a => a⟩
theorem agreeing_side {m : Mach π D R} {c g T} (r out l) : Side C z u test n Qr X (fun a a' g' T' => a.1 = a'.1 ∧ a'.2 = shade a.2 c ∧ g' = g ∧ Keeps T T' ∧ ∃ v, a.2 = { m with agreed := v })
    (agreeing C U 5 X i r out l m) (agreeing C U 6 X i r out l (shade m c)) g T := by
  by_cases e : l ∈ C <;> simp only [agreeing, e, if_true, if_false]
  · exact .both (.fetch ..) fun _ _ k => ⟨rfl, rfl, rfl, k, _, rfl⟩
  · refine .both ?_ fun _ _ k => ⟨rfl, rfl, rfl, k, _, rfl⟩
    unfold cell; cases m.agreed _; exacts [.map _ (.sample _), .pure _]
theorem turn_agree (r l) : Turn D C U test n Qr z u X (.act i run (.agree r l)) := fun _ c _ _ _ _ h _ => (agreeing_side r true l).mono <| by
  rintro ⟨a, _⟩ ⟨_, _⟩ _ _ ⟨⟨⟩, ⟨⟩, rfl, k, v, ⟨⟩⟩
  exact ⟨rfl, c, rfl, h.same k⟩
theorem turn_check (r a) : Turn D C U test n Qr z u X (.act i run (.check r a)) := fun m c g T _ _ h _ => by
  have loop {α : Type} (p : Prog (Party Γ.ρ) (fun _ => B32) α) (v T') (k : Keeps T T') :
      Side C z u test n Qr X (fun a a' g' T' => a.1 = a'.1 ∧ a'.2 = shade a.2 c ∧ g' = g ∧ Keeps T T' ∧ ∃ v, a.2 = { m with agreed := v })
        (p.serve (agreeing C U 5 X i r false) { m with agreed := v }) (p.serve (agreeing C U 6 X i r false) (shade { m with agreed := v } c)) g T' := by
    induction p generalizing v T' with
    | ret a => exact .pure ⟨rfl, rfl, rfl, k, v, rfl⟩
    | draw l f ih => exact .draw l fun a _ => ih a v T' k
    | ask l f ih =>
      refine (agreeing_side r false l).bind ?_
      rintro ⟨a, _⟩ ⟨_, _⟩ _ T'' ⟨⟨⟩, ⟨⟩, rfl, k', v', ⟨⟩⟩
      exact ih a v' T'' (k.trans k')
  exact (loop _ m.agreed T fun _ _ _ a => a).map <| by
    rintro ⟨a, _⟩ ⟨_, _⟩ _ _ ⟨⟨⟩, ⟨⟩, rfl, k, v, ⟨⟩⟩
    exact ⟨rfl, c, rfl, h.same k⟩
theorem turn_coin (r) : Turn D C U test n Qr z u X (.act i run (.coin r)) := fun m c g T b y h _ => by
  simp only [answer, acting, Nat.reduceLeDiff, if_true, bind_assoc, pure_bind]
  refine .seq (.sample _) fun a T₁ k₁ => .seq (.safe _) fun _ T₂ k₂ => .pass fun _ => ?_
  simp only [numbering, Nat.reduceLeDiff, if_true]
  split
  · next f =>
    rw [dif_pos (by exact f)]
    simp only [map_bind, Functor.map_map]
    refine .seq (.safe _) fun _ T₃ k₃ => .seq (.sample _) fun _ T₄ k₄ => .seq (.across fun G => .ite (.pure _) ?_) fun _ T₅ k₅ => .both (.safe _) fun _ T₆ k₆ =>
      ⟨rfl, c, rfl, (h.same (k₁.trans (k₂.trans (k₃.trans (k₄.trans (k₅.trans k₆)))))).numbered y f.2.1 ..⟩
    exact .elim (.pure _) fun _ => .map _ (.safe _)
  · next f => rw [dif_neg (by exact f)]; exact .pure ⟨rfl, c, rfl, h.same (k₁.trans k₂)⟩
theorem turn_draw (r coins) : Turn D C U test n Qr z u X (.act i run (.draw r coins)) := fun m c g T b y h a => by
  obtain ⟨k, num⟩ := Option.ne_none_iff_exists'.1 a.2.2.2.1
  simp only [answer, acting, show (shade m c).number = m.number from rfl, num, Option.elim_some, true_and, Nat.reduceLeDiff, if_true, if_false, le_refl]
  refine .seq (.safe _) fun _ T₁ k₁ => .seq (.safe _) fun _ T₂ k₂ => .pass fun ok b g' H G G' _ e => ?_
  rw [val_pure, val_map, val_offer, offering, mean_lawWith_pure, eq_true a.1, true_implies]
  refine e _ _ _ _ _ _ ⟨rfl, c, rfl, (h.same (k₁.trans k₂)).drew a.1 num a.2.2.2.2.2.2 ?_ y _⟩
  by_contra f; exact ok (.inr fun _ e => by cases e; exact f)

end Glaze.Game.Generated.Plants.Keyed
