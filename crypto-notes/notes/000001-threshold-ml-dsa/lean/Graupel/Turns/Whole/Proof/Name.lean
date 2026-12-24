import Graupel.Turns.Whole.Proof.WidePlan
/-! Graupel with tokens: two inputs with one name of a pad are equal, or the hash collides. -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Tokens
variable {E : Engine} {S : Setup E} {N : Links S} {l l' : List (HashIn S)}

def Apart (N : Links S) (l l' : List (HashIn S)) : Prop := ∀ a ∈ l, ∀ b ∈ l', N.hash a = N.hash b → a = b
def Fixed.Among (N : Links S) (B : Fixed S) (l : List (HashIn S)) : Prop := .task B.task ∈ l ∧ B.sidIn N ∈ l ∧ B.ridIn N ∈ l
theorem Apart.fixed (h : Apart N l l') {B B' : Fixed S} (a : B.Among N l) (a' : B'.Among N l') (e : B.rid N = B'.rid N) :
    B = B' := by
  obtain ⟨d₁, d₂, -, d₃, d₄⟩ := HashIn.bind.inj (h _ a.2.2 _ a'.2.2 e)
  obtain ⟨e₁, e₂, e₃, e₄⟩ := HashIn.sid.inj (h _ a.2.1 _ a'.2.1 d₁)
  have e₀ := HashIn.task.inj (h _ a.1 _ a'.1 e₁)
  cases B; cases B'; simp_all
theorem Apart.seeds (h : Apart N l l') {W W' : Content S} {r r' : Seeds}
    (a : W.toFixed.Among N l) (a' : W'.toFixed.Among N l')
    (c : W.chain N r ⊆ l) (c' : W'.chain N r' ⊆ l') (e : N.hash (W.seedsIn N r) = N.hash (W'.seedsIn N r')) :
    W = W' ∧ r = r' := by
  simp only [Content.chain, List.cons_subset] at c c'
  obtain ⟨e₁, rfl⟩ := HashIn.seeds.inj (h _ c.2.2.1 _ c'.2.2.1 e)
  obtain ⟨e₂, e₃, e₈, e₄⟩ := HashIn.request.inj (h _ c.2.1 _ c'.2.1 e₁)
  obtain ⟨e₅, e₆⟩ := HashIn.ready.inj (h _ c.1 _ c'.1 e₂)
  have e₇ := h.fixed a a' e₅
  cases W; cases W'; simp_all
theorem names : Names := fun E S N x y e => by
  refine or_iff_not_imp_right.2 fun n => ?_
  have h : Apart N (x.hashed N) (y.hashed N) := fun a ha b hb u => by_contra fun v => n ⟨a, ha, b, hb, v, u⟩
  have own (z : Input S) : z.batch.Among N (z.hashed N) := by simp [Input.hashed, Fixed.Among]
  have sub (W : Content S) (r : Seeds) (p : List (HashIn S)) : W.chain N r ⊆ p ++ W.chain N r := by simp
  have a := own x; have a' := own y
  cases x <;> cases y <;> simp only [Input.name, Prod.mk.injEq, reduceCtorEq, false_and, true_and, and_true] at e
  · obtain ⟨e, rfl⟩ := e
    exact congrArg (Input.w · _) (h.fixed a a' e)
  · obtain ⟨e, rfl, u⟩ := e
    obtain ⟨rfl, rfl⟩ := h.seeds a a' (sub _ _ [_, _, _, _]) (sub _ _ [_, _, _, _]) e
    simpa using h _ (by simp [Input.hashed]) _ (by simp [Input.hashed]) u
  · obtain ⟨e, rfl, u⟩ := e
    obtain ⟨d, rfl⟩ := HashIn.told.inj
      (h (Content.toldIn ..) (by simp [Input.hashed]) (Content.toldIn ..) (by simp [Input.hashed]) e)
    obtain ⟨rfl, rfl⟩ := h.seeds a a' (fun _ m => by simp [Input.hashed, m]) (fun _ m => by simp [Input.hashed, m]) d
    obtain ⟨u₁, u₂⟩ := HashIn.halves.inj (h (lockIn ..) (by simp [Input.hashed]) (lockIn ..) (by simp [Input.hashed]) u)
    have half (W : Content S) (r ls i ct) (c : Fin 5 → S.R) (k) : .half (c k) ∈ (Input.lock W r ls i ct c).hashed N := by
      simp only [Input.hashed, List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inr (.inr (.inr ⟨k, List.mem_finRange k, rfl⟩)))
    simp only [Input.lock.injEq, true_and]
    exact ⟨by simpa using h _ (by simp [Input.hashed]) _ (by simp [Input.hashed]) u₁,
      funext fun k => HashIn.half.inj (h _ (half ..) _ (half ..) (congrFun u₂ k))⟩
  · obtain ⟨-, e, rfl, u⟩ := e
    obtain ⟨d, rfl⟩ := HashIn.told.inj
      (h (Content.toldIn ..) (by simp [Input.hashed]) (Content.toldIn ..) (by simp [Input.hashed]) e)
    obtain ⟨rfl, rfl⟩ := h.seeds a a' (sub _ _ [_, _, _, _, _]) (sub _ _ [_, _, _, _, _]) d
    simpa using h _ (by simp [Input.hashed]) _ (by simp [Input.hashed]) u
  · cases h (.cts _) (by simp [Input.hashed]) (.weights _) (by simp [Input.hashed, Content.weightsIn]) e.2.2.2
  · cases h (.weights _) (by simp [Input.hashed, Content.weightsIn]) (.cts _) (by simp [Input.hashed]) e.2.2.2
  · obtain ⟨e, rfl, -⟩ := e
    obtain ⟨d, rfl⟩ := HashIn.told.inj
      (h (Content.toldIn ..) (by simp [Input.hashed]) (Content.toldIn ..) (by simp [Input.hashed]) e)
    obtain ⟨rfl, rfl⟩ := h.seeds a a' (sub _ _ [_, _, _, _, _]) (sub _ _ [_, _, _, _, _]) d
    rfl
end Graupel.Proof.Two.Whole.Wide.Tokens
