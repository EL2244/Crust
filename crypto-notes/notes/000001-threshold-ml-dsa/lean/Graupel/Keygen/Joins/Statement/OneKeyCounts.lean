import Graupel.Keygen.Joins.Statement.Moving
import Graupel.Keygen.Joins.Statement.Solvers
/-! # One ML-KEM key for key generation and the later game: calls and prices

Each solver for the KEM, the PRF or the hash of key generation runs the later game, so its calls are counted from the calls of that game: k
calls of oracles and e calls of the exchange for a message, and l and e for the last step. The units and limits are those of Solvers. The
prices read G and H as one function under one key, on whole contexts. This function is no PRF on that domain, since it does not read the
slot. So the premise is on the named solvers alone, and no claim takes it to the inputs of G as written. A goal by points has no l, so Solvers
and Returns say nothing there. No claim counts work, the engine's solvers,
or the private oracles of the solvers in Sides. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Function Common Common.Channels MoulinUnaided _root_.Graupel.Keygen.Joins
section
variable {K₀ P D α : Type} {κ : Capsule K₀} {σ : Slots} (F : Opener κ σ P D α)
/-- On all paths, a move that is marked as a call of an oracle costs one such call, and another move costs k of them and e calls of the exchange. -/
def Spends (k e : ℕ) : Prop := ∀ x s, (F.answer x s).Calls Sum.isLeft (if F.isOracle x then 1 else k) ∧
  (F.answer x s).Calls Sum.isRight (if F.isOracle x then 0 else e)
/-- On all paths, the last step costs l calls of oracles and e calls of the exchange. -/
def Closes (l e : ℕ) : Prop := ∀ a s, (F.last a s).Calls Sum.isLeft l ∧ (F.last a s).Calls Sum.isRight e
end
abbrev Keyed (p : ∀ T N C R (J : Joint (Program.setup T N C R)) (α K₀ P : Type) (κ : Capsule K₀) (σ : Slots) (_ : Opener κ σ P J.late.Hist α)
    [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin N) (_ : K₀ → Written.Input (OnKem.format J) κ → Key)
    (_ : K₀ → P × Fin σ.U × κ.CT → Key), Prop) : Prop :=
  ∀ T N C R J α K₀ P κ σ F [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G H, p T N C R J α K₀ P κ σ F party G H
/-- **The adversaries that Within names** make qH + 9 (M + d) calls of oracles and M + d + 1 messages at most, before and after the step back. -/
def Named : Prop := Keyed fun _ _ _ _ _ _ _ _ _ _ F _ _ _ party G H => ∀ loads Q L n qH q₂ M m q₁ d (A : Adversary loads F Q H),
  Bounded A qH q₂ M m q₁ → (∀ y, (A y).Calls Sum.isRight d) → ∀ g, let B := guessed L n (kept (Own.passed (absorbed party G A))) g
  Ideal.Counted B (qH + 9 * (M + d)) (M + d + 1) ∧
    Ideal.Counted (retold (X := ideal F party G H) (Y := holding F party G H) id (fun _ => id) B) (qH + 9 * (M + d)) (M + d + 1)
/-- **The solvers of keyTerms are counted**, for the caps of Own.Solvers. A host decapsulates e (M + 1) more capsules for the later game. -/
def Solvers : Prop := Keyed fun _ _ _ _ J _ _ _ _ _ F _ _ _ party G H => ∀ loads Q L n (A : Adversary loads F Q H) qH q₂ M m d k e l,
  132 ≤ k → Spends F k e → Closes F l e →
  let Cap (c) (b) (j) := ∀ y, (A y).Calls (Sum.elim (Program.wireMark (among' c ∘ .inl) b) fun _ => false) j
  Cap isOracle false qH → Cap isHash false q₂ → Cap isMessage true M →
  (∀ y, (A y).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m) →
  (∀ y j, (A y).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d) → let c := qH + q₂ + k * M + l
  Crossed.Counted party (joint party G H) J.prf J.flat (reading L n A) (.random Outer.dist) (c + M) (384 * M + 1280 * m) (d + e * (M + 1)) ∧
  Law.Calls Sum.isLeft (played L n party G A) c ∧ Law.Calls Sum.isRight (played L n party G A) M
/-- **The solvers of back are counted**: calls of oracles, and then calls of the challenge. -/
def Returns : Prop := Keyed fun _ _ _ _ _ _ _ _ _ _ F _ _ _ party G H => ∀ (B : Ideal.Adversary (ideal F party G H)) qH M k e l,
  1 ≤ e → Spends F k e → Closes F l e → Ideal.Counted B qH M → let F₀ := joint party G H; let D := network party G B
  let Few {Y : Type} {V : Y → Type} (p : Prog (Oracle ⊕ Y) (Two Oracle.Ans V) Prop) :=
    Law.Calls Sum.isLeft p (qH + k * M + l + 3) ∧ Law.Calls Sum.isRight p (e * (M + 1))
  (∀ a w, Few (toCca F₀ D a w)) ∧ Few (toPrfOfSlots F₀ D) ∧ ∀ i, Few (toOneKey F₀ i (toPrfOfSlots F₀ D))
/-- **The terms are at most σ.n (ε + 3 ε') and σ.n (δ + ε + ε')** for σ.n capsules that fail with chance δ, if each solver against IND-CCA gains
ε at most and each solver against a PRF under one key gains ε' at most. -/
def Priced : Prop := Keyed fun _ _ _ _ J _ _ _ κ σ F _ _ _ party G H => ∀ ε ε', let F₀ := joint party G H
  (∀ loads Q L n (A : Adversary loads F Q H), let D := reading L n A; let E := Env.random Outer.dist
    Crossed.Hard party F₀ J.prf J.flat D E ε ε' → Crossed.terms party F₀ J.prf J.flat D E ≤ σ.n * (ε + 3 * ε')) ∧
  ∀ B : Ideal.Adversary (ideal F party G H), let D := network party G B; let E := Env.random Oracle.dist
    (∀ a, κ.kem.cca E (toCca F₀ D a) ≤ ε) → (∀ i, Common.prf E (fun k x => pure (F₀ k x)) (toOneKey F₀ i (toPrfOfSlots F₀ D)) ≤ ε') →
    back party G B ≤ σ.n * (κ.failure + ε + ε')
end Graupel.Keygen.Links.Joins.OneKey

namespace Graupel.Reshare.Joins
open Classical Common Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Links.Joins.OneKey (Spends Closes)
/-- **The calls of the four solvers of sides to their problems**, for M messages and d calls for γ. -/
def Sides.Counted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (Z : Type) (γ : Key → kem.CT → Z → Key) (F : Prims E L (kem.showing γ).CT) C M d,
  let Caps {α : Type} (A : Sides.Asking F α) := ∀ i, Law.Calls (Sum.elim (!AfterKeygen.isOracle F ·) fun _ => false) (A i) M ∧ Law.Calls Sum.isRight (A i) d
  let Few B := ∀ back, (∀ x, Asks ((Sides.toKems F C back).run B x) (2 ^ 9 * M + d)) ∧ Asks ((Sides.toBoth F C back).run B ()) (2 ^ 14 * M + d)
  (∀ A, Caps A → Few ((Sides.passing (AfterKeygen.toStores F C)).run (Sides.blind A))) ∧
  ∀ n A, Caps A → Few ((Sides.passing (Strong.Generated.onReal F C n).stores).run (Sides.blind A))
/-- **The calls of the later game of Moving, of the adversary in Sides and of the solver of clash.** The first two counts are those of the game of
Resharing on all its oracles. In opener and held a call of the oracle for weights is a draw and costs nothing. -/
def Moving.Light : Prop := ∀ (c : Count) (E : Evaluator) (L : Line) (kem : Kem) (C : Finset (Seat L)) R
  (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) (σ : Slots) [AddCommGroup Key] (party : Fin σ.U → Fin (L.n 0)) G (F : Prims E L kem.CT),
  let kem' := Moving.shown C J party G
  (moving (kem := kem') F C J.late c plainGoal id).Ends 4 ∧ Closes (Moving.opener C J party G F c plainGoal id) 4 257 ∧
  ∀ (α : Type) win (out : α → α), (moving (kem := kem') F C J.late c win out).Moves 8960 ∧ Spends (Moving.opener C J party G F c win out) 8960 257 ∧
    ∀ (B : Ideal.Adversary (Moving.held C J party G F c win out)) qH M, Ideal.Counted B qH M →
      (∀ y, Law.Calls (Sum.elim (!AfterKeygen.isOracle _ ·) fun _ => false) (Moving.asking B y) M ∧ Law.Calls Sum.isRight (Moving.asking B y) M) ∧
      Law.Calls (fun _ => true) (Ideal.play (L.t 0) (L.n 0) (bad C 0) _ call seeds B) (qH + 8960 * M + 3)
end Graupel.Reshare.Joins
