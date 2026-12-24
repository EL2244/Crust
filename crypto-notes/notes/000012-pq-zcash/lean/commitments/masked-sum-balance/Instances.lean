import Parameters
import CommittedPads
/-! Closed instances of the checks and relations that the theorems on balance assume. -/
namespace MaskedSum
open Finset

namespace Sample

/-- A toy hash that reads the salt of a descriptor and the amount of a note. -/
def spread : Input → Dig
  | .inl _ => 0
  | .inr (.inl x) => x.1
  | .inr (.inr x) => x.2.castLE (by norm_num)

/-- The honest transaction of Alice and Bob passes the checks, both parts meet the relation, and the values balance. -/
theorem honest_met (w γ : R) (ρ : Dig) :
    let t := tx spread 100 101 w (-w) γ (ρ, 10) (ρ, 3) (ρ, 2) (ρ, 8) 1
    let ws := [(part spread 100 w (ρ, 10) (ρ, 3), ()), (part spread 101 (-w) (ρ, 2) (ρ, 8), ())]
    t.Checks spread ∧ List.Forall₂ (scheme.Rel spread fun _ _ _ => True) (t.stmts γ) ws ∧ t.Balanced ws :=
  honest spread 100 101 w γ ρ (show (100 : Dig) ≠ 101 by decide +kernel)

/-- The hypotheses of solution_of_unbalanced hold together, on an opening whose seven inputs have different digests. -/
theorem unbalanced_met (w γ : R) (ρ : Dig) :
    let t := tx spread 100 101 w (γ - w) γ (ρ, 10) (ρ, 3) (ρ, 2) (ρ, 9) 1
    let ws := [(part spread 100 w (ρ, 10) (ρ, 3), ()), (part spread 101 (γ - w) (ρ, 2) (ρ, 9), ())]
    (∀ c, (scheme.code c).Fits (scheme.N c) (scheme.vmax c)) ∧ t.Checks spread ∧
      List.Forall₂ (scheme.Rel spread fun _ _ _ => True) (t.stmts γ) ws ∧ ¬ t.Balanced ws ∧
      ((t.opening ws).2.inputs.map spread).length = 7 ∧ ((t.opening ws).2.inputs.map spread).Nodup :=
  have k := known_challenge spread 100 101 w γ ρ (show (100 : Dig) ≠ 101 by decide +kernel)
  ⟨fun _ => ring_P1.2, k.1, k.2.1, k.2.2, rfl, show List.Nodup [0, 100, spread (.inr (.inr (0, 10))),
    spread (.inr (.inr (0, 3))), 101, spread (.inr (.inr (0, 2))), spread (.inr (.inr (0, 9)))] by decide +kernel⟩

theorem pr_pos {α : Type*} [Fintype α] {p : α → Prop} {a : α} (h : p a) : 0 < pr p := by
  classical
  have : Nonempty α := ⟨a⟩
  exact div_pos (Nat.cast_pos.2 (card_pos.2 ⟨a, by simpa using h⟩)) (Nat.cast_pos.2 Fintype.card_pos)

theorem pr_zero {α : Type*} [Fintype α] {p : α → Prop} (h : ∀ a, ¬ p a) : pr p = 0 := by simp [pr, h]

/-- The adversary that guesses the challenge γ and asks G at y = 0. Its proofs are its witnesses. -/
def guessing (γ : R) : Alg Dig R (scheme.Tx Unit (Forest Input × Unit) × List (Forest Input × Unit)) :=
  let t := tx spread 100 101 0 (γ - 0) γ (0, 10) (0, 3) (0, 2) (0, 9) 1
  let ws := [(part spread 100 0 (0, 10) (0, 3), ()), (part spread 101 (γ - 0) (0, 2) (0, 9), ())]
  .ask 0 fun _ => .out (⟨t.y, t.blocks, t.z, t.t, ws⟩, ws)

/-- The hypotheses of Scheme.balance hold together at P1, with the verifier that tests the relation on the witness.
For this adversary the terms for extraction and collisions vanish, and it wins with probability in (0, 2^-129]. -/
theorem balance_met (γ : R) :
    let E := guessing γ
    let ledger : Unit → Forest Input → Unit → Prop := fun _ _ _ => True
    let V := scheme.Rel spread ledger
    let p := pr fun ((_, G) : Unit × (Dig → R)) => (E.run G).1.Wins spread ledger G V (E.run G).2
    (∀ c, (scheme.code c).Sound (1 / 2 ^ 129)) ∧ (∀ c, (scheme.code c).Fits (scheme.N c) (scheme.vmax c)) ∧
      E.AtMost 1 ∧ (∀ G, (E.run G).1.y ∈ E.asked G) ∧
      (∀ G, (E.run G).1.Accepted spread G V → (E.run G).1.Extracted spread ledger G (E.run G).2) ∧
      (∀ G G', ¬ Finds spread (Scheme.solver E) G G') ∧ 0 < p ∧ p ≤ 1 / 2 ^ 129 := by
  intro E ledger V p
  obtain ⟨-, hc, hr, hb, -, hn⟩ := unbalanced_met 0 γ 0
  have q1 : E.AtMost 1 := fun _ => trivial
  have ask : ∀ G, (E.run G).1.y ∈ E.asked G := fun _ => List.mem_cons_self
  have ext : ∀ G, (E.run G).1.Accepted spread G V → (E.run G).1.Extracted spread ledger G (E.run G).2 := fun _ h => h.2
  have col : ∀ G G', ¬ Finds spread (Scheme.solver E) G G' := fun G G' h =>
    let ⟨_, m, _, m', n, e⟩ := h.collision
    n (List.inj_on_of_nodup_map hn m m' e)
  refine ⟨fun _ => ring_P1.1, fun _ => ring_P1.2, q1, ask, ext, col, pr_pos (a := ((), fun _ => γ))
    ⟨⟨⟨hc.1, hc.2, hc.3, hc.4, hc.5, hc.6, hc.7⟩, hr⟩, .inr hb⟩, ?_⟩
  refine (balance_P1 spread ledger (Ω := Unit) (fun _ => V) 1 (fun _ => E) (fun _ => q1) fun _ => ask).trans ?_
  rw [pr_zero (α := Unit × (Dig → R)) fun x h => h.2 (ext _ h.1),
    pr_zero (α := Unit × (Dig → R) × (Dig → R)) fun x => col _ _]
  simp
end Sample

/-! ### Committed pads among three parts -/

/-- An input is a pair of parts with its pad, or a node of three digests. -/
abbrev PadInput (Dig : Type*) := (Sym2 (Fin 3) × ZMod (2 ^ 64)) ⊕ (Dig × Dig × Dig)

variable {Dig : Type*}

def padParse : Parse (PadInput Dig) Dig Bool 3 where
  tag := Sum.isRight
  marked | .inl _ => [] | .inr (a, b, c) => [(a, false), (b, false), (c, false)]
  le := by rintro (_ | _) <;> simp

def readPad : PadInput Dig → Unit → ZMod (2 ^ 64)
  | .inl x => fun _ => x.2
  | .inr _ => 0

/-- The parts spend 10, 2 and 5, and create 3, 8 and 4. -/
def threeParts : Fin 3 → List (Term Unit) :=
  ![[⟨true, (), 10⟩, ⟨false, (), 3⟩], [⟨true, (), 2⟩, ⟨false, (), 8⟩], [⟨true, (), 5⟩, ⟨false, (), 4⟩]]

/-- For every H and all pads ρ, three parts with fee 2 meet the hypotheses of the listed, one-digest and tree forms. -/
theorem pads_met (H : PadInput Dig → Dig) (ρ : Sym2 (Fin 3) → ZMod (2 ^ 64)) :
    let w : Fin 3 → PadWitness Unit (PadInput Dig) 2 := fun i => ⟨threeParts i, fun j => .inl (s(i, j), ρ s(i, j))⟩
    ∃ tx : PadTx Unit 2, tx.p = [((), 2)] ∧ 4097 * (2 ^ 51 - 1) < 2 ^ 64 ∧ tx.Checks 4097 (2 ^ 51 - 1) ∧
      (∀ i, PadRel readPad (2 ^ 51 - 1) tx i (w i)) ∧
      (∃ U : Sym2 (Fin 3) → Dig, ∀ i j, i ≠ j → H ((w i).pad j) = U s(i, j)) ∧
      (∃ (U : Dig × Bool) (L : Fin 3 → Forest (PadInput Dig)) (entry : Forest (PadInput Dig) → Sym2 (Fin 3) → Dig),
        (∀ i, padParse.Opens (fun x => some (H x)) (L i) [U]) ∧ ∀ i j, i ≠ j → H ((w i).pad j) = entry (L i) s(i, j)) ∧
      ∃ (U : Dig) (path : Sym2 (Fin 3) → List ℕ) (nodes : Fin 3 → Fin 3 → List (PadInput Dig)),
        ∀ i j, i ≠ j → padParse.Walk (fun x => some (H x)) (path s(i, j)) U (nodes i j) ((w i).pad j) := by
  intro w
  let x (e : Sym2 (Fin 3)) : PadInput Dig := .inl (e, ρ e)
  let root : PadInput Dig := .inr (H (x s(0, 1)), H (x s(0, 2)), H (x s(1, 2)))
  have pairs : ∀ i j : Fin 3, i ≠ j → s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(1, 2) := by decide
  have c := pads_complete (N := 4097) (vmax := 2 ^ 51 - 1) readPad x threeParts [((), 2)] (by decide) (by decide)
    (by decide) (by
      rw [Finsupp.unique_ext_iff]
      simp [Fin.sum_univ_three, PadWitness.net, total, threeParts, Term.entry])
  refine ⟨_, rfl, pads_fit, c.1, c.2, ⟨fun e => H (x e), fun _ _ _ => rfl⟩,
    ⟨(H root, true), fun _ => .cons root (.cons (x s(0, 1)) .nil (.cons (x s(0, 2)) .nil (.cons (x s(1, 2)) .nil .nil))) .nil,
      fun T e => match T with
        | .cons (.inr (a, b, c)) _ _ => if e = s(0, 1) then a else if e = s(0, 2) then b else c
        | _ => H root,
      fun _ => ⟨rfl, rfl, ⟨rfl, rfl, trivial, rfl, rfl, trivial, rfl, rfl, trivial, trivial⟩, trivial⟩, fun i j h => ?_⟩,
    H root, fun e => [if e = s(0, 1) then 0 else if e = s(0, 2) then 1 else 2], fun _ _ => [root], fun i j h => ?_⟩
  · show H (x s(i, j)) = _
    rcases pairs i j h with e | e | e <;> rw [e] <;> rfl
  · show padParse.Walk _ _ _ _ (x s(i, j))
    rcases pairs i j h with e | e | e <;> rw [e] <;> exact ⟨rfl, _, rfl, rfl⟩

#print axioms Sample.honest_met
#print axioms Sample.unbalanced_met
#print axioms Sample.balance_met
#print axioms pads_met
end MaskedSum
