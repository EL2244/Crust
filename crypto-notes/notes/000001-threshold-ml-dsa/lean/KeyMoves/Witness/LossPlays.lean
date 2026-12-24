import KeyMoves.Witness.Premises

/-! # Changed rules of erasure, and courses that lose the key

All committees have four lines, so `f = 1`, and line 4 is named. A dealer gives the first key. The conclusion `Kept` of `NotLost` names votes and erasures, so it
can fail while places still hold the key. The controls therefore also show that at most one place keeps a value (`Keeps`). -/
namespace KeyMoves.Witness
open Finset Function Common

/-- Both premises of `NotLost`. -/
abbrev Premises (T : Sorts) (D : Design T) (st : State T) (σ : Setting T) (G : Genesis T) : Prop := Faults D st σ G ∧ OneChain st σ G
theorem kept_step : (ClaimIn model fun T D st => ∀ σ G, Premises T D st σ G → Kept D st σ G) ↔ NotLost := by
  simp only [notLost_iff, Premises, and_imp]; rfl
/-- The place holds more than its list, genesis, count, view and filed claims. Its four keys are symbols outside this state. -/
def Keeps {T : Sorts} (st : State T) (p : Place) : Prop := let x := st.place p
  x ≠ { seat := x.seat, gen := x.gen, gone := x.gone, count := x.count, claims := x.claims, view := x.view }
/-- The same, read at one committee, name and number. -/
abbrev KeepsAt {T : Sorts} (x : Local T) (K : Com T) (R : T.Name) (n : ℕ) : Prop :=
  (x.kept K n).isSome ∨ (x.runs n).isSome ∨ (x.firsts R).isSome ∨ x.rows.isEmpty = false ∨ (x.setups R).isSome ∨ (x.works R).isSome ∨ x.salt.isSome ∨
    (x.loads R).isSome ∨ (x.asked n).isSome ∨ (x.cells R n).isSome
theorem Keeps.at {st : State T₀} {p} (h : Keeps st p) : ∃ K R n, KeepsAt (st.place p) K R n := by
  by_contra n
  refine h ?_
  simp only [not_exists, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Bool.not_eq_false, List.isEmpty_iff] at n
  generalize st.place p = x at n
  cases x
  have K := com 0 0 4
  simp only [Local.mk.injEq, true_and, and_true]
  exact ⟨funext₂ fun K j => (n K 0 j).1, funext fun j => (n K 0 j).2.1, funext fun R => (n K R 0).2.2.1, (n K 0 0).2.2.2.1, funext fun R => (n K R 0).2.2.2.2.1,
    funext fun R => (n K R 0).2.2.2.2.2.1, (n K 0 0).2.2.2.2.2.2.1, funext fun R => (n K R 0).2.2.2.2.2.2.2.1, funext fun j => (n K 0 j).2.2.2.2.2.2.2.2.1,
    funext₂ fun R j => (n K R j).2.2.2.2.2.2.2.2.2⟩
instance : Nonempty (Com T₀) := ⟨com 0 0 4⟩
/-- A course that ends where `P` holds, `Kept` fails and no place outside `l` keeps a value. All places of the written courses have numbers under 120. -/
theorem loses_all {f named} {P : (T : Sorts) → Design T → State T → Setting T → Genesis T → Prop} {c : Script T₀ (Genesis T₀)} (σ : Setting T₀) (l : List Place)
    (h : ∀ z : ℕ × ℕ × ℕ × Com T₀, ∃ r ∈ c.ends (Steps.beside f named) table, (P T₀ (design named) r.2.1 σ r.1 ∧ Gone (design named) r.2.1 σ r.1 z.1) ∧
      ∀ p ∈ (z.2.2.1 + 120) :: List.range 120, p ∉ l → ¬ KeepsAt (r.2.1.place p) z.2.2.2 z.1 z.2.1) :
    ∃ r ∈ c.ends (Steps.beside f named) table, P T₀ (design named) r.2.1 σ r.1 ∧ ¬ Kept (design named) r.2.1 σ r.1 ∧ ∀ p ∉ l, ¬ Keeps r.2.1 p := by
  obtain ⟨r, e, ⟨a, -⟩, -⟩ := h (0, 0, 0, com 0 0 4)
  refine ⟨r, e, a, not_kept _ _ fun R => ?_, fun p hp b => ?_⟩
  · obtain ⟨r', e', ⟨-, b⟩, -⟩ := h (R, 0, 0, com 0 0 4); cases e.symm.trans e'; exact b
  · obtain ⟨K, R, n, b⟩ := b.at
    obtain ⟨r', e', -, none⟩ := h (R, n, p - 120, K); cases e.symm.trans e'
    exact none p (by simp only [List.mem_cons, List.mem_range]; omega) hp b
/-- Erasure, which asks for a vote if `vote` holds, and else only for claims of another committee. It asks for `f + 1` claims if `few` holds. -/
def eraseIf (vote few : Bool) : Steps := fun _ D C k x st => match x with
  | .erase p K' R Q => do
    let (K, _, G) ← st.member D p; let x := st.place p
    guard ((if vote then After (voters G.first ((st.chain K.setting).take x.view)) K K' else K' ≠ K) ∧ K'.Ok D ∧ (if few then K'.f + 1 else K'.threshold) ≤ #Q ∧
      ∀ j ∈ Q, (K', j, R, G.key) ∈ x.claims)
    pure ([], { st.put p { seat := x.seat, gen := x.gen, gone := true, count := x.count, view := x.view } with
      past.triggers := (K.setting, K') :: st.past.triggers })
  | x => step D C k x st
theorem eraseIf_model : eraseIf true false = model := by
  funext T D C k x st; cases x <;> first | rfl | simp only [eraseIf, step, KeyMoves.erase, if_true, Bool.false_eq_true, if_false]

namespace Loss
abbrev D := design [4, 14, 114]
abbrev K := com 0 0 4
abbrev A := com 0 1 4
abbrev B := com 1 1 4
/-- `K` holds the first key, and all honest places of `K` and `A` see a block that names `A` as the next committee. -/
def dealt : Script T₀ (Genesis T₀) := do
  enterAll D K
  let G ← firstKey D ⟨K, .whole, K.all, 0, [], true, [0, (3, 4)]⟩ 1 (5, 7)
  join D A
  each [.grow K.setting (some (K, A))] id
  each [1, 2, 3, 11, 12, 13] (.see · 1)
  pure G
/-- The key moves from `K` to the lines `keep` of `X`. -/
def move (G : Genesis T₀) (X : Com T₀) (keep : Finset ℕ) : Script T₀ ℕ := (name <| .sheet ·) <$> reshare D table K {1, 2, 4} G.kid X {1, 2, 3} keep 1
/-- Only line 1 of `A` stores. The named line 4 claims the sharing too, and `x` asks the old places to erase on these two claims.
Then the lines 2 and 3 of `A` restart, so they can no longer store. -/
def few (x : Act T₀ → Script T₀ Unit) : Script T₀ (Genesis T₀) := do
  let G ← dealt; let R ← move G A {1}
  each [some (A, A), none] (.grow K.setting)
  [1, 2, 3].forM fun p => do
    hearClaims p 3 A [1]
    let n := ((← look).place p).count
    each [.ask p A 4 [], .file p n ⟨[(A, R, 1)], none, []⟩] id
    x (.erase p A R {1, 4})
  each [12, 13] .restart
  pure G
/-- `K` and `A` both hold the key and hear the claims of each other. `A` has not voted, and `x` asks all to erase. -/
def both (x : Act T₀ → Script T₀ Unit) : Script T₀ (Genesis T₀) := do
  let G ← dealt; let R ← move G A {1, 2, 3}
  [(K, A), (A, K)].forM fun y => [1, 2, 3].forM fun j => hearClaims (y.1.owner j) 1 y.2 [1, 2, 3]
  [(K, A, R), (A, K, G.kid)].forM fun y => [1, 2, 3].forM fun j => x (.erase (y.1.owner j) y.2.1 y.2.2 {1, 2, 3})
  pure G
/-- One genesis stands for the settings of `K` and of `B`, and the places of `A` and `B` take it. -/
def twoSettings : Script T₀ (Genesis T₀) := do
  let b : Birth T₀ := ⟨K, .whole, K.all, 0, [], true, [0, (3, 4)]⟩; let G : Genesis T₀ := ⟨1, false, K, b.kid D 1⟩
  enterAll D K
  each [.bear 1 b (5, 7), .keepFirst 1 1, .keepFirst 2 1, .keepFirst 3 1, .publish K.setting G, .publish B.setting G] id
  each [1, 2, 3] .takeGenesis
  join D A; join D B
  pure G
/-- The key moves to `A` and to `B`, which has another setting under this genesis. One chain puts `B` after `A`, and the other puts `A` after `B`. -/
def twoChains : Script T₀ (Genesis T₀) := do
  let G ← twoSettings
  let R ← move G A {1, 2, 3}; let R' ← move G B {1, 2, 3}
  each [some (A, B), some (B, B), none] (.grow A.setting)
  each [some (B, A), some (A, A), none] (.grow B.setting)
  [(K, A), (A, B), (B, A)].forM fun y => [1, 2, 3].forM fun j => hearClaims (y.1.owner j) 3 y.2 [1, 2, 3]
  [(K, A, R), (A, B, R'), (B, A, R)].forM fun y => each [1, 2, 3] fun j => .erase (y.1.owner j) y.2.1 y.2.2 {1, 2, 3}
  pure G
/-- The key moves to `A`. The chain names `A` and then `B` as voters, and the places of `K` erase on the claims of `A`. -/
def strayVoters : Script T₀ (Genesis T₀) := do
  let G ← dealt; let R ← move G A {1, 2, 3}
  each [some (A, B), some (B, B), none] (.grow A.setting)
  [1, 2, 3].forM fun p => do hearClaims p 4 A [1, 2, 3]; each [.erase p A R {1, 2, 3}] id
  pure G
end Loss

end KeyMoves.Witness
