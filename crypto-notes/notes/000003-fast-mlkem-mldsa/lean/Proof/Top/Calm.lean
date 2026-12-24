import Proof.Top.Tree
/-!
# `Good`, with leakage

`ω` lists the observations step by step: the outcome of a test, the result of a comparison, and for a call the leakage that its
contract allows, its word arguments and the indices of the pointers that it follows. Without `ω` this is `Good`.
-/
namespace PQ
/-- Which inputs are passed in registers. -/
def Sig.inWord (g : Sig) : List Bool :=
  g.params.flatMap fun
    | .word _ => [true]
    | .const _ => []
    | .buffer _ _ l _ _ _ => l.map fun _ => false
    | .pointers _ _ l _ _ n _ => (l.map fun _ => false) ++ List.replicate n false

namespace Top
open NistP.Edge

abbrev Obs := List Bytes × List Nat

def Sees (ω : Option (Nat → Obs)) (pos : Nat) (x : Obs) : Prop := ∀ f, ω = some f → f pos = x

def In.view (σ : List Bytes) : In × Bool → Nat
  | (.part l ix _, w) => if w then l.nat σ else shift σ ix
  | (.whole _, _) => 0

def compares : Op → Bool
  | .lt | .le | .gt | .ge | .eq | .ne => true
  | _ => false

def Calm (M : List Nat → Meaning) (ω : Option (Nat → Obs)) : Tree → List Bytes → Nat → (Nat → List Bytes → Nat → Prop) → Prop
  | .leaf c vals, σ, p, Φ => Φ c (vals.map (·.bytes σ)) p
  | .call tag ins rest, σ, p, Φ => ∀ i, Ins σ ins i → (M tag).pre i ∧
      Sees ω p ((M tag).seen i, (ins.zip (M tag).sig.inWord).map (In.view σ)) ∧
      ∀ o, (M tag).post i o → o.map (·.length) = (M tag).sig.outSizes → Calm M ω rest (σ ++ o) (p + 1) Φ
  | .bin o t a b rest, σ, p, Φ => ∀ r, o.eval t (a.nat σ) (b.nat σ) = some r → r < 2 ^ 64 →
      (compares o = true → Sees ω p ([], [r])) ∧ Calm M ω rest (σ ++ [word r]) (p + 1) Φ
  | .cast s t a rest, σ, p, Φ => Calm M ω rest (σ ++ [word (t.pat (s.val (a.nat σ)))]) p Φ
  | .test c yes no, σ, p, Φ => Sees ω p ([], [if c.nat σ = 0 then 0 else 1]) ∧
      if c.nat σ = 0 then Calm M ω no σ (p + 1) Φ else Calm M ω yes σ (p + 1) Φ
  | .upTo ix bound rest, σ, p, Φ => ix.nat σ ≤ bound ∧ Calm M ω rest σ p Φ
  | .sub t rest, σ, p, Φ => Calm M ω t σ p fun _ vals q => Calm M ω rest (σ ++ vals) q Φ
  | .most code t rest, σ, p, Φ => Calm M ω t σ p fun c vals q => if c = code then Calm M ω rest (σ ++ vals) q Φ else Φ c vals q
  | .loop code init body, σ, p, Φ => ∃ (I : List Bytes → Nat → Nat → Prop) (k : Nat), I (init.map (·.bytes σ)) k p ∧
      ∀ φ k p, I φ k p → Calm M ω body (σ ++ φ) p fun c vals q => if c = code then ∃ k', k' < k ∧ I vals k' q else Φ c vals q
  | .stuck _, _, _, _ => False

/-- No leaf of the tree has this code. -/
def Tree.avoids (code : Nat) : Tree → Bool
  | .leaf c _ => !Nat.beq c code
  | .call _ _ r | .bin _ _ _ _ r | .cast _ _ _ r | .upTo _ _ r | .sub _ r | .loop _ _ r => r.avoids code
  | .test _ a b | .most _ a b => a.avoids code && b.avoids code
  | .stuck _ => true

theorem Calm.mono' {M ω T} (A : Nat → Prop) : ∀ {σ p} {Φ Ψ : Nat → List Bytes → Nat → Prop}, Calm M ω T σ p Φ →
    (∀ c, T.avoids c = true ∨ A c) → (∀ c v q, A c → Φ c v q → Ψ c v q) → Calm M ω T σ p Ψ := by
  induction T generalizing A with
  | leaf c => exact fun h a k => k _ _ _ ((a c).resolve_left (by simp [Tree.avoids])) h
  | call _ _ _ ih => exact fun h a k i hi => ⟨(h i hi).1, (h i hi).2.1, fun o x y => ih A ((h i hi).2.2 o x y) a k⟩
  | bin _ _ _ _ _ ih => exact fun h a k r x y => ⟨(h r x y).1, ih A (h r x y).2 a k⟩
  | cast _ _ _ _ ih => exact fun h a k => ih A h a k
  | test _ _ _ i1 i2 =>
    intro _ _ _ _ h a k; simp only [Calm] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    simp only [Tree.avoids, Bool.and_eq_true] at a
    split <;> rename_i c <;> simp only [c, ite_true, ite_false] at h
    · exact i2 A h (fun c => (a c).imp_left (·.2)) k
    · exact i1 A h (fun c => (a c).imp_left (·.1)) k
  | upTo _ _ _ ih => exact fun h a k => ⟨h.1, ih A h.2 a k⟩
  | sub _ _ i1 i2 => exact fun h a k => i1 (fun _ => True) h (fun _ => .inr trivial) fun _ _ _ _ x => i2 A x a k
  | most code t _ i1 i2 =>
    intro _ _ _ _ h a k
    simp only [Tree.avoids, Bool.and_eq_true] at a
    refine i1 A h (fun c => (a c).imp_left (·.1)) fun c v q hc x => ?_
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at x
    · exact i2 A x (fun c => (a c).imp_left (·.2)) k
    · exact k _ _ _ hc x
  | loop _ _ _ i1 =>
    refine fun ⟨I, n, h0, h⟩ a k => ⟨I, n, h0, fun φ j p hj => i1 A (h φ j p hj) a fun c v q hc x => ?_⟩
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at x
    · exact x
    · exact k _ _ _ hc x
  | stuck => exact fun h _ _ => h.elim

theorem Calm.mono {M ω T σ p} {Φ Ψ : Nat → List Bytes → Nat → Prop} (h : Calm M ω T σ p Φ) (k : ∀ c v q, Φ c v q → Ψ c v q) :
    Calm M ω T σ p Ψ := h.mono' (fun _ => True) (fun _ => .inr trivial) fun _ _ _ _ => k _ _ _

theorem Good.calm {M T} : ∀ {σ p} {Φ : Nat → List Bytes → Prop}, Good M T σ Φ → Calm M none T σ p fun c v _ => Φ c v := by
  have s : ∀ p x, Sees none p x := fun _ _ _ e => nomatch e
  induction T with
  | leaf => exact id
  | call _ _ _ ih => exact fun h i hi => ⟨(h i hi).1, s _ _, fun o x y => ih ((h i hi).2 o x y)⟩
  | bin _ _ _ _ _ ih => exact fun h r x y => ⟨fun _ => s _ _, ih (h r x y)⟩
  | cast _ _ _ _ ih => exact fun h => ih h
  | test _ _ _ i1 i2 =>
    intro _ _ _ h; simp only [Calm, Good] at h ⊢
    refine ⟨s _ _, ?_⟩
    split <;> rename_i c <;> simp only [c, ite_true, ite_false] at h
    · exact i2 h
    · exact i1 h
  | upTo _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | sub _ _ i1 i2 => exact fun h => (i1 h).mono fun _ _ _ x => i2 x
  | most _ _ _ i1 i2 =>
    intro _ _ _ h
    refine (i1 h).mono fun c _ _ x => ?_
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at x
    · exact i2 x
    · exact x
  | loop _ _ _ i1 => exact fun ⟨I, n, h0, h⟩ => ⟨fun φ k _ => I φ k, n, h0, fun φ j p hj => i1 (h φ j hj)⟩
  | stuck => exact id

end Top
end PQ
