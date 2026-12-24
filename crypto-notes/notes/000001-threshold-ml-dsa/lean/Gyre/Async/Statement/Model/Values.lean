import Gyre.Async.Proof.Model.Alg
import Gyre.Async.Statement.Model.Dealing
/-! # Values that the counted dealings give a session

This module defines the values of rules X1 and X2 and proves the five facts that other modules use. It then closes the
definitions, so that they do not unfold in a test of equality outside this module.

Each function reads a source `pt` of points. It gives a point for a dealer's position, its header and a dealt value. A
member's own points give its point of each result. The values at 0 of the dealt polynomials give the result itself.

Other modules use three names from this module:
- `eta` is the number of values that a row yields.
- `shape` is what the plan reads of a DEAL.
- `wire` gives the values that the circuits and boxes K and M read.

The facts are:
- `wire_isPoly`: the values have degree f in the position.
- `wire_congr`: the values read the points only at the counted dealers, and only dealt values.
- `wire_key` and `wire_key_none`: a chunk of the output's values is the Lagrange sum of the shares of the first d + 1
counted dealers. A chunk that the output lacks is 0.
- `wire_first`: the values of DEAL 1 and of the output do not read later DEALs.
- `wire_pk`: a packed value is the sum that `Ctx.fill` gives over its uniform values. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Flag
/-- This flag switches off part of rule X1. Rule X1 lets a row yield as many uniform values as there are counted dealers,
less f. With this flag on, a row yields one value more. -/
def yieldMore : Flag := ⟨3832⟩
/-- This flag switches off part of rule X2. Rule X2 makes the output's values read the first d + 1 counted dealers of DEAL
1. With this flag on, they read only the first d. -/
def keyFew : Flag := ⟨3833⟩
end Flag

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- The counted dealers of one DEAL. Each entry gives a dealer's position and its counted header. -/
abbrev Counted (P A : Type) := List (ℕ × Header P A)

/-- The yield of a row under rule X1. It is the number of counted dealers of the DEAL less f, or 0 if there are at most f
of them. -/
def eta (s : Sid P A) (D : Counted P A) : ℕ := D.length - s.f

/-- The yield of a row under the flags. It equals `eta`, and it is one more when the flag `yieldMore` is on. -/
def yieldOf (F : Faults) (s : Sid P A) (D : Counted P A) : ℕ := if F .yieldMore then eta s D + 1 else eta s D

theorem yieldOf_none (s : Sid P A) (D : Counted P A) : yieldOf Faults.none s D = eta s D := rfl

namespace Ctx

variable (c : Ctx K A P)

/-- What the plan reads of DEAL b with the statements `sts`. It reads three things:
- the yield of a row under the flags (rule X1);
- whether the DEAL holds statements of at most 3f members (rule K6);
- the number `c.dealTag sts` that stands for the DEAL's hash. -/
def shape (F : Faults) (s : Sid P A) (b : ℕ) (sts : Stmts P A) : Shape :=
  ⟨yieldOf F s (counted F s b sts), decide (sts.length ≤ 3 * s.f), c.dealTag sts⟩

/-- The shapes of DEAL 1, 2 and on, in the order of the list `ds`. -/
def shapes (F : Faults) (s : Sid P A) (ds : List (Stmts P A)) : List Shape :=
  ds.zipIdx.map fun x => c.shape F s (x.2 + 1) x.1

/-- The counted dealers of DEAL 1, 2 and on, in the order of the list `ds`. -/
def countedAll (F : Faults) (s : Sid P A) (ds : List (Stmts P A)) : List (Counted P A) :=
  ds.zipIdx.map fun x => counted F s (x.2 + 1) x.1

/-- The uniform value g of row r of DEAL b. It is the same value that case `a` of `wire` gives. The value is the sum, over
the counted dealers of DEAL b at positions k, of k^g times the dealer's point for item `a r`. It is 0 in three cases:
b is 0, r lies outside the rows, or g is not below the yield. -/
def rowVal (F : Faults) (s : Sid P A) (ys : List Shape) (Ds : List (Counted P A)) (pt : ℕ → Header P A → Val → A)
    (b r g : ℕ) : A :=
  if 1 ≤ b ∧ r < c.circ.rows s (ys.take (b - 1)) ∧ g < yieldOf F s (Ds.getD (b - 1) []) then
    ((Ds.getD (b - 1) []).map fun d => (d.1 : A) ^ g * pt d.1 d.2 (.a r)).sum else 0

/-- The values that the circuits and boxes K and M read. The lists `ys` and `Ds` give the shapes and the counted dealers
of DEAL 1, 2 and on. The function has three cases:
- Case `a b r g` follows rule X1. It is the uniform value g of row r of DEAL b, which is the sum of k^g times the
point of item `a r` over the counted dealers at positions k. It is 0 outside the rows or the yield.
- Case `key k` follows rule X2. It is the Lagrange sum at 0, by positions, of the shares of chunk k that the first d +
1 counted dealers of DEAL 1 dealt, in position order. It is 0 for a chunk at or beyond `s.chunks`.
- Case `pk k ps` is a packed value. It sums, over the listed uniform values, what `c.circ.pack k` gives for each value
and its place in the list. It is 0 if the list reads a DEAL outside `Ds`. -/
def wire (F : Faults) (s : Sid P A) (ys : List Shape) (Ds : List (Counted P A)) (pt : ℕ → Header P A → Val → A) :
    Wire → A
  | .a b r g => if 1 ≤ b ∧ r < c.circ.rows s (ys.take (b - 1)) ∧ g < yieldOf F s (Ds.getD (b - 1) []) then
      ((Ds.getD (b - 1) []).map fun d => (d.1 : A) ^ g * pt d.1 d.2 (.a r)).sum else 0
  | .key k => if k < s.chunks then
      c.I.interp (((Ds.getD 0 []).take (if F .keyFew then s.d else s.d + 1)).map (·.1))
        (fun i => (((Ds.getD 0 []).lookup i).map fun H => pt i H (.share k)).getD 0) 0 else 0
  | .pk k ps => if ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ Ds.length then
      (ps.zipIdx.map fun p => c.circ.pack k p.2 (c.rowVal F s ys Ds pt p.1.1 p.1.2.1 p.1.2.2)).sum else 0

end Ctx

namespace Values

def AgreeOn (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (Ds : List (Counted P A))
    (pt pt' : ℕ → Header P A → Val → A) : Prop :=
  ∀ b, ∀ d ∈ Ds.getD b [], ∀ v ∈ c.layout s (ys.take b), pt d.1 d.2 v = pt' d.1 d.2 v

section Steps

theorem isPoly_optMap {β : Type} {f : ℕ} (o : Option β) {G : ℕ → β → A}
    (h : ∀ y, IsPoly K f (fun x => G x y)) : IsPoly K f (fun x => (o.map (G x)).getD 0) := by
  cases o with
  | none => simpa using isPoly_zero (R := K) (V := A) f
  | some y => simpa using h y

theorem interp_fam_isPoly (I : Nodes K) {f : ℕ} (nodes : List ℕ) {v : ℕ → ℕ → A}
    (h : ∀ m, IsPoly K f (fun x => v x m)) (y : ℕ) : IsPoly K f (fun x => I.interp nodes (v x) y) := by
  unfold Nodes.interp
  exact isPoly_list_sum nodes (fun m x => I.w nodes m y • v x m) fun m _ => (h m).smul _

theorem mem_of_lookup {β : Type} {i : ℕ} {y : β} : ∀ {D : List (ℕ × β)}, D.lookup i = some y → (i, y) ∈ D
  | [], h => by simp at h
  | (a, b) :: D, h => by
    by_cases hia : i = a
    · subst hia
      simp at h
      simp [h]
    · have hb : (i == a) = false := by simpa using hia
      have h' : D.lookup i = some y := by simpa only [List.lookup, hb] using h
      exact List.mem_cons_of_mem _ (mem_of_lookup h')

variable (c : Ctx K A P) {s : Sid P A}

theorem a_mem_layout {prev : List Shape} {r : ℕ} (hr : r < c.circ.rows s prev) : Val.a r ∈ c.layout s prev := by
  unfold Ctx.layout
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩))

theorem share_mem_layout {k : ℕ} (hk : k < s.chunks) : Val.share k ∈ c.layout s [] := by
  unfold Ctx.layout
  exact List.mem_append_left _ (List.mem_append_right _ (by simp [hk]))

theorem isPoly_natPow_mul {f : ℕ} (k b : ℕ) {G : ℕ → A} (h : IsPoly K f G) :
    IsPoly K f (fun x => (k : A) ^ b * G x) := by
  have e : ∀ x, (k : A) ^ b * G x = ((k : K) ^ b) • G x := fun x => by
    rw [Algebra.smul_def, map_pow, map_natCast]
  simpa only [e] using h.smul ((k : K) ^ b)

end Steps

variable {F : Faults} (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (Ds : List (Counted P A))

theorem wire_a (pt : ℕ → Header P A → Val → A) (b r g : ℕ) :
    c.wire F s ys Ds pt (.a b r g) = c.rowVal F s ys Ds pt b r g := rfl

theorem wire_pk (pt : ℕ → Header P A → Val → A) (k : ℕ) (ps : List (ℕ × ℕ × ℕ)) :
    c.wire F s ys Ds pt (.pk k ps) =
      if ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ Ds.length then c.fill (c.wire F s ys Ds pt) (.pk k ps) else 0 := rfl

theorem wire_isPoly {pt : ℕ → ℕ → Header P A → Val → A}
    (hP : ∀ i H v, IsPoly K s.f (fun x => pt x i H v)) (w : Wire) :
    IsPoly K s.f (fun x => c.wire F s ys Ds (pt x) w) := by
  have ha : ∀ b r g, IsPoly K s.f fun x => c.rowVal F s ys Ds (pt x) b r g := fun b r g => by
    simp only [Ctx.rowVal]
    split_ifs
    · exact isPoly_list_sum _ (fun (d : ℕ × Header P A) x => (d.1 : A) ^ _ * pt x d.1 d.2 (.a _)) fun d _ =>
        isPoly_natPow_mul _ _ (hP _ _ _)
    · exact isPoly_zero _
  cases w with
  | a b r g => exact ha b r g
  | key k =>
    simp only [Ctx.wire]
    generalize (if F .keyFew = true then s.d else s.d + 1) = n
    split_ifs
    · refine interp_fam_isPoly c.I _ (fun i => ?_) 0
      exact isPoly_optMap _ fun y => hP i y (.share _)
    · exact isPoly_zero _
  | pk k ps =>
    simp only [Ctx.wire]
    split_ifs
    · exact isPoly_list_sum _ (fun (p : (ℕ × ℕ × ℕ) × ℕ) x =>
        c.circ.pack k p.2 (c.rowVal F s ys Ds (pt x) p.1.1 p.1.2.1 p.1.2.2)) fun p _ => (ha _ _ _).map _
    · exact isPoly_zero _

variable {c s ys Ds} {pt pt' : ℕ → Header P A → Val → A}

theorem wire_congr (h : AgreeOn c s ys Ds pt pt') : c.wire F s ys Ds pt = c.wire F s ys Ds pt' := by
  have ha : c.rowVal F s ys Ds pt = c.rowVal F s ys Ds pt' := by
    funext b r g
    simp only [Ctx.rowVal]
    split_ifs with hc
    · exact congrArg List.sum (List.map_congr_left fun d hd => by rw [h _ d hd _ (a_mem_layout c hc.2.1)])
    · rfl
  funext w
  cases w with
  | a b r g => rw [wire_a, wire_a, ha]
  | key k =>
    simp only [Ctx.wire]
    generalize (if F .keyFew = true then s.d else s.d + 1) = n
    split_ifs with hc
    · refine congrFun (interp_congr c.I fun i _ => ?_) 0
      cases hl : (Ds.getD 0 []).lookup i with
      | none => rfl
      | some y => exact h 0 (i, y) (mem_of_lookup hl) _ (by simpa using share_mem_layout c hc)
    · rfl
  | pk k ps => simp only [Ctx.wire, ha]

theorem wire_key {k : ℕ} (hk : k < s.chunks) : c.wire Faults.none s ys Ds pt (.key k) =
    c.I.interp (((Ds.getD 0 []).take (s.d + 1)).map (·.1))
      (fun i => (((Ds.getD 0 []).lookup i).map fun H => pt i H (.share k)).getD 0) 0 :=
  if_pos hk

theorem wire_key_none {k : ℕ} (hk : s.chunks ≤ k) : c.wire F s ys Ds pt (.key k) = 0 :=
  if_neg (Nat.not_lt.2 hk)

theorem wire_first : onFirst (c.wire F s ys Ds pt) = c.wire F s (ys.take 1) (Ds.take 1) pt := by
  have h0 : (Ds.take 1).getD 0 [] = Ds.getD 0 [] := by cases Ds <;> rfl
  funext w
  cases w with
  | key k => simp only [onFirst, Ctx.wire, h0]
  | pk k ps =>
    have hl : ∀ b, (1 ≤ b ∧ b ≤ (Ds.take 1).length) ↔ b = 1 ∧ 1 ≤ Ds.length := fun b => by
      rw [List.length_take]
      omega
    simp only [onFirst, Ctx.wire, hl]
    by_cases h1 : ∀ p ∈ ps, p.1 = 1
    · rw [if_pos h1]
      refine if_ctx_congr (forall₂_congr fun p hp => by rw [h1 p hp]; omega) (fun _ => ?_) fun _ => rfl
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      simp only [Ctx.rowVal, h1 _ (List.fst_mem_of_mem_zipIdx hp), Nat.sub_self, List.take_zero, h0]
    · rw [if_neg h1, if_neg fun h => h1 fun p hp => (h p hp).1]
  | a b r g =>
    simp only [onFirst]
    split_ifs with hb
    · subst hb
      simp only [Ctx.wire, Nat.sub_self, List.take_zero, h0]
    · simp only [Ctx.wire]
      split_ifs with hc
      · have h1 := hc.1
        have h3 : (Ds.take 1).getD (b - 1) [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
          rfl
        rw [h3]
        rfl
      · rfl

end Values

attribute [irreducible] eta Ctx.wire

end Gyre.Async
