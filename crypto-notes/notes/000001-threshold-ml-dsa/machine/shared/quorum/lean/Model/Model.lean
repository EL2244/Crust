import Model.Grid
set_option linter.unusedSectionVars false
namespace MM
open Lean.Grind

/-- What the deals give to the rest of a run. Ω is all randomness of the run, with the uniform law.
share ω n j is the share of value n that the honest receiver j holds after the coordinator and the corrupt
dealers have acted; these shares need not be consistent. view is everything that does not move when honest
dealers' polynomials move: the adversary's view of the deal, its coins, and whatever else a theorem grants it.
The one property: the polynomial of each value can be shifted by any polynomial of the deal's degree that
vanishes at the corrupt receivers, by an injective move on Ω that keeps view. Deal.lean proves this for Algorithm 1 of
specs/moulin-majority.md, section 3. -/
structure Dealt (F ι Val Ω V : Type) [Field F] where
  pt : ι → F
  deg : Val → Nat
  /-- honest receivers of a value -/
  good : Val → List ι
  /-- corrupt receivers of a value -/
  bad : Val → List ι
  distinct : ∀ n, Distinct pt (good n ++ bad n)
  pt_ne : ∀ n, ∀ j ∈ good n ++ bad n, pt j ≠ 0
  bad_le : ∀ n, (bad n).length ≤ deg n
  good_ge : ∀ n, deg n + 1 ≤ (good n).length
  share : Ω → Val → ι → F
  view : Ω → V
  shift : (Val → F → F) → Ω → Ω
  shift_inj : ∀ δ a b, shift δ a = shift δ b → a = b
  shift_view : ∀ δ, (∀ n, IsPoly (deg n + 1) (δ n) ∧ ∀ c ∈ bad n, δ n (pt c) = 0) →
    ∀ ω, view (shift δ ω) = view ω
  shift_share : ∀ δ, (∀ n, IsPoly (deg n + 1) (δ n) ∧ ∀ c ∈ bad n, δ n (pt c) = 0) →
    ∀ ω n, ∀ j ∈ good n, share (shift δ ω) n j = share ω n j + δ n (pt j)

namespace Dealt
variable {F ι Val Ω V : Type} [Field F] (A : Dealt F ι Val Ω V)

/-- An admissible move. -/
def Adm (δ : Val → F → F) : Prop := ∀ n, IsPoly (A.deg n + 1) (δ n) ∧ ∀ c ∈ A.bad n, δ n (A.pt c) = 0

def Blind {α : Type} (U : Val → Prop) (g : Ω → α) : Prop :=
  ∀ δ, A.Adm δ → (∀ n, ¬ U n → ∀ x, δ n x = 0) → ∀ ω, g (A.shift δ ω) = g ω

theorem good_distinct (n : Val) : Distinct A.pt (A.good n) :=
  (A.distinct n).subset ((A.distinct n).nodup.sublist (List.sublist_append_left _ _)) (List.subset_append_left _ _)

theorem bad_ne (n : Val) : ∀ c ∈ A.bad n, A.pt c ≠ 0 := fun c hc => A.pt_ne n c (List.mem_append_right _ hc)

def mv (a : Val → F) : Val → F → F := fun n x => a n * ell A.pt (A.bad n) x

theorem adm_mv (a : Val → F) : A.Adm (A.mv a) := fun n =>
  ⟨((ell_isPoly A.pt (A.bad n)).smul (a n)).mono (by have := A.bad_le n; omega),
   fun c hc => by simp only [mv, ell_pt A.pt hc]; grind⟩

theorem mv_zero (a : Val → F) (n : Val) : A.mv a n 0 = a n := by
  simp only [mv, ell_zero (A.bad_ne n)]; grind

theorem mv_supp {a : Val → F} {U : Val → Prop} (h : ∀ n, ¬ U n → a n = 0) :
    ∀ n, ¬ U n → ∀ x, A.mv a n x = 0 := fun n hn x => by simp only [mv, h n hn]; grind

end Dealt

/-- A shared value as each party computes it: a public constant plus a public combination of dealt values. -/
structure Aff (Val F : Type) where
  c : F
  ts : List (F × Val)

/-- specs/moulin-majority.md, section 3: A relation is an expression z = ∑_j x_j y_j + x_0 in shared values modulo P. -/
structure Rel (Val F : Type) where
  prods : List (Aff Val F × Aff Val F)
  lin : Aff Val F

section Forms
variable {F ι Val : Type} [Field F]

def Aff.eval (a : Aff Val F) (s : Val → F) : F := a.c + lsum a.ts fun t => t.1 * s t.2
def Aff.Reads (a : Aff Val F) (n : Val) : Prop := ∃ t ∈ a.ts, t.2 = n
def Rel.eval (r : Rel Val F) (s : Val → F) : F := lsum r.prods (fun p => p.1.eval s * p.2.eval s) + r.lin.eval s
def Rel.Reads (r : Rel Val F) (n : Val) : Prop := (∃ p ∈ r.prods, p.1.Reads n ∨ p.2.Reads n) ∨ r.lin.Reads n

theorem Aff.eval_congr (a : Aff Val F) {s s' : Val → F} (h : ∀ n, a.Reads n → s n = s' n) : a.eval s = a.eval s' := by
  unfold Aff.eval
  rw [lsum_congr fun t ht => by rw [h t.2 ⟨t, ht, rfl⟩]]

theorem Rel.eval_congr (r : Rel Val F) {s s' : Val → F} (h : ∀ n, r.Reads n → s n = s' n) : r.eval s = r.eval s' := by
  unfold Rel.eval
  rw [r.lin.eval_congr fun n hn => h n (Or.inr hn), lsum_congr fun p hp => by
    rw [p.1.eval_congr fun n hn => h n (Or.inl ⟨p, hp, Or.inl hn⟩),
      p.2.eval_congr fun n hn => h n (Or.inl ⟨p, hp, Or.inr hn⟩)]]

theorem Aff.fit (a : Aff Val F) {pt : ι → F} {d : Nat} {S : List ι} {sh : Val → ι → F} {val : Val → F}
    (h : ∀ n, a.Reads n → Fit pt d S (sh n) (val n)) : Fit pt d S (fun i => a.eval fun n => sh n i) (a.eval val) :=
  (Fit.const pt d S a.c).add (Fit.lsum (sh := fun t i => t.1 * sh t.2 i) fun t ht => (h t.2 ⟨t, ht, rfl⟩).smul t.1)

theorem Rel.fit (r : Rel Val F) {pt : ι → F} {d : Nat} {S : List ι} {sh : Val → ι → F} {val : Val → F}
    (h : ∀ n, r.Reads n → Fit pt d S (sh n) (val n)) :
    Fit pt (d + d) S (fun i => r.eval fun n => sh n i) (r.eval val) :=
  (Fit.lsum (l := r.prods) (sh := fun p i => (p.1.eval fun n => sh n i) * p.2.eval fun n => sh n i) fun p hp =>
    (p.1.fit fun n hn => h n (Or.inl ⟨p, hp, Or.inl hn⟩)).mul (p.2.fit fun n hn => h n (Or.inl ⟨p, hp, Or.inr hn⟩))).add
    ((r.lin.fit fun n hn => h n (Or.inr hn)).mono (Nat.le_add_right d d))

/-- specs/moulin-majority.md, section 2: For a set G of parties, party i ∈ G forms pad^(i) = ∑_{j>i} p_ij − ∑_{j<i} p_ij over j ∈ G, where p_ij is a
stream of the pair. ord is the index of a party, and p i j the stream value of the pair with i the lower one. -/
def pad {R : Type} [CommRing R] (ord : ι → Nat) (G : List ι) (p : ι → ι → R) (i : ι) : R :=
  lsum G fun j => if ord i < ord j then p i j else if ord j < ord i then - p j i else 0

theorem pad_sum {R : Type} [CommRing R] (ord : ι → Nat) (G : List ι) (p : ι → ι → R) :
    lsum G (pad ord G p) = 0 := by
  have h1 : lsum G (pad ord G p) = lsum G (fun i => lsum G fun j => if ord i < ord j then p i j else 0)
      - lsum G (fun i => lsum G fun j => if ord j < ord i then p j i else 0) := by
    rw [← lsum_sub]
    apply lsum_congr
    intro i _
    unfold pad
    rw [← lsum_sub]
    apply lsum_congr
    intro j _
    by_cases a : ord i < ord j
    · have b : ¬ ord j < ord i := by omega
      simp only [a, b, if_true, if_false]; grind
    · by_cases b : ord j < ord i <;> simp only [a, b, if_true, if_false] <;> grind
  rw [h1, lsum_comm G G fun i j => if ord j < ord i then p j i else 0]
  grind

theorem pad_add {R : Type} [CommRing R] (ord : ι → Nat) (G : List ι) (p d : ι → ι → R) (i : ι) :
    pad ord G (fun a b => p a b + d a b) i = pad ord G p i + pad ord G d i := by
  unfold pad
  rw [← lsum_add]
  apply lsum_congr
  intro j _
  by_cases a : ord i < ord j
  · simp only [a, if_true]
  · by_cases b : ord j < ord i <;> simp only [a, b, if_true, if_false] <;> grind

theorem pad_move {R : Type} [CommRing R] (ord : ι → Nat) {G H : List ι} (hG : G.Nodup) (hH : H.Nodup)
    (hs : H ⊆ G) (hord : ∀ i ∈ G, ∀ j ∈ G, ord i = ord j → i = j) (u : ι → R) (hu : lsum H u = 0) :
    ∃ d : ι → ι → R, (∀ a b, ¬ (a ∈ H ∧ b ∈ H) → d a b = 0) ∧ ∀ i ∈ H, pad ord G d i = u i := by
  classical
  cases H with
  | nil => exact ⟨fun _ _ => 0, fun _ _ _ => rfl, fun i hi => absurd hi (by simp)⟩
  | cons h H =>
    rw [List.nodup_cons] at hH
    have hG' : ∀ j ∈ H, j ∈ G := fun j hj => hs (List.mem_cons_of_mem _ hj)
    have hh : h ∈ G := hs List.mem_cons_self
    refine ⟨fun a b => if a = h ∧ b ∈ H then - u b else if b = h ∧ a ∈ H then u a else 0, ?_, ?_⟩
    · intro a b hab
      by_cases h1 : a = h ∧ b ∈ H
      · exact absurd ⟨h1.1 ▸ List.mem_cons_self, List.mem_cons_of_mem _ h1.2⟩ hab
      · by_cases h2 : b = h ∧ a ∈ H
        · exact absurd ⟨List.mem_cons_of_mem _ h2.2, h2.1 ▸ List.mem_cons_self⟩ hab
        · simp only [h1, h2, if_false]
    · intro i hi
      unfold pad
      rcases List.mem_cons.1 hi with rfl | hi'
      · rw [lsum_subset hG hH.2 hG', lsum_congr (g := fun j => - u j), lsum_neg]
        · rw [lsum_cons] at hu; grind
        · intro j hj
          have hne : j ≠ i := fun e => hH.1 (e ▸ hj)
          have : ord i ≠ ord j := fun e => hne (hord i hh j (hG' j hj) e).symm
          by_cases a : ord i < ord j
          · simp [a, hj]
          · have b : ord j < ord i := by omega
            simp [a, b, hj, hne]
        · intro j _ hj
          by_cases e : j = i
          · simp [e]
          · by_cases a : ord i < ord j
            · simp [a, hj, e]
            · by_cases b : ord j < ord i <;> simp [a, b, hj, e] <;> grind
      · have hne : i ≠ h := fun e => hH.1 (e ▸ hi')
        rw [lsum_single hG hh]
        · have : ord i ≠ ord h := fun e => hne (hord i (hG' i hi') h hh e)
          by_cases a : ord i < ord h
          · simp [a, hne, hi']
          · have b : ord h < ord i := by omega
            simp [a, b, hi']; grind
        · intro j _ hj
          by_cases a : ord i < ord j
          · simp [a, hne, hj]
          · by_cases b : ord j < ord i <;> simp [a, b, hne, hj] <;> grind

/-- A list over the holders passes Own or Auth at the honest holders (their entries stand unchanged) and Fit, and v is
read. The entries of the other holders are whatever the adversary likes, chosen after it has seen the honest ones. -/
def Opens (pt : ι → F) (d : Nat) (holders honest : List ι) (own : ι → F) (v : F) : Prop :=
  ∃ lst : ι → F, (∀ i ∈ honest, lst i = own i) ∧ Fit pt d holders lst v

theorem Opens.fit {pt : ι → F} {d : Nat} {holders honest : List ι} {own : ι → F} {v : F}
    (h : Opens pt d holders honest own v) (hs : honest ⊆ holders) : Fit pt d honest own v :=
  let ⟨_, h1, h2⟩ := h; (h2.subset hs).congr fun i hi => (h1 i hi).symm

end Forms

/-- The logged relations, numbered from 0 here (relation t is number ι = t + 1 of the text), with z_pub. -/
structure Log (Val F : Type) where
  R : Nat
  rel : Nat → Rel Val F
  zp : Nat → F

/-- Sizes, points and places of the check. el e k is coefficient k of element e of the table in specs/moulin-majority-bytes.md, section 4.1. -/
structure Layout (F E Val : Type) [Field F] [Field E] where
  X : Ext F E
  M1 : Nat
  M2 : Nat
  ζ : F
  /-- the points 0, 1, ..., 2 M2 of the second fold -/
  p2 : Nat → F
  el : Nat → Nat → Val
  /-- the segments of the log: relations, products of each -/
  seg : List (Nat × Nat)

namespace Layout
variable {F E Val : Type} [Field F] [Field E] (L : Layout F E Val)

/-- Element e of the working deal, on a party's shares or on the secrets. -/
def elt (e : Nat) (s : Val → F) : E := L.X.ofCoords fun k => s (L.el e k)
/-- n is a coefficient of element e. -/
def IsCoord (e : Nat) (n : Val) : Prop := ∃ k, k < L.X.dim ∧ L.el e k = n

/-- Masks of step 2: elements 3 to 2 M1, at ζ^2, ζ^4, … , ζ^(2M1−2) and then ζ, ζ^3, … , ζ^(2M1−3) (specs/moulin-majority-bytes.md, section 4.4). -/
def m1 (e : Nat) : Nat := if e % 2 = 0 then 3 + (e / 2 - 1) else 3 + (L.M1 - 1) + e / 2
def ex0 : Nat := 2 * L.M1 + 1
def ey0 : Nat := 2 * L.M1 + 2
/-- Masks of step 4: elements 2 M1 + 3 to 2 M1 + 2 M2 + 2, at 0, 2, 3, … , 2M2. -/
def m2 (ε : Nat) : Nat := 2 * L.M1 + 3 + (ε - 1)
def eblind : Nat := 2 * L.M1 + 2 * L.M2 + 3

/-- The order in which the products are stored: by relation, each with the number ι of its relation. The check reads cell. -/
def rows (lg : Log Val F) : List (Nat × Aff Val F × Aff Val F) :=
  (List.range lg.R).flatMap fun t => (lg.rel t).prods.map fun p => (t + 1, p)

/-- The product at place M2 j + e: entry j of column e. -/
def cell (lg : Log Val F) (t : Nat) : Option (Nat × Aff Val F × Aff Val F) :=
  Grid.place L.M1 L.M2 L.seg (fun r => if r < lg.R then (lg.rel r).prods else []) t
def Takes (lg : Log Val F) : Prop := Grid.Takes L.M1 L.M2 lg.R L.seg fun r => (lg.rel r).prods.length

/-- Step 1: x has the weight of its column, empty places are zero, and z = ∑ γ^ι (z_pub,ι − x_0,ι). -/
def xv (lg : Log Val F) (γ : E) (s : Val → F) (t : Nat) : E :=
  (L.cell lg t).elim 0 fun p => γ ^ (p.1 + 1) * L.X.emb (p.2.1.eval s)
def yv (lg : Log Val F) (s : Val → F) (t : Nat) : E :=
  (L.cell lg t).elim 0 fun p => L.X.emb (p.2.2.eval s)
def z0 (lg : Log Val F) (γ : E) (s : Val → F) : E :=
  lsum (List.range lg.R) fun t => γ ^ (t + 1) * L.X.emb (lg.zp t - (lg.rel t).lin.eval s)

/-- The point ζ^e. -/
def q1 (e : Nat) : E := L.X.emb (L.ζ ^ e)
/-- Entry k of the vector polynomial whose value at ζ^(2j) is piece j (entries j M2 to (j+1) M2 − 1). -/
def fold1 (v : Nat → E) (k : Nat) (ε : E) : E :=
  interp (fun j => L.q1 (2 * j)) (List.range L.M1) (fun j => v (j * L.M2 + k)) ε
/-- Step 2: what a dealer puts into the sum at ζ^e, H(ζ^e) less its mask. -/
def term1 (lg : Log Val F) (γ : E) (e : Nat) (s : Val → F) : E :=
  lsum (List.range L.M2) (fun k => L.fold1 (L.xv lg γ s) k (L.q1 e) * L.fold1 (L.yv lg s) k (L.q1 e)) - L.elt (L.m1 e) s
/-- [H(ζ^e)]: mask plus the returned sum s2 e, and [H(ζ^0)] = [z] − ∑_{j≥1} γ^j [H(ζ^(2j))]. -/
def H1 (lg : Log Val F) (γ : E) (s2 : Nat → E) (s : Val → F) (e : Nat) : E :=
  if e = 0 then L.z0 lg γ s - lsum (List.range (L.M1 - 1)) fun j => γ ^ (j + 1) * (L.elt (L.m1 (2 * (j + 1))) s + s2 (2 * (j + 1)))
  else L.elt (L.m1 e) s + s2 e
/-- Step 3: H at γ', interpolated from its 2 M1 − 1 values. -/
def z1 (lg : Log Val F) (γ : E) (s2 : Nat → E) (γ' : E) (s : Val → F) : E :=
  interp L.q1 (List.range (2 * L.M1 - 1)) (L.H1 lg γ s2 s) γ'

def q2 (j : Nat) : E := L.X.emb (L.p2 j)
/-- Step 4: the random element at the point 0 and entry j at the point j. -/
def fold2 (v : Nat → E) (γ' : E) (r : E) (ε : E) : E :=
  interp L.q2 (List.range (L.M2 + 1)) (fun j => if j = 0 then r else L.fold1 v (j - 1) γ') ε
def X2 (lg : Log Val F) (γ γ' : E) (s : Val → F) (ε : E) : E := L.fold2 (L.xv lg γ s) γ' (L.elt L.ex0 s) ε
def Y2 (lg : Log Val F) (γ' : E) (s : Val → F) (ε : E) : E := L.fold2 (L.yv lg s) γ' (L.elt L.ey0 s) ε
def term2 (lg : Log Val F) (γ γ' : E) (ε : Nat) (s : Val → F) : E :=
  L.X2 lg γ γ' s (L.q2 ε) * L.Y2 lg γ' s (L.q2 ε) - L.elt (L.m2 ε) s
/-- [H(ε)], and [H(1)] = [z] − ∑_{j=2}^{M2} [H(j)]. -/
def H2 (lg : Log Val F) (γ : E) (s2 : Nat → E) (γ' : E) (s4 : Nat → E) (s : Val → F) (ε : Nat) : E :=
  if ε = 1 then L.z1 lg γ s2 γ' s - lsum (List.range (L.M2 - 1)) fun j => L.elt (L.m2 (j + 2)) s + s4 (j + 2)
  else L.elt (L.m2 ε) s + s4 ε
/-- Step 5: the scalar z. The scalars x and y are X2 and Y2 at γ''. -/
def z2 (lg : Log Val F) (γ : E) (s2 : Nat → E) (γ' : E) (s4 : Nat → E) (γ'' : E) (s : Val → F) : E :=
  interp L.q2 (List.range (2 * L.M2 + 1)) (L.H2 lg γ s2 γ' s4 s) γ''

/-- The points of both folds are distinct, and both sizes are positive. -/
structure Ok : Prop where
  M1_pos : 0 < L.M1
  M2_pos : 0 < L.M2
  zeta : ∀ a b, a < 2 * L.M1 → b < 2 * L.M1 → L.ζ ^ a = L.ζ ^ b → a = b
  p2_inj : ∀ a b, a ≤ 2 * L.M2 → b ≤ 2 * L.M2 → L.p2 a = L.p2 b → a = b

end Layout

/-- Step 6: Comb = â + ∑_ι γ^ι a_ι over the values vals 0, ..., vals (n − 1), with the power 1 on value 0. -/
def comb {F E Val : Type} [Field F] [Field E] (X : Ext F E) (blind : Nat → Val) (n : Nat) (vals : Nat → Val)
    (γ : E) (s : Val → F) : E :=
  X.ofCoords (fun k => s (blind k)) + lsum (List.range n) fun t => γ ^ (t + 1) * X.emb (s (vals t))

end MM
