import Rep3.Spec.Circuit
/-!
# Two layers of S-boxes in one round (the third gadget of `app:mpc-listing`)

Everything is prepared in rounds `t₀` to `t₀ + 2` and published in round `t`, in the printed order: the first layer (order 0), `e₁` to `e₆`
(orders 1 to 6), and `f₆` down to `f₀` (orders 7 to 13). Where the paper is silent this follows `tf-mpc/src/sboxes/pair.rs`, except that it
splits a byte over the basis `1, Y`. The statements at the end are proved in `Rep3/Circuit/TwoLayers*.lean`.
-/
namespace Faest.Rep3
namespace TwoLayers
open Tower (lo hi Y)

def sum {ι : Type} (l : List ι) (f : ι → B8) : B8 := l.foldr (fun i acc => f i + acc) 0

/-- `i, …, 6` -/
def toSix (i : Nat) : List Nat := List.range' i (7 - i)

/-! ## A product of bytes is three products in `F₁₆` -/

def join (p q r : Sec B8) : Sec B8 := fun s => p s * (1 + Y) + q s * (Y + Y * Y) + r s * Y
def low (x : Sec B8) : Sec B8 := fun s => lo (x s)
def high (x : Sec B8) : Sec B8 := fun s => hi (x s)
def both (x : Sec B8) : Sec B8 := fun s => lo (x s) + hi (x s)

def prepare (t : Nat) (x y : Sec B8) : Build (Sec B8) := do
  let p ← mulBytes t .F16 (low x) (low y)
  let q ← mulBytes t .F16 (high x) (high y)
  let r ← mulBytes t .F16 (both x) (both y)
  pure (join p q r)

/-- `x y + a`. Each of the three products is published under a mask of its own. -/
def publish (t order : Nat) (x y a : Sec B8) : Build (Held B8) := do
  let p ← maskedBytes t order .F16 (low x) (low y) (low a)
  let q ← maskedBytes t order .F16 (high x) (high y) fun _ => 0
  let r ← maskedBytes t order .F16 (both x) (both y) (both a)
  pure ⟨join p.m q.m r.m, join p.r q.r r.r⟩

/-! ## The first layer -/

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | i :: l => subsets l ++ (subsets l).map (i :: ·)

/-- The monomials of degree at most 7 in eight bits. -/
def monomials : List (List Nat) := (subsets (List.range 8)).filter (·.length ≤ 7)

/-- After `n` rounds, the monomials of degree at most `2^n` in the bits of `r`. -/
def prepareMonomials (t₀ : Nat) (r : Sec B8) : Nat → Build (List Nat → Sec Bool)
  | 0 => pure fun | [] => fun _ => true | i :: _ => fun s => (r s).val.getLsbD i
  | n + 1 => do
    let μ ← prepareMonomials t₀ r n
    Build.each μ (fun S => mulBits (t₀ + n) (μ (S.take (2 ^ n))) (μ (S.drop (2 ^ n))))
      (monomials.filter fun S => 2 ^ n < S.length ∧ S.length ≤ 2 ^ (n + 1))

/-- The coefficient of a monomial in the bits of `r` in `f (m + r)`, as a function of `m`. -/
def coefficient (f : B8 → B8) : List Nat → B8 → B8
  | [] => f
  | i :: S => coefficient (fun m => f m + f (m + byte (2 ^ i))) S

/-- The inverse, as a wire that exists before round `t`, and as published in that round by products with 1. -/
def first (t₀ t : Nat) (h : Held B8) : Build (Sec B8 × Held B8) := do
  let μ ← prepareMonomials t₀ h.r 3
  let y : Sec B8 := fun s => sum monomials fun S => coefficient (· ^ 254) S (h.m s) * .ofBool (μ S s)
  pure (y, ← publish t 0 (fun _ => 1) y fun _ => 0)

/-! ## The second layer -/

/-- `x_k = x^(2^k)` -/
def conj (x : Sec B8) (k : Nat) : Sec B8 := fun s => x s ^ 2 ^ k

/-- Stands for `s₀ = 1` and `t₇ = 1`. -/
def unit : Held B8 := ⟨fun _ => 0, fun _ => 1⟩

/-- Entry `k` is `e_k`, with `s_k` as its mask, for `k` from 1 to the last argument. -/
def publishE (t : Nat) (x : Sec B8) : Nat → Build (Nat → Held B8)
  | 0 => pure fun _ => unit
  | k + 1 => do
    let e ← publishE t x k
    let new ← publish t (k + 1) (e k).r (conj x (k + 1)) fun _ => 0
    pure fun j => if j = k + 1 then new else e j

/-- Term `j` of `f_i`, which is `s_{j-i}^(2^i) (t_j + t_{j+1} x_{j+1})`, but without the `t_i` that the masks supply. -/
def term (t₀ t : Nat) (x : Sec B8) (e f : Nat → Held B8) (i j : Nat) : Build (Held B8) :=
  let R := conj (e (j - i)).r i
  (if j = i then pure (f (j + 1)).r else if j = 6 then pure R else prepare t₀ R (f (j + 1)).r) >>= fun factor =>
  (if j = i then pure fun _ => 0 else prepare t₀ R (f j).r) >>= fun addend =>
  publish t (13 - i) factor (conj x (j + 1)) addend

/-- Entry `i` is `f_i`, with `t_i` as its mask, for the first `n` of `i = 6, …, 0`. -/
def publishF (t₀ t : Nat) (x : Sec B8) (e : Nat → Held B8) : Nat → Build (Nat → Held B8)
  | 0 => pure fun _ => unit
  | n + 1 => do
    let i := 6 - n
    let f ← publishF t₀ t x e n
    let terms ← Build.each (fun _ => unit) (term t₀ t x e f i) (toSix i)
    let new : Held B8 := ⟨fun s => sum (toSix i) fun j => (terms j).m s, fun s => sum (toSix i) fun j => (terms j).r s⟩
    pure fun j => if j = i then new else f j

/-- `v_i`, given at least `7 - i` steps. -/
def solve (e f : Nat → B8) : (steps i : Nat) → B8
  | 0, _ => 0
  | n + 1, i => f i + sum (toSix (i + 1)) fun j => e (j - i) ^ 2 ^ i * solve e f n j

/-- The inverse of `x`, as `v₀ + t₀`. -/
def second (t₀ t : Nat) (x : Sec B8) : Build (Held B8) := do
  let e ← publishE t x 6
  let f ← publishF t₀ t x e 7
  pure ⟨fun s => solve (fun k => (e k).m s) (fun i => (f i).m s) 7 0, (f 0).r⟩

/-- `x_{i+1} ⋯ x₇` -/
def rest (x : B8) (i : Nat) : B8 := (toSix i).foldr (fun j acc => x ^ 2 ^ (j + 1) * acc) 1

end TwoLayers
open TwoLayers

def twoLayers {κ : Type} [DecidableEq κ] (t₀ t : Nat) (l₁ l₂ : Layer κ) (h : κ → Held B8) : Build (κ → Held B8) := do
  let h := l₁.onHeld h
  let mid ← Build.each (fun i => (fun s => (h i).m s + (h i).r s, h i)) (fun i => first t₀ t (h i)) l₁.boxes
  Build.each (l₂.onHeld fun j => (mid j).2) (fun i => second t₀ t fun s => l₂.mix (fun j => (mid j).1 s) i) l₂.boxes

/-- The printed identities. -/
def TwoLayersIdentity : Prop := ∀ (x : B8) (s t : Nat → B8), s 0 = 1 → t 7 = 1 →
  let e k := s k + s (k - 1) * x ^ 2 ^ k
  let f i := sum (toSix i) fun j => s (j - i) ^ 2 ^ i * (t j + t (j + 1) * x ^ 2 ^ (j + 1))
  let v i := t i + rest x i
  (∀ i, i ≤ 6 → f i = v i + sum (toSix (i + 1)) fun j => e (j - i) ^ 2 ^ i * v j) ∧ v 0 = t 0 + x ^ 254

/-- Two S-boxes in a row cost each party `270 + 1248 = 1518` bits, and one round after the preparation. -/
def TwoLayersCost : Prop := ∀ (κ : Type) [DecidableEq κ] (t₀ t : Nat) (l₁ l₂ : Layer κ) (h : κ → Held B8) (stage i : Nat),
  let N := ((twoLayers t₀ t l₁ l₂ h).run stage i).2
  N.bits = 270 * l₁.boxes.length + 1248 * l₂.boxes.length ∧
  ∀ g ∈ N, if g.2.masked then g.2.round = t ∧ g.2.field = .F16 else t₀ ≤ g.2.round ∧ g.2.round < t₀ + 3

end Faest.Rep3
