import Mathlib.Algebra.Ring.Nat

namespace MoulinTracked.Proof.Lines18.Sign

def force {α : Type} (n : ℕ) (k : ℕ → α) : α := match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

structure Quad (R : Type) where
  (t0 t1 t2 t3 : R)

section
variable {R : Type} [CommSemiring R]

def lgs : List R → List (Quad R × Quad R) → Bool → R
  | [], _, _ => 0
  | μ :: _, [], _ => μ
  | μ :: μs, r :: rs, b => μ * (if b then r.1.t0 else r.2.t0) + lgs μs rs (!b)

def quad (ν a M s1 s2 s3 s4 lg : R) : Quad R :=
  ⟨M * (s1 + a * (s2 + a * (s3 + a * s4)) + lg), M * (ν * (s2 + a * (s3 + a * s4)) + lg),
    M * (ν * ν * (s3 + a * s4) + lg), M * (ν * ν * ν * s4 + lg)⟩

def nxt (ν a M : R) (μt μf : List R) : List (Quad R × Quad R) → Quad R × Quad R
  | r1 :: r2 :: r3 :: r4 :: rs =>
    (quad ν a M r1.2.t3 r2.1.t2 r3.2.t1 r4.1.t0 (lgs μt rs false), quad ν a M r1.1.t3 r2.2.t2 r3.1.t1 r4.2.t0 (lgs μf rs true))
  | _ => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)

def small (ν a M : R) (k : ℕ) : Quad R := ⟨M * a ^ k, M * (ν * a ^ (k - 1)), M * (ν ^ 2 * a ^ (k - 2)), M * ν ^ 3⟩

def rws (ν a M : R) (μt μf : List R) : ℕ → List (Quad R × Quad R)
  | 0 => [3, 2, 1, 0].map fun k => (small ν a M k, small ν a M k)
  | n + 1 => nxt ν a M μt μf (rws ν a M μt μf n) :: rws ν a M μt μf n

def dot : List R → List R → R
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def hor (x : R) : List ℕ → R
  | [] => 0
  | a :: l => a + x * hor x l

end

def forceQ {α : Type} (q : Quad ℕ) (k : Quad ℕ → α) : α :=
  force q.t0 fun a => force q.t1 fun b => force q.t2 fun c => force q.t3 fun d => k ⟨a, b, c, d⟩

def rwsN (ν a M : ℕ) (μt μf : List ℕ) : ℕ → List (Quad ℕ × Quad ℕ) → List (Quad ℕ × Quad ℕ)
  | 0, l => l
  | n + 1, l => forceQ (nxt ν a M μt μf l).1 fun p => forceQ (nxt ν a M μt μf l).2 fun q => rwsN ν a M μt μf n ((p, q) :: l)

def forceL {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | a :: l, k => force a fun b => forceL l fun l' => k (b :: l')

def odds : List (Quad ℕ × Quad ℕ) → List ℕ
  | r :: _ :: rs => r.1.t0 :: odds rs
  | [r] => [r.1.t0]
  | [] => []

def avals (ν m x : ℕ) (μt μf : List ℕ) (Lm : ℕ) : List ℕ :=
  odds ((rwsN ν (ν + x) (m * x) μt μf (2 * Lm - 4) (rws ν (ν + x) (m * x) μt μf 0)).reverse.drop 7)

def dec (d : ℕ) : ℕ := (d % 2 ^ 28) <<< (d / 2 ^ 28) + d % 2 ^ (d / 2 ^ 28 - 20)

def unp : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => dec (x % 2 ^ 40) :: unp n (x / 2 ^ 40)

def chkRow (β : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | a :: l, t, x => decide (x % β ≤ t * a) && force (x / β) fun y => chkRow β l (t + 1) y

def chkRows (β m : ℕ) (ab a1 z0 : List ℕ) : List ℕ → ℕ → List ℕ → List ℕ → Bool
  | [], _, _, _ => true
  | x :: xs, n, zb, z1 => forceL (unp (min (2 * n) m + 1) x) fun r =>
    decide (z0.getD n 0 ≤ r.headD 0) && decide (dot a1 (z1.drop 3) < β) &&
      force (dot ab (zb.drop 3) / β) (fun y => chkRow β r.tail 1 y) &&
      force (hor β r) fun vb => force (hor 1 r) fun v1 => chkRows β m ab a1 z0 xs (n + 1) (vb :: zb) (v1 :: z1)

def chkZ (B ν m : ℕ) (μt μf z0 xs : List ℕ) : Bool :=
  forceL μt fun μt => forceL μf fun μf => forceL z0 fun z0 => force (2 ^ B + 1) fun β =>
    forceL (avals ν m β μt μf (xs.length - 1)) fun ab => forceL (avals ν m 1 μt μf (xs.length - 1)) fun a1 =>
      chkRows β m ab a1 z0 xs 0 [] []

def dotN : ℕ → List ℕ → List ℕ → ℕ
  | n + 1, a :: as, b :: bs => a * b + dotN n as bs
  | _, _, _ => 0

def adv {α : Type} (i : ℕ) : List (ℕ × List ℕ) → ℕ × List ℕ → (ℕ × List ℕ → List (ℕ × List ℕ) → α) → α
  | [], e, k => k e []
  | d :: ds, e, k => if 2 * i ≤ d.1 then adv i ds d k else k e (d :: ds)

def go : ℕ → ℕ × List ℕ → List (ℕ × List ℕ) → List ℕ → List ℕ
  | 0, _, _, _ => []
  | n + 1, e, ds, R => adv n ds e fun e' ds' => dotN (2 * n + 1) e'.2 R :: go n e' ds' R.tail

def ustep (L N pm : ℕ) (e : ℕ × List ℕ) (ds : List (ℕ × List ℕ)) (r : ℕ) (R : List ℕ) : List ℕ :=
  force (L * min (r + 1) (pm - 1 - r)) fun top =>
    List.replicate (N - (top + 1)) 0 ++ go (top + 1) e ds (R.drop (N - (top + L + 1)))

def heads (L N pm : ℕ) (e : ℕ × List ℕ) (ds : List (ℕ × List ℕ)) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, r, R => R.getD (N - 1) 0 :: forceL (ustep L N pm e ds r R) fun R' => heads L N pm e ds n (r + 1) R'

def forceE {α : Type} : List (ℕ × List ℕ) → (List (ℕ × List ℕ) → α) → α
  | [], k => k []
  | e :: l, k => force e.1 fun m => forceL e.2 fun z => forceE l fun l' => k ((m, z) :: l')

def pick (L : ℕ) (tab : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  (tab.filter fun e => L < e.2.length).map fun e => (e.1, unp (min (2 * L) e.1 + 1) (e.2.getD L 0))

def chkU (L h : ℕ) (tab : List (ℕ × List ℕ)) (out : List (ℕ × ℕ × ℕ)) : Bool :=
  forceE (pick L tab).reverse fun es => decide (L * (2 * h) ≤ (es.headD (0, [])).1) && decide (0 < L * h) &&
    forceL (heads L (L * h + L + 1) (2 * h) (es.headD (0, [])) es (2 * h + 1) 0 (List.replicate (L * h + L) 0 ++ [1])) fun hs =>
      out.all fun o => decide (o.1 ≤ 2 * h) && decide (hs.getD o.1 0 * 2 ^ (o.2.2 * o.1) ≤ o.2.1 ^ o.1 * 7102 ^ (L * o.1))

end MoulinTracked.Proof.Lines18.Sign
