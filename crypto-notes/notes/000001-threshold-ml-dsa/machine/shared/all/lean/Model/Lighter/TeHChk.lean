import Model.Lighter.Def
import Model.Reject.NumL
import Model.Smooth.ExpBounds
/-! The checker of the suprema Θ and Θ₀: definitions only. The scale is 2^64. -/
namespace Lighter.TeH
open Rej.Num

def r3 (k : Nat) : Nat := (k + 1) * (k + 2) * (k + 3)
def r4 (k : Nat) : Nat := (k + 1) * (k + 2) * (k + 3) * (k + 4)
noncomputable def cN (r : Nat → Nat) (a b : Nat) : Nat := cond (Nat.ble b a) (force (a - b) r) 0
/-- The terms of the third difference with step S at the point 31 S − b, by sign. -/
noncomputable def pos (r : Nat → Nat) (b : Nat) : Nat := cN r 285212669 b + 3 * cN r 268435453 b
noncomputable def neg (r : Nat → Nat) (b : Nat) : Nat := 3 * cN r 276824061 b + cN r 260046845 b
noncomputable def Q3 (b : Nat) : Nat := force b fun b => pos r3 b - neg r3 b
noncomputable def Q4 (b : Nat) : Nat := force b fun b => force (b + 134217728) fun c => force (b + 51185561) fun d =>
  (122 * pos r4 b + 121 * neg r4 c + neg r4 d) - (122 * neg r4 b + 121 * pos r4 c + pos r4 d)

noncomputable def withL (l : List Nat) : (List Nat → Bool) → Bool :=
  List.rec (fun k => k []) (fun x _ ih k => force x fun x' => ih fun t => k (x' :: t)) l
noncomputable def tabN (f : Nat → Nat) (n : Nat) : Nat → List Nat :=
  Nat.rec (fun _ => []) (fun _ ih j => force (Nat.succ j) fun j' => f j :: ih j') n
noncomputable def axp (x : Nat) (b : List Nat) : List Nat → List Nat :=
  List.rec (fun acc => acc) (fun y _ ih acc => List.casesOn (motive := fun _ => List Nat) acc (force (x * y) fun s => s :: ih [])
    fun a t => force (x * y + a) fun s => s :: ih t) b
noncomputable def mixL (N : Nat) (Q l : List Nat) : Nat → List Nat :=
  List.rec (fun p => normL (axp (𝐔 - p) Q [])) (fun c t ih p => normL (axp (c - p) (Q.drop (N * (t.length + 1))) (ih c))) l
abbrev Quad := Nat × Nat × Nat × Nat
noncomputable def withQ (c : List Nat) : List Nat → List Nat → (List Quad → Bool) → Bool :=
  List.rec (fun _ _ k => k []) (fun x _ ih b a k => List.casesOn (motive := fun _ => Bool) b false fun y b' =>
    List.casesOn (motive := fun _ => Bool) a false fun z a' =>
      force ((y - z) * 2 ^ 64) fun u => force (x - y) fun v => force (2 ^ 64 - x) fun w => ih b' a' fun t => k ((z, u, v, w) :: t)) c
noncomputable def loopK (mu E e e2 bd : Nat) (l : List Quad) : Nat → Bool :=
  List.rec (fun _ => true) (fun q _ ih z => force (z * mu / 2 ^ 64 + 1) fun z' =>
    cond (Nat.ble (z' * (q.1 * E + q.2.1 + q.2.2.1 * e + q.2.2.2 * e2)) bd) (ih z') false) l
noncomputable def upow (b i : Nat) : Nat → Nat := Nat.rec (fun z => z) (fun _ ih z => force (z * b / 2 ^ 64 + 1) ih) i
noncomputable def allN (f : Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih i => cond (f i) (force (Nat.succ i) ih) false) n
def lp (R : Row) : Rat := R.L * (𝐩ₙ - 1 : Nat) / 𝐩ₙ
noncomputable def cells (mu1 E1 e1 : Nat) (θ : List Nat) (q : List Quad) (i : Nat) : Bool :=
  force (upow mu1 i (2 ^ 64)) fun mu => force (upow E1 i (2 ^ 64)) fun E => force (upow e1 i (2 ^ 64)) fun e =>
    force (e * e / 2 ^ 64 + 1) fun e2 => force (θ.getD i 0 * 2 ^ 152) fun bd => loopK mu E e e2 bd q (2 ^ 64)
/-- The bounds θ (8 i) hold for i0 ≤ i < i0 + n, on intervals of length h = S / N. -/
noncomputable def chk (R : Row) (N h : Nat) (Q : Nat → Nat) (Den : Nat) (θ : List Nat) (i0 n : Nat) : Bool :=
  force (lp R).num.toNat fun a => force (lp R).den fun b => cond (Nat.beq (N * h) 𝐒 && Nat.blt (𝐠 * b) a)
    (withL (tabN (fun j => Q (h * j)) (63 * N) 0) fun T => withL (mixL N T R.A 0) fun H0 =>
      withL ((H0.take (48 * N)).map fun x => x * 2 ^ 64 / Den + 1) fun H =>
        withQ (H.take (16 * N)) (H.drop (16 * N)) (H.drop (32 * N)) fun q =>
          force (Sm.posHi (2 ^ 64) 20 (h * b) a) fun mu1 => force (Sm.posHi (2 ^ 64) 20 (𝐠 * b) a) fun E1 =>
            force (Sm.negHi (2 ^ 64) 20 (𝐠 * b) a) fun e1 => Nat.beq q.length (16 * N) && allN (fun i => force (8 * i) (cells mu1 E1 e1 θ q)) n i0) false
/-- The values between the multiples of 2 d follow by convexity. -/
noncomputable def mid (θ : List Nat) (d X : Nat) : Bool := allN (fun i => cond (Nat.beq (i % (2 * d)) d)
  (Nat.blt 0 (θ.getD (i - d) 0) && Nat.blt 0 (θ.getD i 0) && Nat.ble (θ.getD (i - d) 0 * θ.getD (i + d) 0) (θ.getD i 0 * θ.getD i 0)) true) X 0
noncomputable def full (R : Row) (N h : Nat) (Q : Nat → Nat) (Den : Nat) (θ : List Nat) (n : Nat) : Bool :=
  chk R N h Q Den θ 0 (n + 1) && (mid θ 4 (8 * n) && (mid θ 2 (8 * n) && mid θ 1 (8 * n)))
def D3 : Nat := 6 * 𝐒 ^ 3 * 𝐔
def D4 : Nat := 24 * 𝐒 ^ 3 * 𝐩ₙ * 𝐔
end Lighter.TeH
