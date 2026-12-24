import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

namespace Mldsa.LawG.Tab

def low (P e : ℕ) : ℕ := P &&& (1 <<< e - 1)

/-- k n, with n as a numeral. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.casesOn (motive := fun _ => α) (Nat.add n 1) (k n) fun m => k m

def packT (W : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, off => force off f
  | d + 1, off => packT W f d off + (packT W f d (off + 2 ^ d)) <<< (W * 2 ^ d)

def mapD (W : ℕ) (g : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, off, P => force off (g · P)
  | d + 1, off, P => mapD W g d off (low P (W * 2 ^ d)) +
      (mapD W g d (off + 2 ^ d) (P >>> (W * 2 ^ d))) <<< (W * 2 ^ d)

def chk (W : ℕ) (p : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, off, P, Q => force off (p · P Q)
  | d + 1, off, P, Q => chk W p d off (low P (W * 2 ^ d)) (low Q (W * 2 ^ d)) &&
      chk W p d (off + 2 ^ d) (P >>> (W * 2 ^ d)) (Q >>> (W * 2 ^ d))

def F2 (i : ℕ) : ℕ := Nat.rec 1 (fun k r => r * ((2 * k + 1) * (2 * k + 2))) i
def D2 (l : ℕ) : ℕ := Nat.rec 1 (fun k r => r * (2 * k + 1)) l
def F1 (i : ℕ) : ℕ := Nat.rec 1 (fun k r => r * (k + 1)) i

def mT (z : ℕ) (rows : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  z * 0 ^ (2 * i) + 2 * (rows.map fun r => r.1 * r.2 ^ (2 * i)).sum

/-- The rows in groups, where the second entries of group a are to be multiplied by 2 ^ a. -/
def spread (G : List (List (ℕ × ℕ))) : List (ℕ × ℕ) := G.foldr (fun g l => g ++ l.map fun r => (r.1, 2 * r.2)) []
/-- mT z (spread G), summed group by group. -/
def mG (z : ℕ) (G : List (List (ℕ × ℕ))) (i : ℕ) : ℕ :=
  z * 0 ^ (2 * i) + 2 * G.foldr (fun g x => x * (4 ^ i + 1) + (g.map fun r => r.1 * r.2 ^ (2 * i)).sum - x) 0

/-- 2048 * (2 i)! / 4 ^ i, a whole number for i below 1024. -/
def H (i : ℕ) : ℕ := Nat.rec 2048 (fun k r => r * ((2 * k + 1) * (2 * k + 2)) / 4) i
def nq (J i : ℕ) : ℕ := H J * 2048 / H i
def nrmz (J : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ := if i ≤ J then u i * nq J i else 0

def mulP (W d J : ℕ) (P Q : ℕ) : ℕ :=
  mapD W (fun i x => if i ≤ J then x / H J else 0) d 0 (low (P * Q) (W * 2 ^ d))
def small (W d hb : ℕ) (P Q : ℕ) : Bool :=
  chk W (fun _ x y => Nat.ble (x >>> hb) 0 && Nat.ble (y >>> hb) 0) d 0 P Q
def smallF (d hb : ℕ) (f : ℕ → ℕ) : Bool := (List.range (2 ^ d)).all fun i => Nat.ble (f i >>> hb) 0

end Mldsa.LawG.Tab
