import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

namespace Moulin.Proof.Renyi.Tab

def low (P e : ℕ) : ℕ := P - ((P >>> e) <<< e)

def packT (W : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, off => f off
  | d + 1, off => packT W f d off + (packT W f d (off + 2 ^ d)) <<< (W * 2 ^ d)

def mapD (W : ℕ) (g : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, off, P => g off P
  | d + 1, off, P => mapD W g d off (low P (W * 2 ^ d)) +
      (mapD W g d (off + 2 ^ d) (P >>> (W * 2 ^ d))) <<< (W * 2 ^ d)

def chk (W : ℕ) (p : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, off, P, Q => p off P Q
  | d + 1, off, P, Q => chk W p d off (low P (W * 2 ^ d)) (low Q (W * 2 ^ d)) &&
      chk W p d (off + 2 ^ d) (P >>> (W * 2 ^ d)) (Q >>> (W * 2 ^ d))

def F2 (i : ℕ) : ℕ := Nat.rec 1 (fun k r => r * ((2 * k + 1) * (2 * k + 2))) i
def D2 (l : ℕ) : ℕ := Nat.rec 1 (fun k r => r * (2 * k + 1)) l

def nrmz (J : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ := if i ≤ J then u i * (F2 J / F2 i) else 0

def mulP (W d J : ℕ) (P Q : ℕ) : ℕ :=
  mapD W (fun i x => if i ≤ J then x / F2 J else 0) d 0 (low (P * Q) (W * 2 ^ d))
def small (W d hb : ℕ) (P Q : ℕ) : Bool :=
  chk W (fun _ x y => Nat.ble (x >>> hb) 0 && Nat.ble (y >>> hb) 0) d 0 P Q
def smallF (d hb : ℕ) (f : ℕ → ℕ) : Bool := (List.range (2 ^ d)).all fun i => Nat.ble (f i >>> hb) 0

end Moulin.Proof.Renyi.Tab
