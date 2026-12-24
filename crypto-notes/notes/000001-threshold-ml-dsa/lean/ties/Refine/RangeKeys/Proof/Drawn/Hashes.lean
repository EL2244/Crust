import Refine.RangeKeys.Proof.Drawn.Values
import Refine.RangeKeys.Proof.Base
/-! # The digests and values of the run, by the twin of the sponge -/
noncomputable section
namespace Refine.RangeKeys.Drawn
open Common Rust Spec Fips204.Twin Fips204.Keccak
open Refine.Nilas (label first)
set_option maxRecDepth 100000

/-- The first m blocks of cSHAKE256 under the label s. -/
def blocks (s : String) (x : Bytes) (m : ℕ) : ℕ := stream 136 4 (bytepad (encodeString [] ++ encodeString (label s)) 136 ++ x) m
theorem byte_eq {s : String} (hs : label s ≠ []) (x : Bytes) {m i : ℕ} (hi : i < 136 * m) :
    (cshake256 (label s) x i).val = blocks s x m / 256 ^ i % 256 := by
  rw [cshake256, cshake256N, if_neg fun c => hs c.2]
  exact sponge_eq 136 (by omega) 4 (by decide) _ m i hi
theorem first_eq {s : String} (hs : label s ≠ []) (x : Bytes) {n : ℕ} (hn : n ≤ 136) :
    first (cshake256 (label s) x) n = Fips204.integerToBytes (blocks s x 1) n :=
  List.ext_getElem (by simp [first, Fips204.integerToBytes]) fun i h _ => Fin.ext (by
    have hi : i < n := by simpa [first] using h
    simp only [first, Fips204.integerToBytes, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact byte_eq hs x (by omega))
def gives (s : String) (x : Bytes) (n : ℕ) (y : Bytes) : Bool := now (blocks s x 1) fun N => decide (Fips204.integerToBytes N n = y)
theorem gives_spec {s x n y} (h : gives s x n y = true) (hs : label s ≠ [] := by decide) (hn : n ≤ 136 := by decide) :
    first (cshake256 (label s) x) n = y := by
  rw [gives, now_eq] at h; rw [first_eq hs x hn]; exact of_decide_eq_true h
def cand (N head j : ℕ) : ℕ :=
  N / 256 ^ (head + 3 * j) % 256 + 256 * (N / 256 ^ (head + 3 * j + 1) % 256) + 65536 * (N / 256 ^ (head + 3 * j + 2) % 256 % 128)
/-- If the first n candidates lie below q, they are the first n values. -/
theorem value_eq {s : String} (hs : label s ≠ []) (x : Bytes) {m head n : ℕ} (hm : head + 3 * n ≤ 136 * m)
    (h : allN n (fun j => Nat.blt (cand (blocks s x m) head j) 8380417) = true) {k : ℕ} (hk : k < n) : let G := cshake256 (label s) x
    ((candidate G head (Nat.nth (candidate G head · < q) k) : ℕ) : Fq).val = cand (blocks s x m) head k := by
  intro G
  have e : ∀ j < n, candidate G head j = cand (blocks s x m) head j := fun j hj => by
    rw [candidate, cand, byte_eq hs x (m := m) (by omega), byte_eq hs x (m := m) (by omega), byte_eq hs x (m := m) (by omega)]
  have lt : ∀ j < n, candidate G head j < q := fun j hj => by
    rw [e j hj]; exact Nat.blt_eq.mp ((allN_iff _).1 h j hj)
  have c : Nat.count (candidate G head · < q) k = k := Nat.count_iff_forall.2 fun j hj => lt j (by omega)
  have := Nat.nth_count (p := (candidate G head · < q)) (lt k hk)
  rw [c] at this
  rw [this, val_cast (lt k hk), e k hk]

def keyAt (i : Fin 4) : Bytes := .replicate 2592 (Fin.ofNat 256 (i.val + 1))
def listIn : Bytes := [87, 2, 4] ++ le 8 2000 ++ (keyAt 0 ++ keyAt 1 ++ keyAt 2 ++ keyAt 3)
def ruleIn : Bytes := 1 :: [1, 7, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 1, 7, 49, 346, 949, 0, 1, 7, 49, 277, 0, 0, 9, 46818, 227400,
  16, 49, 2402].flatMap (le 4)
def sessionIn : Bytes := rho ++ listHash ++ ruleIn ++ (le 4 1 ++ le 2 0 ++ le 2 0) ++ (life ++ life ++ life ++ zeros 64) ++
  (le 8 1000 ++ le 8 2000 ++ [0])
def part (l : ℕ) : Bytes := ([1, 2, 3, 4].flatMap fun i => if i = l then zeros 64 else ekHash) ++ zeros 1568 ++ zeros 4627
def dealerIn (i j k : ℕ) : Bytes := .replicate 64 (Fin.ofNat 256 (16 * i + 3)) ++
  (.replicate 32 (Fin.ofNat 256 i) ++ sid ++ le 1 i ++ ([1, 1, 1, 0] ++ (part j ++ part k)))
def seeds (i j k : ℕ) : Bool := now (blocks "range-keys/dealer" (dealerIn i j k) 2) fun N =>
  allN 34 (fun j => Nat.blt (cand N 128 j) 8380417) &&
    allN 2 fun a => decide (((List.range 17).flatMap fun b => le 3 (cand N 128 (17 * a + b))) = seedOf i a)

theorem list_check : gives "range-keys/list" listIn 64 listHash = true := by
  rewrite [gives, blocks, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem rho_check : gives "range-keys/rho" (zeros 32) 32 rho = true := by
  rewrite [gives, blocks, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem life_check : gives "range-keys/ek" (zeros 2592) 64 life = true := by
  rewrite [gives, blocks, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem ek_check : gives "range-keys/ek" (zeros 1568) 64 ekHash = true := by
  rewrite [gives, blocks, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem sid_check : gives "range-keys/session" sessionIn 64 sid = true := by
  rewrite [gives, blocks, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem two_check : seeds 2 1 3 = true := by
  rewrite [seeds, blocks, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem three_check : seeds 3 1 2 = true := by
  rewrite [seeds, blocks, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem order_check : now (blocks "range-keys/coordinator" (.replicate 64 6) 1) (fun N =>
    allN 15 (fun j => Nat.blt (cand N 0 j) 8380417) && decide (shuffled [1, 2, 3] (fun j => cand N 0 (12 + j)) 3 = [2, 3, 1])) = true := by
  rewrite [blocks, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel

end Refine.RangeKeys.Drawn
