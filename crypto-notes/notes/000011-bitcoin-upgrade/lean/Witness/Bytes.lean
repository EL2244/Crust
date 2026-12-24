import Spec.Shrincs.Reference
import Standards.Fips205.Lemmas
/-! Addresses and messages on sample values, and the search for a counter. -/
namespace Upgrade.Shrincs
open ManyKeys Reference

/-- One address for each kind of hash at a position, with the fields that `shrincs.py` gives it. -/
theorem addresses : let k : KL := (2, 30, 40); let p : KF := ⟨(200, 50), by decide⟩
    [Tw.wotsTwHash k 5 6, .wotsTwPk k, .xmssTree 2 30 6 8, .forsLeaf 30 40 8, .forsTree 30 40 6 8, .forsRoots 30 40,
      .wotsCHash p 5 6, .wotsCPk p, .fxmssTree 200 50].map Tw.address =
    [(2, 30, 0, 40, 5, 6), (2, 30, 1, 40, 0, 0), (2, 30, 2, 0, 7, 8), (0, 30, 3, 40, 0, 8), (0, 30, 3, 40, 7, 8),
      (0, 30, 4, 40, 0, 0), (200, 50, 16, 0, 5, 6), (200, 50, 17, 0, 0, 0), (201, 50, 18, 0, 0, 0)] := by decide +kernel

/-- The fields of the address whose bytes count from 1 to 32. -/
theorem fields_bytes : fields (.ofFn fun i => .ofNat 8 (i + 1)) =
    (0x01020304, 0x05060708090a0b0c0d0e0f10, 0x11121314, 0x15161718, 0x191a1b1c, 0x1d1e1f20) := by decide +kernel

/-- What the four functions on messages take for the roots 1 and 2, the context 3 and the message 4. -/
theorem bound_bytes : let root (x : Fin 256) : Bytes := .replicate 15 0 ++ [x]
    [Use.prfL, .hashL, .prfF, .hashF].map (bound · (1, 2) ([3], [4])) =
    [[0, 1, 3] ++ root 2 ++ [4], root 1 ++ [0, 1, 3] ++ root 2 ++ [4],
      [0, 1, 3] ++ root 1 ++ [4], root 2 ++ [0, 1, 3] ++ root 1 ++ [4]] := by decide +kernel

/-- Six fields as one number, a byte each. -/
def packed : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Word
  | (l, t, Y, x, y, z) => fin _ ([l, t, Y, x, y, z].foldl (256 * · + ·) 0)
/-- A table whose hashes and stateless PRF answer with their address. It is 0 elsewhere. -/
def echo : ∀ i : (scheme 0 1).In, (scheme 0 1).Out i
  | .hash t _ => packed t.address
  | .prf _ (.wotsTwPrf (l, t, k) c) => packed (l, t, 5, k, c, 0)
  | .prf _ (.forsPrf t k i) => packed (0, t, 6, k, 0, i)
  | .prf .. | .ctr .. | .prfL .. | .prfF .. => (0 : Word)
  | .hashL .. | .hashF .. => (0 : Digest)

open Standards.Fips205 in
/-- At eight addresses, F, H, T and PRF read `echo` at the address that they are given. -/
theorem echoes : letI := functions echo
    [F 0 (address 2 30 0 43 5 6) 0, T 35 0 (address 2 30 1 43 0 0) 0 (by decide), H 0 (address 2 30 2 0 7 8) 0,
      F 0 (address 0 30 3 43 0 8) 0, H 0 (address 0 30 3 43 7 8) 0, T 10 0 (address 0 30 4 43 0 0) 0 (by decide),
      PRF 0 0 (address 2 30 5 43 5 0), PRF 0 0 (address 0 30 6 43 0 8)].map (words · 0) =
    [(2, 30, 0, 43, 5, 6), (2, 30, 1, 43, 0, 0), (2, 30, 2, 0, 7, 8), (0, 30, 3, 43, 0, 8), (0, 30, 3, 43, 7, 8),
      (0, 30, 4, 43, 0, 0), (2, 30, 5, 43, 5, 0), (0, 30, 6, 43, 0, 8)].map packed := by decide +kernel

/-- The stateful signer gives up only if no counter of 16 bits gives the digit sum. -/
theorem gives_up {n} (H : ∀ i : (scheme n 1).In, (scheme n 1).Out i) (skSeed skPrf tree p m)
    (h : signStateful H skSeed skPrf tree p m = none) :
    let pk := shrincsKeygen H skSeed skPrf tree
    let d : Digest := H (.hashF (H (.prfF skPrf p (str .prfF pk m))) p (str .hashF pk m))
    ∀ c < 65536, digitSum (hGrind H p d c) ≠ 240 := by
  simp only [signStateful, Option.map_eq_none_iff, List.find?_eq_none, List.mem_range, decide_eq_true_eq] at h
  exact fun c hc => h c (by omega)

end Upgrade.Shrincs
