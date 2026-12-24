import Mathlib.Data.List.Basic
import Sylvanite.Spec.Lemmas.Math.Fips202.IncrementalMore
/-! KECCAK-f on natural numbers, which the kernel evaluates much faster, and its agreement with the specification. -/
namespace Sylvanite.Fips202.Fast

def rot (x k : Nat) : Nat := (x <<< k) % 2 ^ 64 ||| x >>> (64 - k)
def andn (x y : Nat) : Nat := (2 ^ 64 - 1 - x) &&& y

/-- `k l`, after the kernel has evaluated every entry of `l`. -/
def force {α} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: r, k => Nat.casesOn x (force r fun r => k (0 :: r)) fun y => force r fun r => k (y.succ :: r)

theorem force_eq {α} (l : List Nat) (k : List Nat → α) : force l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x r ih => cases x <;> exact ih _

def theta : List Nat → List Nat
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] =>
    let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
    let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
    let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
    let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
    let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
    let d0 := c4 ^^^ rot c1 1
    let d1 := c0 ^^^ rot c2 1
    let d2 := c1 ^^^ rot c3 1
    let d3 := c2 ^^^ rot c4 1
    let d4 := c3 ^^^ rot c0 1
    [a0 ^^^ d0, a1 ^^^ d1, a2 ^^^ d2, a3 ^^^ d3, a4 ^^^ d4, a5 ^^^ d0, a6 ^^^ d1, a7 ^^^ d2, a8 ^^^ d3, a9 ^^^ d4, a10 ^^^ d0, a11 ^^^ d1, a12 ^^^ d2, a13 ^^^ d3, a14 ^^^ d4, a15 ^^^ d0, a16 ^^^ d1, a17 ^^^ d2, a18 ^^^ d3, a19 ^^^ d4, a20 ^^^ d0, a21 ^^^ d1, a22 ^^^ d2, a23 ^^^ d3, a24 ^^^ d4]
  | a => a

def rhoPi : List Nat → List Nat
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] =>
    [rot a0 0, rot a6 44, rot a12 43, rot a18 21, rot a24 14, rot a3 28, rot a9 20, rot a10 3, rot a16 45, rot a22 61, rot a1 1, rot a7 6, rot a13 25, rot a19 8, rot a20 18, rot a4 27, rot a5 36, rot a11 10, rot a17 15, rot a23 56, rot a2 62, rot a8 55, rot a14 39, rot a15 41, rot a21 2]
  | a => a

def chi (rc : Nat) : List Nat → List Nat
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] =>
    [a0 ^^^ andn a1 a2 ^^^ rc, a1 ^^^ andn a2 a3, a2 ^^^ andn a3 a4, a3 ^^^ andn a4 a0, a4 ^^^ andn a0 a1, a5 ^^^ andn a6 a7, a6 ^^^ andn a7 a8, a7 ^^^ andn a8 a9, a8 ^^^ andn a9 a5, a9 ^^^ andn a5 a6, a10 ^^^ andn a11 a12, a11 ^^^ andn a12 a13, a12 ^^^ andn a13 a14, a13 ^^^ andn a14 a10, a14 ^^^ andn a10 a11, a15 ^^^ andn a16 a17, a16 ^^^ andn a17 a18, a17 ^^^ andn a18 a19, a18 ^^^ andn a19 a15, a19 ^^^ andn a15 a16, a20 ^^^ andn a21 a22, a21 ^^^ andn a22 a23, a22 ^^^ andn a23 a24, a23 ^^^ andn a24 a20, a24 ^^^ andn a20 a21]
  | a => a

def round (a : List Nat) (rc : Nat) : List Nat := force (chi rc (rhoPi (theta a))) id
def keccakF (a : List Nat) : List Nat := (roundConstants.map (·.toNat)).foldl round a

theorem list25 {α} {a : List α} (h : a.length = 25) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24, a = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨a14, _ | ⟨a15, _ | ⟨a16, _ | ⟨a17, _ | ⟨a18, _ | ⟨a19, _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | ⟨a23, _ | ⟨a24, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

abbrev nats (a : List (BitVec 64)) : List Nat := a.map (·.toNat)

theorem theta_eq {a : List (BitVec 64)} (h : a.length = 25) : nats (Fips202.theta a) = theta (nats a) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, rfl⟩ := list25 h
  simp [nats, Fips202.theta, ofLanes, lane, List.range_succ, theta, rot]

theorem rhoPi_eq {a : List (BitVec 64)} (h : a.length = 25) : nats (pi (rho a)) = rhoPi (nats a) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, rfl⟩ := list25 h
  simp [nats, pi, rho, rhoOffsets, ofLanes, lane, List.range_succ, rhoPi, rot]

theorem chi_eq {a : List (BitVec 64)} (h : a.length = 25) (rc) :
    nats (iota rc (Fips202.chi a)) = chi rc.toNat (nats a) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, rfl⟩ := list25 h
  simp [nats, Fips202.chi, iota, ofLanes, lane, List.range_succ, chi, andn]

theorem length_ofLanes (f) : (ofLanes f).length = 25 := by simp [ofLanes]

theorem length_round (a : List (BitVec 64)) (rc) : (Fips202.round a rc).length = 25 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ :=
    list25 (a := Fips202.chi (pi (rho (Fips202.theta a)))) (length_ofLanes _)
  rw [Fips202.round, e]; rfl

theorem round_eq {a : List (BitVec 64)} (h : a.length = 25) (rc) :
    nats (Fips202.round a rc) = round (nats a) rc.toNat := by
  rw [round, force_eq, id, Fips202.round, chi_eq (a := pi (rho (Fips202.theta a))) (by simp [pi, ofLanes]),
    rhoPi_eq (a := Fips202.theta a) (by simp [Fips202.theta, ofLanes]), theta_eq h]

theorem rounds_eq (l : List (BitVec 64)) {a : List (BitVec 64)} (h : a.length = 25) :
    nats (l.foldl Fips202.round a) = (l.map (·.toNat)).foldl round (nats a) := by
  induction l generalizing a with
  | nil => rfl
  | cons rc l ih => rw [List.foldl_cons, ih (length_round _ _), round_eq h]; rfl

def absorbBlock (s : List (BitVec 64)) (b : List (BitVec 8)) : List (BitVec 64) :=
  if (xorBlock s b).length = 25 then
    force (nats (xorBlock s b)) fun a => force (keccakF a) (·.map (BitVec.ofNat 64))
  else Fips202.absorbBlock s b

theorem absorbBlock_eq : absorbBlock = Fips202.absorbBlock := by
  funext s b
  unfold absorbBlock
  split
  · rename_i h
    rw [force_eq, force_eq, keccakF, ← rounds_eq _ h, Fips202.absorbBlock, Fips202.keccakF]
    simp [nats, Function.comp_def]
  · rfl

def blocks' : Nat → List Nat → List (List (BitVec 8))
  | 0, _ => []
  | n + 1, p => (p.take 136).map (BitVec.ofNat 8) :: blocks' n (p.drop 136)

theorem blocks'_eq (n : Nat) (p : List (BitVec 8)) : blocks' n (p.map (·.toNat)) = blocks 136 n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [blocks', blocks, ← List.map_drop, ih, ← List.map_take]; simp [Function.comp_def]

/-- SHAKE256 with at most one block of output. -/
def shake256 (m : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  force ((pad 136 0x1f#8 m).map (·.toNat)) fun l =>
    ((bytesOfState (((blocks' (l.length / 136) l).foldl absorbBlock zeroState))).take 136).take n

theorem shake256_eq (m : List (BitVec 8)) {n : Nat} (h : 0 < n ∧ n ≤ 136) :
    Fips202.shake256 m n = shake256 m n := by
  rw [Fips202.shake256_eq, sponge, show (n + 136 - 1) / 136 = 1 by omega, shake256, force_eq,
    absorbBlock_eq, blocks'_eq]
  simp [squeeze, absorbed, absorb]

end Sylvanite.Fips202.Fast
