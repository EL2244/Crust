import Aggregate.Circuit.Proof.Ball.Count
import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Slot.CountList
import Aggregate.Unregistered.Proof.Key.SigFullRun

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

def ix (j : ℕ) : ℕ :=
  if j < 6400 then
    if j % 256 < 240 then
      (if j % 256 < 24 then 1121 else if j % 256 < 48 then 5946 else 521) + 25 * (j % 256) + j / 256
    else if j < 256 then 7272 + j else (if j < 1792 then 768 else 6802) + 16 * (j / 256) + j % 256
  else if j < 7168 then
    if j < 6470 then j + 1042 else if j < 6471 then 1120 else if j < 6496 then j + 50 else if j < 6504 then j + 650
    else if j < 6952 then j + 1024 else j + 1040
  else if j < 8160 then j - 7168 else if j < 8176 then j - 184 else if j < 8192 then j - 7168 else j + 16

def full : ℕ := 0xffffffffffffffff

def dm (i : ℕ) : ℕ :=
  if i < 1024 then
    if i < 400 then 0 else if i < 976 then
      (if i / 16 % 6 = 5 then full else if i / 16 % 6 = 0 then 0x7777777777777777 else 0)
    else if i < 1008 then 0 else if i < 1016 then full else 0
  else if i < 7154 then full
  else if i < 7528 then
    if i < 7185 then 0x7f7f7f7f7f7f7f7f else if i < 7186 then 0x7f7f7f7f7f7f7f else if i < 7238 then full
    else if i < 7239 then 0xf else if i < 7351 then full else if i < 7352 then 0xff00000000000000
    else if i < 7502 then full else if i < 7510 then 0xffffff else if i < 7521 then 0x1ffffffffffff else 0
  else if i < 7551 then 0x1ffffffffffff else if i < 7575 then full else if i < 7576 then 0xcccccccccccccccc
  else if i < 7976 then full else if i < 7992 then 0xcccccccccccccccc
  else if i < 8028 then full else if i < 8029 then 0x7fffffffffff else 0

def single (rows : List AndW) : List (ℕ × ℕ) := rows.zipIdx.map fun x => (x.2, x.1.2.2.2.toNat)

def on (x : AndW) (m : W) : AndW := pushW x.1 x.2.1 x.2.2.1 m

def glueRows : List AndW := row0 [] ++ (List.range 96).map row1W
def glueSteps : List (ℕ × ℕ) := (0, full) :: (List.range 96).flatMap fun g =>
  [(g + 1, 0x8888888888888888), (g + 1, 0x1111111111111111), (g + 1, 0x2222222222222222), (g + 1, 0x4444444444444444)]

def tselRows : List AndW := (List.range 25).map fun l =>
  pushW (wd selW) (wd (st l tXof) ^^^ wd (st l tMu)) (wd (tselW l) ^^^ wd (st l tXof)) Circ.ones
def xmuRows : List AndW := (List.range 8).map fun l =>
  pushW (wd selW) (wd (st l tMu) ^^^ wd (st l tU)) (wd (xmuW l) ^^^ wd (st l tMu)) Circ.ones
def capRow : AndW := pushW (wd selW) (wd (sL.dW 15) ^^^ kc (0x7f#64 <<< 56)) (kc 0) (0x7f#64 <<< 56)

theorem selAnds_eq : selAnds = tselRows ++ xmuRows ++ [capRow] := rfl

def cntRows : List AndW := (List.range 32).flatMap fun v =>
  [rowA8 sLF v, if v < 31 then rowB8 sLF v else on (rowB8 sLF 31) (low 56)]
def cntSteps (v0 n : ℕ) : List (ℕ × ℕ) := (List.range' v0 n).flatMap fun v => (List.range 8).flatMap fun q =>
  ((List.range 8).map fun i => (2 * v, 2 ^ (8 * q + i))) ++
    if 8 * v + q < 255 then [6, 0, 1, 2, 3, 4, 5].map fun i => (2 * v + 1, 2 ^ (8 * q + i)) else []

def thSteps : List (ℕ × ℕ) :=
  [(1032, 2, 126), (784, 4, 62), (544, 8, 30), (320, 16, 14), (128, 32, 6), (0, 64, 2)].flatMap fun x : ℕ × ℕ × ℕ =>
    (List.range x.2.2).map fun k => ((x.1 + k * x.2.1) / 64, (2 ^ x.2.1 - 1) * 2 ^ ((x.1 + k * x.2.1) % 64))

def lin (e : WordExpr) : AndW := pushW (kc 0) (kc 0) e (low 49)
def floydRows : List AndW := step4 sLF.proj ++ [lin (linCol sLF.proj), lin (linSp sLF.proj), lin (linSign sLF.proj)]
def posSteps (t0 n : ℕ) : List (ℕ × ℕ) := (List.range' t0 n).flatMap fun t =>
  force (place t).1 fun bin => force (place t).2 fun o =>
  (if t = 0 then [] else ((List.range 6).map fun lev => (8 + 8 * bin + lev, (2 ^ t - 1) * 2 ^ o)) ++
    (List.range t).map fun k => (8 + 8 * bin + 6, 2 ^ (o + k))) ++
  (160, 2 ^ t) :: (List.range 8).map fun b => (b, 2 ^ t)
def spSteps : List (ℕ × ℕ) := (List.range 49).map fun t => (161, 2 ^ t)
def signSteps (t0 n : ℕ) : List (ℕ × ℕ) := (List.range' t0 n).flatMap fun t =>
  force (place t).1 fun bin => force (place t).2 fun o => (List.range t).map fun k => (8 + 8 * bin + 7, 2 ^ (o + k))

def decSteps : List (ℕ × ℕ) := single (decodeList.take 48) ++
  (List.range' 48 408).flatMap fun i => [(i, 0xcccccccccccccccc), (i, 0x3333333333333333)]

def countRows : List AndW := csaRun.1.ands ++ pack (halved.2.1 ++ chain.1)
def fields (x : AndW) : List ℕ := x.2.2.1.terms.filterMap fun t =>
  match t with
  | .rot j m r => bif Nat.beq r 0 && Nat.beq j (word (x.2.2.1.terms.headD t)) then some m.toNat else none
  | .spread .. => none
def countSteps : List (ℕ × ℕ) := countRows.zipIdx.flatMap fun x => (fields x.1).map fun m => (x.2, m)

theorem ix_cases (j : ℕ) :
    (j < 6400 ∧ j % 256 < 24 ∧ ix j = 1121 + 25 * (j % 256) + j / 256 ∧ 1121 ≤ ix j ∧ ix j < 1721) ∨
    (j < 6400 ∧ 24 ≤ j % 256 ∧ j % 256 < 48 ∧ ix j = 5946 + 25 * (j % 256) + j / 256 ∧ 6546 ≤ ix j ∧ ix j < 7146) ∨
    (j < 6400 ∧ 48 ≤ j % 256 ∧ j % 256 < 240 ∧ ix j = 521 + 25 * (j % 256) + j / 256 ∧ 1721 ≤ ix j ∧ ix j < 6521) ∨
    (240 ≤ j ∧ j < 256 ∧ ix j = 7272 + j) ∨
    (256 ≤ j ∧ j < 1792 ∧ 240 ≤ j % 256 ∧ ix j = 768 + 16 * (j / 256) + j % 256 ∧ 1024 ≤ ix j ∧ ix j < 1120) ∨
    (1792 ≤ j ∧ j < 6400 ∧ 240 ≤ j % 256 ∧ ix j = 6802 + 16 * (j / 256) + j % 256 ∧ 7154 ≤ ix j ∧ ix j < 7442) ∨
    (6400 ≤ j ∧ j < 6470 ∧ ix j = j + 1042) ∨ (j = 6470 ∧ ix j = 1120) ∨ (6470 < j ∧ j < 6496 ∧ ix j = j + 50) ∨
    (6496 ≤ j ∧ j < 6504 ∧ ix j = j + 650) ∨ (6504 ≤ j ∧ j < 6952 ∧ ix j = j + 1024) ∨
    (6952 ≤ j ∧ j < 7168 ∧ ix j = j + 1040) ∨ (7168 ≤ j ∧ j < 8160 ∧ ix j + 7168 = j) ∨
    (8160 ≤ j ∧ j < 8176 ∧ ix j + 184 = j) ∨ (8176 ≤ j ∧ j < 8192 ∧ ix j + 7168 = j) ∨ (8192 ≤ j ∧ ix j = j + 16) := by
  obtain ⟨e, he⟩ : ∃ e, ix j = e := ⟨_, rfl⟩
  rw [he]
  unfold ix at he
  split_ifs at he <;> (repeat (first | (left; omega) | right)) <;> omega

theorem st_inj {a b : ℕ} (ha : a < 6400) (hb : b < 6400)
    (h : 25 * (a % 256) + a / 256 = 25 * (b % 256) + b / 256) : a = b := by
  have e : ∀ r q r' q' : ℕ, q < 25 → q' < 25 → 25 * r + q = 25 * r' + q' → r = r' ∧ q = q' := by intros; omega
  obtain ⟨e1, e2⟩ := e _ _ _ _ (by omega) (by omega) h
  omega

set_option maxHeartbeats 1000000 in
theorem ix_inj : Function.Injective ix := by
  intro a b h
  rcases ix_cases a with g | g | g | g | g | g | g | g | g | g | g | g | g | g | g | g <;>
  rcases ix_cases b with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k <;>
  first | omega | exact st_inj g.1 k.1 (by omega)

end Aggregate.Circuit.Unregistered.SigFull
