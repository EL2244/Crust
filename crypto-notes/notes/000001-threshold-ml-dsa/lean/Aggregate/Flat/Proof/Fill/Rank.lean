import Aggregate.Circuit.Proof.Slot.CountList
import Aggregate.Flat.Proof.Fill.Solve

/-! # The order in which a prover fills a slot -/

namespace Aggregate.Full
open Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

local notation:60 a:61 " under " b:61 => Nat.blt a b
/-- The step of the shuffle that owns bit `s` of a bin. -/
def stepAt (bin s : ℕ) : ℕ :=
  bif bin under 16 then (bif s under (48 - bin) then 48 - bin else bin + 16)
  else bif bin under 17 then (bif s under 32 then 32 else bif s under 47 then 15 else bif s under 61 then 14 else 3)
  else bif bin under 18 then (bif s under 13 then 13 else bif s under 25 then 12 else bif s under 36 then 11 else bif s under 46 then 10
    else bif s under 55 then 9 else bif s under 63 then 8 else 1)
  else bif s under 7 then 7 else bif s under 13 then 6 else bif s under 18 then 5 else bif s under 22 then 4 else 2
/-- The rank of bit `s` of the `i`-th free word. -/
def freeRank (i s : ℕ) : ℕ :=
  bif 487 under i then 100000 + 64 * i + s
  else bif i under 96 then 1 + (s + 1) % 4
  else bif i under 128 then 1016 + 32 * (8 * (i - 96) + s / 8) + s % 8
  else bif i under 160 then 1000 + 32 * (8 * (i - 128) + s / 8) + s % 8
  else bif i under 181 then 22000 - (64 * (i - 160) + s)
  else bif i under 300 then 23000 + i
  else bif i under 452 then 24000 + 1024 * stepAt ((i - 300) / 8) s +
    (bif (i - 300) % 8 under 6 then (i - 300) % 8 else bif (i - 300) % 8 under 7 then 10 + s else 200 + s)
  else bif i under 453 then 24100 + 1024 * s
  else bif i under 454 then 23600 + s
  else bif i under 455 then 1
  else bif i under 480 then 400 else 600
/-- The planes of `c`. -/
def isC (j s : ℕ) : Bool := 8159 under j && j under 8176 && 1 under s % 4
def rank (j s : ℕ) : ℕ :=
  bif j under 6400 then
    bif j % 256 under 240 then (bif 23 under j % 256 && j % 256 under 48 then 500 + j % 256 else 100 + j % 256)
    else bif j under 256 then (bif j under 248 then 24110 + 1024 * s else 90000)
    else freeRank (16 * (j / 256 - 1) + (j % 256 - 240)) s
  else bif j under 7168 then freeRank (j - 6016) s
  else bif isC j s then 1000000 else 0
/-- The bits that the rows may define: not the states of the permutation, and in the last 1,024 words the planes of `c`. -/
def free (j s : ℕ) : Bool := bif j under 6400 then 239 under j % 256 else j under 7168 || isC j s

/-- The index of a free word, and bounds on the ranks in a word. -/
def index (j : ℕ) : ℕ := bif j under 6400 then 16 * (j / 256 - 1) + (j % 256 - 240) else j - 6016
def freeHi (i : ℕ) : ℕ :=
  bif 487 under i then 100063 + 64 * i else bif i under 96 then 4 else bif i under 128 then 1247 + 256 * (i - 96)
  else bif i under 160 then 1231 + 256 * (i - 128) else bif i under 181 then 22000 - 64 * (i - 160)
  else bif i under 300 then 23000 + i else bif i under 452 then 89999 else bif i under 453 then 89999 else bif i under 454 then 23663
  else bif i under 455 then 1 else bif i under 480 then 400 else 600
def hi (j : ℕ) : ℕ :=
  bif j under 6400 then
    bif j % 256 under 240 then (bif 23 under j % 256 && j % 256 under 48 then 500 + j % 256 else 100 + j % 256)
    else bif j under 256 then (bif j under 248 then 89999 else 90000) else freeHi (16 * (j / 256 - 1) + (j % 256 - 240))
  else bif j under 7168 then freeHi (j - 6016)
  else bif 8159 under j && j under 8176 then 1000000 else 0
def lo (j : ℕ) : ℕ := bif Nat.beq (hi j) 89999 then 24000 else bif Nat.beq (hi j) 4 then 1 else
  bif Nat.beq (hi j) 1000000 then 1000000 else bif rank j 0 under rank j 63 then rank j 0 else rank j 63
theorem cond_le {c : Bool} {a b a' b' : ℕ} (h : a ≤ a') (h' : b ≤ b') : cond c a b ≤ cond c a' b' := by cases c <;> assumption
theorem cond_top {c : Bool} {a b n : ℕ} (h : c = true → a ≤ n) (h' : b ≤ n) : cond c a b ≤ n := by cases c <;> simp_all
theorem rank_le (j s : ℕ) (hs : s < 64) : rank j s ≤ hi j := by
  have step (b : ℕ) : stepAt b s ≤ 48 := by
    unfold stepAt
    refine cond_top (fun h => cond_top (fun _ => by omega) (by rw [Nat.blt_eq] at h; omega)) ?_
    repeat' with_reducible refine cond_top (fun _ => ?_) ?_
    all_goals omega
  have one (i : ℕ) : freeRank i s ≤ freeHi i := by
    have := step ((i - 300) / 8)
    have : (bif (i - 300) % 8 under 6 then (i - 300) % 8 else bif (i - 300) % 8 under 7 then 10 + s else 200 + s) ≤ 263 := by
      exact cond_top (fun _ => by omega) (cond_top (fun _ => by omega) (by omega))
    unfold freeRank freeHi
    iterate 11 refine cond_le (by omega) ?_
    exact le_rfl
  unfold rank hi
  refine cond_le (cond_le le_rfl (cond_le (cond_le (by omega) le_rfl) (one _))) (cond_le (one _) ?_)
  unfold isC
  cases 8159 under j && j under 8176 <;> cases 1 under s % 4 <;> simp

def full (l : List AndW) : List (AndW × W) := l.map fun x => (x, x.2.2.2)
def lin (e : WordExpr) : AndW × W := ((kc 0, kc 0, e, 0), low 49)
def glueF : List AndW := (List.range 96).map row1W
def part0 : List (AndW × W) := full (row0 [] ++ glueF ++ selAnds.take 33)
def part1 : List (AndW × W) := full ((step1 sLF).take 63) ++
  ((step1 sLF).drop 63).map (fun x => (x, low 56 &&& x.2.2.2)) ++ full (step2 sLF)
def part2 : List (AndW × W) := full (step3 sLF)
def part3 : List (AndW × W) := full (step4 sLF.proj) ++ [lin (linCol sLF.proj), lin (linSp sLF.proj), lin (linSign sLF.proj)]
def third (k : ℕ) : List (AndW × W) := (full decodeList).filter fun x => Nat.beq k (min 2 ((floor lo x.1 - 131232) / 9600))
def part5 : List (AndW × W) := full countList.dropLast
/-- The rows that define bits: all but the glue's second rows, the cap, the counter's last byte and the last borrow. -/
def part (k : ℕ) : List (AndW × W) := [part0, part1, part2, part3, third 0, third 1, third 2, part5].getD k []
/-- The part that defines the bits of a word. -/
def tag (j : ℕ) : ℕ := bif j under 256 then 3 else bif 7167 under j then 6 else
  bif index j under 96 then 0 else bif index j under 181 then 1 else bif index j under 300 then 2 else bif index j under 454 then 3
  else bif index j under 488 then 0 else bif index j under 638 then 4 else bif index j under 788 then 5 else bif index j under 936 then 6 else 7
def Runs (k : ℕ) : Prop := run rank lo hi (fun j s => free j s && Nat.beq (tag j) k) (places (part k)) 0 0 0 = true

end Aggregate.Full
