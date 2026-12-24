import Aggregate.Outer.Statement.Scheme
import Refine.Aggregate.Proof.Table.MathAcc
import Refine.Aggregate.Proof.Table.MathBridge
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fields

open Finset

namespace Refine.Aggregate.Table.Mod

open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Refine.Aggregate.Terms
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (wd saltOf)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)

theorem accWords_eq (b : Cls) (free : ℕ → Word) : accWords b free =
    (List.finRange ((pinOf own b).MU + (pinOf own b).M + 6)).reverse.flatMap
      (chunk (pinOf own b).MU (pinOf own b).M (cz b) free) ++
    (List.range 4).map fun l => free (4 * (cz b + 23) + l) := rfl

theorem expandList_eq (b : Cls) (hc : cz b ≤ (pinOf own b).MU) (hm : 18 ≤ (pinOf own b).M)
    {c : List Word} {free : ℕ → Word} (h : 4 * (cz b + 24) ≤ c.length)
    (e : ∀ i < 4 * (cz b + 24), free i = pt c i) :
    expandList (pinOf own b).MU (pinOf own b).M 4 (cz b) c = accWords b free := by
  have := expandFrom_eq hc hm h e ((pinOf own b).MU + (pinOf own b).M + 6)
  rw [freeCount_all hc hm, Nat.sub_self, Nat.mul_zero, List.drop_zero] at this
  rw [expandList, show (pinOf own b).MU + (pinOf own b).M + 2 + 4 = (pinOf own b).MU + (pinOf own b).M + 6 from rfl,
    this, accWords_eq, ← List.map_coe_finRange_eq_range (n := _ + 6), ← List.map_reverse,
    List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun k _ => ?_
  rw [constAt_zOf, chunk]
  cases hz : zOf (pinOf own b).MU (pinOf own b).M (cz b) k with
  | some x => simp only [Option.map_some]
  | none => simp only [Option.map_none]; rw [card_zOf hc hm]

variable {Nw : ℕ} (F : Fixed Nw)

theorem statementList_eq (b : Cls) (com : Words Nw) (x : Names) (free : ℕ → Word) :
    statementList 65535 (List.ofFn (F.key b)) ((List.range 7).map fun i => com.at (1 + i))
      (saltOf com) (accWords b free) (payload F b com x) = statement F com b x free := by
  simp [statementList, pad16, statement, saltOf]

theorem accWords_length (b : Cls) (free : ℕ → Word) : (accWords b free).length = 4 * nv b + 4 := by
  rw [accWords_eq, List.length_append, length_four _ (chunk_length _ _ _ _)]
  simp [nv]

def headOf (b : Cls) (com : Words Nw) : List Word :=
  [1, 65535] ++ List.ofFn (F.key b) ++ (List.range 7).map (fun i => com.at (1 + i)) ++ saltOf com ++
    List.replicate 9 0

theorem headOf_length (b : Cls) (com : Words Nw) : (headOf F b com).length = 32 := by
  simp [headOf, saltOf]

theorem statement_split (b : Cls) (com : Words Nw) (x : Names) (free : ℕ → Word) :
    statement F com b x free = headOf F b com ++ (accWords b free ++ payload F b com x) := by
  rw [← List.append_assoc]; rfl

theorem statement_length (b : Cls) (com : Words Nw) (x : Names) (free : ℕ → Word) :
    (statement F com b x free).length = 36 + 4 * nv b + (payload F b com x).length := by
  rw [statement_split, List.length_append, List.length_append, headOf_length, accWords_length]; omega

theorem parseOk_statement (sl : ℕ) (b : Cls) (com : Words Nw) (x : Names) (free : ℕ → Word) :
    ParseOk sl (nv b) (statement F com b x free) ↔
      sl ≤ 30 ∧ 36 + 4 * nv b + (payload F b com x).length ≤ 2 ^ sl := by
  rw [ParseOk, statement_length]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, by omega, fun i h1 h2 => ?_⟩⟩
  rw [statement_split, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [headOf_length]; exact h2), headOf,
    List.getElem?_append_right (by simp [saltOf]; omega), List.getElem?_replicate]
  split_ifs <;> rfl

theorem held_statement (b : Cls) (com : Words Nw) (x : Names) (free : ℕ → Word) :
    Held (zOf (pinOf own b).MU (pinOf own b).M (cz b)) fun k =>
      pt (accPoint F.e4 (statement F com b x free) (nv b)) k := by
  intro k c hk
  have h2 : k.val < nv b := k.2
  have w : ∀ l : Fin 4, elWords (statement F com b x free) (nv b - 1 - k) l =
      [wd c.toNat, 0, 0, 0].getD l 0 := fun l => by
    have := l.2
    rw [elWords, statement_split, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [headOf_length]; omega), headOf_length,
      List.getElem?_append_left (by rw [accWords_length]; omega), accWords_eq,
      List.getElem?_append_left (by rw [length_four _ (chunk_length _ _ _ _)]; simp [nv]; omega),
      show 32 + 4 * (nv b - 1 - k) + l - 32 = 4 * (nv b - 1 - k) + l by omega,
      get_four _ (chunk_length _ _ _ _) _ _ (by simp [nv]; omega) _ l.2]
    have e : (List.finRange ((pinOf own b).MU + (pinOf own b).M + 6)).reverse[nv b - 1 - k]'(by
        simp [nv]; omega) = k := by
      apply Fin.ext; simp [List.getElem_reverse, nv]; omega
    simp only [e, chunk, hk]
  show pt _ _ = _
  rw [pt_accPoint _ _ h2, F.low4, w, w, w, w]
  cases c <;> simp [of4, Fields.word, wd, ClaimFold.bit, Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem pinOf_lty (b : Cls) : (pinOf own b).lty ≤ 4 := by revert b; decide +kernel

theorem pin_small (b : Cls) :
    (pinOf own b).MU ≤ 22 ∧ (pinOf own b).M ≤ 21 ∧ (pinOf own b).lty ≤ 4 := by
  revert b; decide +kernel

theorem payload_length (b : Cls) (com : Words Nw) (x : Names) :
    (payload F b com x).length = innerCount b * ((shape b).lc - (shape b).ln + 2 ^ (shape b).ln / 64 + 7) := by
  simp [payload, List.length_flatMap, KeyLists.bitWords, Nat.add_assoc]

theorem payload_small (b : Cls) (com : Words Nw) (x : Names) : (payload F b com x).length ≤ 292 := by
  rw [payload_length]
  revert b
  decide +kernel

theorem accTrue_iff (b : Cls) (st : List Word) (x : Names) :
    AccTrue F b st x ↔ (sysOf F b st).tab (pt (accPoint F.e4 st (nv b))) +
      entrySum (pinOf own b).MU (pinOf own b).M
        (MessageClaim.mtEntries (shape b).ln (innerCount b) fun c => Mod.Scheme.word (x c).2)
        (fun k => pt (accPoint F.e4 st (nv b)) k) = accValue F.e4 st (nv b) := by
  have e : ∀ k < nv b, pt (accPoint F.e4 st (nv b)) k = F.e4 (elWords st (nv b - 1 - k)) :=
    fun k hk => pt_accPoint _ _ hk
  rw [mstar_congr (sysOf F b st) fun k hk => e k (by
      have := pinOf_lty b
      have : k < (pinOf own b).MU + (pinOf own b).M + 2 + (pinOf own b).lty := hk
      unfold nv; omega),
    show (fun k : Fin ((pinOf own b).MU + (pinOf own b).M + 6) => pt (accPoint F.e4 st (nv b)) k) =
      fun k => F.e4 (elWords st (nv b - 1 - k.val)) from funext fun k => e k k.2]
  rfl

theorem class_fits (b : Cls) (h : table.lookup b.val ≠ none) :
    cz b ≤ (pinOf own b).MU ∧ 18 ≤ (pinOf own b).M ∧ (pinOf own b).lty = 4 ∧
      columns (shape b).ln = cz b ∧ (pinOf own b).ly.sl ≤ 30 ∧ len b ≤ 2 ^ (pinOf own b).ly.sl := by
  have all : ∀ b : Cls, table.lookup b.val ≠ none →
      cz b ≤ (pinOf own b).MU ∧ 18 ≤ (pinOf own b).M ∧ (pinOf own b).lty = 4 ∧
        columns (shape b).ln = cz b ∧ (pinOf own b).ly.sl ≤ 30 ∧ len b ≤ 2 ^ (pinOf own b).ly.sl := by
    decide +kernel
  exact all b h

end Refine.Aggregate.Table.Mod
