import Aggregate.Outer.Proof.Entries.Top
import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Check.ModMathEntry
open Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Indices Refine.Aggregate

open Finset Aggregate.Iop Aeneas Aeneas.Std

namespace Aggregate.Reader.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Math.Check
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Entry Call listed lookup_of_rising)
open Aggregate.Iop.KeyLists (saltOf bitWords)

theorem _root_.Refine.Aggregate.step5_each (s : Shape) (k : ℕ) (es : ℕ → Entry) (lists : List (List (ℕ × Bytes))) :
    s.Step5 k es (Call.each lists) ↔ (∀ c < k, (es c).r < lists.length) ∧ ∀ r < lists.length,
      listed (lists.getD r []) ⊆ unionTo s es (fun c => (es c).r = r) k ∧
        unionTo s es (fun c => (es c).r = r) k ⊆ listed (lists.getD r []) := by
  refine and_congr_right' (forall₂_congr fun r _ => ?_)
  rw [← Subset.antisymm_iff]
  rfl

theorem _root_.Refine.Aggregate.step5_one (s : Shape) (k : ℕ) (es : ℕ → Entry) (M : Bytes) :
    s.Step5 k es (Call.one M) ↔ ∀ c < k, (es c).r < 1 := by
  simp [Class.Step5]

theorem _root_.Refine.Aggregate.indices_listed {s : Shape} {k : ℕ} {es : ℕ → Entry} {lists : List (List (ℕ × Bytes))}
    (h : s.Step5 k es (Call.each lists)) {c : ℕ} (hc : c < k) :
    s.named (es c) ⊆ listed (lists.getD (es c).r []) := fun _ hj =>
  (((step5_each s k es lists).1 h).2 _ (h.1 c hc)).2
    ((mem_unionTo _ _ _ _ _).2 ⟨c, hc, rfl, hj⟩)

theorem _root_.Refine.Aggregate.pick_one (M : Bytes) (s : Shape) (e : Entry) :
    s.msgList (Call.one M) e = List.replicate #e.bm M := by
  simp [Class.msgList, Call.message]

theorem _root_.Refine.Aggregate.pick_each (lists : List (List (ℕ × Bytes))) (s : Shape) (e : Entry) :
    s.msgList (Call.each lists) e = ((s.named e).sort (· ≤ ·)).map fun j =>
      ((lists.getD e.r []).lookup j).getD [] := by
  rw [sort_indices, List.map_map]; rfl

theorem _root_.Refine.Aggregate.pick_whole {lists : List (List (ℕ × Bytes))} {s : Shape} {e : Entry}
    (hs : (s.named e).sort (· ≤ ·) = (lists.getD e.r []).map Prod.fst) :
    s.msgList (Call.each lists) e = (lists.getD e.r []).map Prod.snd := by
  have h := sort_rising (s.named e)
  rw [hs] at h
  rw [pick_each, hs, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  rw [Function.comp_apply, lookup_of_rising h (j := p.1) (M := p.2) hp]; rfl

theorem _root_.Refine.Aggregate.length_pick (call : Call) (s : Shape) (e : Entry) : (s.msgList call e).length = #e.bm := by
  simp [Class.msgList]

def _root_.Refine.Aggregate.digits (s : Shape) (t : ℕ) : List Word :=
  (List.range (s.lc - s.ln)).map fun l => KeyLists.wd ((t >>> l) &&& 1)

variable (F : Mod.Scheme.Fixed Nw)

def _root_.Refine.Aggregate.payloadTo (s : Shape) (k : ℕ) (com : Words Nw) (x : ℕ → Entry × MsgList) : List Word :=
  (List.range k).flatMap fun c =>
    (List.range (s.lc - s.ln)).map (fun l => KeyLists.wd ((x c).1.t.testBit l).toNat) ++
      bitWords (x c).1.bm (2 ^ s.ln / 64) ++ List.ofFn (F.dig (saltOf com) (code (x c).2))

theorem _root_.Refine.Aggregate.payload_eq (b : Compile.Cls) (com : Words Nw) (x : ℕ → Entry × MsgList) :
    payload F b com x = payloadTo F (shape b) (innerCount b) com x := rfl

theorem _root_.Refine.Aggregate.payload_succ (s : Shape) (k : ℕ) (com : Words Nw) (x : ℕ → Entry × MsgList) :
    payloadTo F s (k + 1) com x = payloadTo F s k com x ++ (digits s (x k).1.t ++
      bitWords (x k).1.bm (2 ^ s.ln / 64) ++
      List.ofFn (F.dig (saltOf com) (code (x k).2))) := by
  simp only [payloadTo, digits, shift_and_one, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem _root_.Refine.Aggregate.pairList_one (s : Shape) (k : ℕ) (es : ℕ → Entry) (M : Bytes) :
    _root_.Refine.Aggregate.pairList s k es (.one M) =
      ((unionTo s es (fun _ => True) k).sort (· ≤ ·)).map fun j => (j, M) := by
  rw [unionTo_all]; rfl

end Aggregate.Reader.Mod
