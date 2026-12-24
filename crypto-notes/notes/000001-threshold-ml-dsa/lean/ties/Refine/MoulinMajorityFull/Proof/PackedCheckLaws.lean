import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.QuorumParties
import Rust.MoulinMajorityFull.Funs.PackedCheck
import MoulinMajority.Model.PackedSteps
open Common _root_.Rust Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.link.received moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

def ListData (member inS : Bool) (data : alloc.vec.Vec (alloc.vec.Vec U8)) (f : Form) (v : Vals) : Prop :=
  if member then ∃ d : alloc.vec.Vec U8, data.val = [d] ∧ bytes d.val = if inS then MoulinMajority.pack f v else [] else data.val = []
def SumData (member : Bool) (data : alloc.vec.Vec (alloc.vec.Vec U8)) (f : Form) (v : Vals) : Prop :=
  if member then ∃ d : alloc.vec.Vec U8, data.val = [d] ∧ bytes d.val = MoulinMajority.pack f v else data.val = []

def Coins1 (d : Received) (t : MoulinMajority.Task G) (l : Party G → Vals) : Prop :=
  (∀ j ∈ t.dealers, l j = cut (16, 16) (l j)) ∧ Check.OpensP d t l .Dealers t.dealers 0#usize 0 8 ∧
    Check.OpensP d t l .Dealers t.dealers 1#usize 8 8 ∧ Check.OpensQ d t l .Dealers t.dealers 2#usize 16
def RowsP (d : Received) (side : quorum.Side) (k : Usize) (ls : List (Party G)) (n : ℕ) (f : Party G → ℕ → Fp) : Prop :=
  packed.check.rows_of field.Fp.Insts.Moulin_majority_fullFieldScalar d side k ⦃ r =>
    Check.Tab Check.IsP r.val (ls.length * n) fun m => ls[m / n]?.elim 0 fun j => f j (m % n) ⦄
def RowsQ (d : Received) (side : quorum.Side) (k : Usize) (ls : List (Party G)) (n : ℕ) (f : Party G → ℕ → Fq) : Prop :=
  packed.check.rows_of field.Fq.Insts.Moulin_majority_fullFieldScalar d side k ⦃ r =>
    Check.Tab Check.IsQ r.val (ls.length * n) fun m => ls[m / n]?.elim 0 fun j => f j (m % n) ⦄
def GatedK (d : Received) (t : MoulinMajority.Task G) (l : Party G → Vals) : Prop :=
  let K := t.signers.sort (· ≤ ·)
  (∀ j ∈ t.signers, l j = cut (56, 16) (l j)) ∧ RowsP d .Old 0#usize t.partyList 16 (fun j g => (l j g).1) ∧ RowsP d .Old 1#usize t.partyList 8 (fun j g => (l j (16 + g)).1) ∧
    RowsP d .Signers 2#usize K 24 (fun j g => (l j (24 + g)).1) ∧ RowsP d .Signers 3#usize K 8 (fun j g => (l j (48 + g)).1) ∧
    RowsQ d .Signers 4#usize K 16 (fun j g => (l j g).2) ∧ QuorumIs d.quorum.val t

def FieldsThin (fs : alloc.vec.Vec wire.Field) : Prop :=
  ∀ f ∈ fs.val, f.entry.val.length ≤ 5 ∧ f.other_entry.val.length ≤ 4 ∧ f.to ≠ .Signers

structure CheckLaws (I : prep.Running Self) (line : Self → Line) (p : Role G S) (At : ℕ → Self → S → Prop) (t : MoulinMajority.Task G)
    (i : Party G) (member : Bool) : Prop where
  link : ∀ n x s, At n x s → ∃ o, I.link x = ok o ∧ o.isSome = member
  group : ∀ n x s, At n x s → ∃ c, I.quorum x = ok c ∧ QuorumIs c.val t
  party : ∀ n x s L, At n x s → I.link x = ok (some L) → ∃ c : quorum.Quorum,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global L.quorum = ok c ∧ QuorumIs c t ∧
    ∃ h : L.place.val < (allParties t).length, (allParties t)[L.place.val] = i
  first : ∀ x s fs data (xf : PartyState G → Vals), At 12 x s → packed.check.first_coins = ok fs → FieldsThin fs →
    (i ∈ t.dealers → cut (16, 16) (xf (p.own s)) = xf (p.own s)) →
    ListData member (decide (i ∈ t.dealers)) data [(false, 8), (false, 8), (true, 16)] (xf (p.own s)) →
    Check.Lands p line X.toTables (I.carry x fs data) (listSent i t.dealers.toFinset ∅ xf) s (line x)
      fun d x' _ l s' => At 13 x' s' ∧ p.own s' = p.own s ∧ Coins1 d t l
  coin : ∀ n x s fs data (xf : PartyState G → Vals), At n x s → n = 14 ∨ n = 16 → packed.check.coin = ok fs → FieldsThin fs →
    (i ∈ t.dealers → cut (8, 0) (xf (p.own s)) = xf (p.own s)) →
    ListData member (decide (i ∈ t.dealers)) data [(false, 8)] (xf (p.own s)) →
    Check.Lands p line X.toTables (I.carry x fs data) (listSent i t.dealers.toFinset ∅ xf) s (line x)
      fun d x' _ l s' => At (n + 1) x' s' ∧ p.own s' = p.own s ∧ Check.Listed t d l
  sum : ∀ n x s (count : Usize) len fs data (xf : PartyState G → ℕ → Check.Kp), At n x s → n = 13 ∨ n = 15 → 8 * count.val = len →
    (if n = 13 then len = 16 * (plan t).k1 - 16 else len = 16 * (plan t).k2) →
    packed.check.summed count = ok fs → FieldsThin fs →
    SumData member data [(false, len)] (cut (len, 0) (ofP (flatten (xf (p.own s))) +
      padOver i t.parties (p.own s).streams (.opening (.ofNat 32 n)))) →
    Check.Lands p line X.toTables (I.carry x fs data) (sumSent t i n len xf) s (line x)
      fun d x' r _ s' => At (n + 1) x' s' ∧ p.own s' = p.own s ∧ Check.Summed d len r
  gate : ∀ x s fs data (xf : PartyState G → Vals), At 17 x s → packed.check.gate = ok fs → FieldsThin fs →
    cut (if i ∈ t.signers then (56, 16) else (24, 0)) (xf (p.own s)) = xf (p.own s) →
    ListData member true data ([(false, 16), (false, 8)] ++ if i ∈ t.signers then [(false, 24), (false, 8), (true, 16)] else [])
      (xf (p.own s)) →
    Check.Lands p line X.toTables (I.carry x fs data) (listSent i t.parties (echo t i) xf) s (line x)
      fun d x' _ l s' => At 18 x' s' ∧ GatedK d t l
  pads : ∀ n x s L (w : alloc.vec.Vec field.Fp) len (f : ℕ → Fp), At n x s → I.link x = ok (some L) →
    Check.Tab Check.IsP w.val len f → len ≤ 51200 →
    packed.check.padded_over_s L w ⦃ d => bytes d.val = MoulinMajority.pack [(false, len)]
      (cut (len, 0) (ofP f + padOver i t.parties (p.own s).streams (.opening (.ofNat 32 n)))) ⦄

end Refine.MoulinMajorityFull.Packed
