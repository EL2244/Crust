import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Outer.Proof.Reader.RefPure
import Refine.Aggregate.Proof.Check.MathOpen
import Refine.Aggregate.Proof.Table.MathPoints
open aggregate_verify.forms.two_layer

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

def Exact {α ε : Type} (r : core.result.Result α ε) (p : Prop) (R : α → Prop) : Prop :=
  match r with
  | .Ok x => p ∧ R x
  | .Err _ => ¬ p

def ExactK {α ε : Type} (r : core.result.Result α ε) (p : Prop) (K : ε → Prop) (R : α → Prop) : Prop :=
  match r with
  | .Ok x => p ∧ R x
  | .Err e => ¬ p ∧ K e

theorem ExactK.split {α ε : Type} {r : core.result.Result α ε} {p K R} (h : ExactK r p K R) :
    Exact r p R ∧ ∀ e, r = .Err e → K e := by
  cases r with
  | Ok x => exact ⟨h, fun _ e => nomatch e⟩
  | Err e => exact ⟨h.1, fun _ x => by cases x; exact h.2⟩

def u64s (l : List U64) : List ℕ := l.map (·.val)
def u32s (l : List U32) : List ℕ := l.map (·.val)
def u8s (l : List U8) : List ℕ := l.map (·.val)

def entOf (x : forms.two_layer.Entry) : Entries.Entry := ⟨x.shard.val, x.pair_list.val, bitSet 64 (u64s x.bits.val)⟩

def callOf : Asked → Call
  | .One m _ => .one (msgOf m)
  | .PairLists all => .each (all.val.map pairsOf)

def AskedOk : Asked → Prop
  | .One m _ => MessageOk m
  | .PairLists all => ∀ s ∈ all.val, PairListOk s

def NeedValid : Asked → Prop
  | .One _ (.MoreThan a b) => a.val < b.val
  | _ => True

def NeedMet : Asked → List Shown → Prop
  | .One _ need, l => ∀ s ∈ l, Met need s.weight s.total
  | .PairLists _, _ => True

def Shows (c : header.Header) (l : List Shown) (v : List Signers) : Prop :=
  v.map shownOf = l ∧ ∀ s ∈ v, s.id = c.id ∧ Readable s

def held : Picked → messages.MessageList
  | .Whole s => s.val.messages
  | .Own l => l

end Refine.Aggregate.Check
