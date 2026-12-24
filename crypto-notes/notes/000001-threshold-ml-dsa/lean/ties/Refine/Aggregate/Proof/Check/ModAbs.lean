import Refine.Aggregate.Proof.Check.Abs
open Aggregate.Iop.KeyLists Aggregate.Reader aggregate_verify.forms.two_layer

namespace Refine.Aggregate.Check.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

structure HeaderOk (c : header.Header) (com : Words Nw) : Prop where
  opens : Mod.Opens com
  version : c.version = .Module
  words : wds c.words.val = com.1
  n : c.n.val = listSize com
  lc : c.lc.val = (classOf (listSize com)).lc
  ln : c.ln.val = (classOf (listSize com)).ln
  total : c.total.val = totalOf com

theorem HeaderOk.of {g c com} (h : HeaderIs g c com) : HeaderOk c com := by
  obtain ⟨a, b, d, e, f, t, _⟩ := h
  exact ⟨a, b, d, e, by rw [← f], by rw [← f], t⟩

structure EntOk (n : ℕ) (x : forms.two_layer.Entry) : Prop where
  len : x.bits.length = 2 ^ (classOf n).ln / 64
  count : x.count.val = #(entOf x).bm
  step4 : (classOf n).Step4 n (entOf x)

def Reads (n : ℕ) (v : List forms.two_layer.Entry) (es : ℕ → Entries.Entry) : Prop :=
  ∀ c, (h : c < v.length) → EntOk n v[c] ∧ entOf v[c] = es c

noncomputable def resultsAt (com : Words Nw) (k : ℕ) (es : ℕ → Entries.Entry) (call : Call) : List Shown :=
  (match call with
    | .each lists => lists
    | .one _ => [pairList (classOf (listSize com)) k es call]).map fun l =>
    ⟨l, ∑ j ∈ listed l, weightOf com j, totalOf com⟩

def PickIs (call : Call) (n : ℕ) (es : ℕ → Entries.Entry) (x : Picked) (c : ℕ) : Prop :=
  MessageListOk (held x) ∧ messagesOf (held x) = (classOf n).msgList call (es c)

end Refine.Aggregate.Check.Mod
