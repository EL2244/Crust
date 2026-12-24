import Aggregate.Circuit.Statement.Fidelity.Instance
open Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.Mod.Compiled Aggregate.Iop.Mod.InnerGame Aggregate.Iop.Mod.Scheme Aggregate.Iop.Oracle

open Classical Finset Aggregate.Circuit
open Aggregate.Iop.Oracle Aggregate.Iop.Events Aggregate.Iop.Placement Aggregate.Iop.Compile
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown (System Doms sorts input label cut index base foldReader texts)
open Aggregate.Iop.Fidelity.PinsTie (Row ids₁ par)
open Aggregate.Iop.Fidelity.Pinned (Rest)
open Aggregate.Iop.Fidelity.Tie (read mats placement recorded layOf addrOf)
open Aggregate.Iop.Fidelity.Built (asked hashed cell indexDig)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Expand)
open Aggregate.Iop.KeyLists (Lst Salt Solver bitWords wd)
open Aggregate.Iop.Mod.Compiled (own pinOf)
open Aggregate.Iop.Mod.Scheme (Fixed Bundle SolverOk sysOf build closedForm)

open Aggregate.Iop.Mod.Fidelity.End

namespace Aggregate.Iop.Mod.Fidelity.Last

open Aggregate.Iop.Fields (K E4)

variable {Nw : ℕ} {β : Type} (F : Scheme.Fixed Nw)

structure Hosts (b : Cls) (y : Shown.System β) (R : Placement.Recorded E4) (pl : Placement) : Prop where
  placed : Placed (Scheme.sysOf F b []) R pl
  within : Within (y.whole.2.map emb) R
  name : List.ofFn y.pinned.name = inK (List.ofFn (F.key b))
  sizes : let s := shape b
    y.pinned.MU = (pinOf Compiled.own b).MU ∧ y.pinned.M = (pinOf Compiled.own b).M ∧ y.pinned.k = innerCount b ∧
    y.pinned.ln = s.ln ∧ y.levels = s.lc - s.ln
  key : ∀ P : ℕ → E4, (Scheme.sysOf F b []).tab P =
    ClaimFold.entrySum y.pinned.MU y.pinned.M y.pinned.key fun i => P i
  clear : ∀ W c l, y.whole.1.1[c]? = some l → ∀ a < 10272,
    (y.ran limbs (asg (Scheme.sysOf F b []) pl W) l.left).clear.getD a 0 = W (F.clear b c a)

variable (ys : List (Shown.System β)) (d : Doms) (D : Compressed.DB (Oracle.Cell sorts) sorts.Val) (keys : List Bytes)
  (ms : List (Mat pinned))

structure Called (com : Words Nw) (s : Indices.Class) (y : Shown.System β) (call : Call index)
    (rows : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) : Prop where
  salt : List.ofFn call.salt = inK (saltOf com) ∧ call.depth = s.lc - s.ln
  root : regDig (game ys d) D call call.depth 0 = some fun i : Fin 7 => Fields.word (com.at (1 + i)).val
  indices : ∀ t, 0 < (shard F keys ms t).nKeys → call.com t ≠ none
  derived : ∀ t bm M w, (∀ i ∈ bm, (M i).length ≤ 207) →
    Derived pinned F.eA (shard F keys ms t) ⟨rows t, bm, M, w⟩
  words : ∀ t st, y.kind.Admits st → st.salt = call.salt → call.com t = some (input
      (y.kind.pre.map Fields.word ++ cut (y.kind.words 0 st.msg) y.kind.cls.before.length y.kind.coms)) →
    (Hashed (game ys d) D (.first st) fun x =>
      if (game ys d).isCom st x then some (call.word t x) else none) ∧
    IsC0 (InnerGame.wordOfCell (foldReader ys)) ((headAt y.kind st).on [] (rows t))
      ((InnerGame.reading (innerReader ys d) (foldReader ys)).rows st (fun x => {call.word t x}) 0)

noncomputable def playAt (com : Words Nw) (z : Scheme.Bundle) (c : ℕ) (ce : Trapdoor) (y : Shown.System β)
    (pl : Placement) (call : Call index) (rows : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ)
    (leaf fold : Oracle.Chain sorts) : Play β where
  call := call
  y := y
  shard j := (z.nm j).1.t
  bm j := inK (bitWords (z.nm j).1.bm y.kind.bms)
  msgList j := texts (z.nm j).2
  dg j i := Fields.word (F.dig (saltOf com) (MessageClaim.code (z.nm j).2) i).val
  root i := Fields.word (com.at (1 + i)).val
  u := limbs.U
  σ := asg (Scheme.sysOf F z.cls []) pl z.W
  c := c
  inner := leaf
  fold := fold
  rows := rows (z.nm c).1.t
  reg := ⟨0, fun _ => [], [], 0, 0⟩
  trapdoor := ⟨none, 0, 0⟩
  keys := shard F keys ms (z.nm c).1.t
  trap := (shape z.cls).onShard ce (z.nm c).1.t

def OkStmt : Prop :=
  ∀ name file P, Passed file P → Set.InjOn name {b | b ∈ bytes} →
    Tested (systems name file) doms ∧ ∀ b ∈ bytes, ∃ y ∈ system name file b,
      y ∈ systems name file ∧ y.whole.2 = All.recording ops Q.limb b

def HostsStmt : Prop :=
  ∀ (Nw : ℕ) (F₀ : Scheme.Fixed Nw) file P (sol : Solver) (b : Cls), Passed file P →
    table.lookup b.val ≠ none → ∃ y ∈ system (names F₀) file b.val,
      Hosts (fixed F₀ file P sol) b y (recorded (y.whole.2.map emb)) (placement (P b.val) y.whole.2)

end Aggregate.Iop.Mod.Fidelity.Last
