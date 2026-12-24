import Aggregate.Circuit.Statement.Fidelity.Calls
import Aggregate.Circuit.Statement.Fidelity.ListMeaning
import Refine.Aggregate.Statement.Packed.Test
import Refine.Aggregate.Statement.Terms
import Refine.Aggregate.Statement.Values
import Rust.AggregateVerify.Funs.PinsTwoLayer
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fields Aggregate.Iop.Mod.Compiled Refine.Aggregate aggregate_verify aggregate_verify.outer.params aggregate_verify.pins aggregate_verify.pins.two_layer aggregate_verify.systems aggregate_verify.table

/-! # Constraint systems, as the crate stores and decodes them

The crate holds, for each of twelve system bytes, some numbers, a key and three byte strings: a prefix with the shape of
the proof, a packed list of the system's matrices, and the pieces (counts and digests of the matrix words). Loading hashes the prefix and the pieces to test the
key, and decodes the packed list into lists of terms. -/

namespace Aggregate.Reader
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms (lanePt freePt)

/-- A list of terms, read as numbers and field elements. -/
noncomputable def _root_.Refine.Aggregate.absTerms (t : terms.Terms 4#usize) : Terms.TermList E4 where
  MU := t.mu_max.val
  M := t.m_max.val
  lty := t.lty.val
  types := t.types.val.map fun d => (d.mu.val, d.m.val, d.rb.val)
  tpls := t.templates.val.map fun p =>
    ⟨p.rb.val, p.entries.val.map fun x => (x.1.val, x.2.1.val, x.2.2.1.val, toE4 x.2.2.2)⟩
  terms := t.terms.val.map fun x => ⟨x.ty.val, x.tpl.val,
    ⟨x.run.r0.val, x.run.sr.val, x.run.c0.val, x.run.sc.val, x.run.len.val⟩, toE4 x.coef⟩
/-- The list is well formed and has these dimensions. -/
def _root_.Refine.Aggregate.Formed (t : terms.Terms 4#usize) (MU M lty : ℕ) : Prop :=
  (absTerms t).Formed ∧ t.mu_max.val = MU ∧ t.m_max.val = M ∧ t.lty.val = lty
/-- The sum that the list stands for at a point. -/
noncomputable def _root_.Refine.Aggregate.value (t : terms.Terms 4#usize) (P : ℕ → E4) : E4 := (absTerms t).value P

def _root_.Refine.Aggregate.StackOk (S : Sys K E2 E4) (st : layout.Stack) : Prop :=
  st.mu_max.val = S.MU ∧ st.m_max.val = S.M ∧ st.lty.val = S.lty
/-- The point names type 0. -/
def _root_.Refine.Aggregate.TypeZero (S : Sys K E2 E4) (P : ℕ → E4) : Prop := ∀ i < S.lty, P (S.MU + S.M + 2 + i) = 0
/-- The list for the system's own matrices gives their extension at each point of type 0. -/
def _root_.Refine.Aggregate.OwnOk (S : Sys K E2 E4) (o : own.Own) : Prop :=
  Formed o.list S.MU S.M S.lty ∧ match o.lanes with
    | none => ∀ P, TypeZero S P → _root_.Refine.Aggregate.value o.list P = S.tab P
    | some (b, t) => 6 + b.val ≤ S.MU ∧ 5 + b.val ≤ S.M ∧ Formed t (S.MU - b.val) (S.M - b.val) (2 * b.val) ∧
        ∀ P, TypeZero S P → _root_.Refine.Aggregate.value t (lanePt S.MU S.M b.val P) = S.tab P
/-- The list for the accumulated claim gives the extension at each point that holds the fixed coordinates. -/
def _root_.Refine.Aggregate.AccumulatorOk (S : Sys K E2 E4) (cols : ℕ) (a : accumulator.Accumulator) : Prop :=
  StackOk S a.stack ∧ a.cols.val = cols ∧ cols ≤ S.MU ∧ 18 ≤ S.M ∧ S.lty = 4 ∧ Formed a.terms cols 18 3 ∧
    ∀ P : ℕ → E4, Held (zOf S.MU S.M cols) (fun k => P k) →
      _root_.Refine.Aggregate.value a.terms (freePt S.MU S.M cols P) = S.tab P

def _root_.Refine.Aggregate.absLayout (l : base.Layout) : Layout :=
  ⟨l.mu.val, l.lu.val, l.nn.val, l.nb.val, l.na.val, l.mi.val, l.sl.val, l.cut.val⟩
/-- Level i of the commitment scheme. -/
def _root_.Refine.Aggregate.LevelOk (cols : ℕ) (kd : Kind) (i : ℕ) (l : Level) (lv : Lv) : Prop :=
  l.k.val = lv.k ∧ l.n.val = lastVars kd.mu (kd.levels.take (i + 1)) ∧ l.depth.val = depthAt kd i ∧
    l.words.val = wordsAt cols kd i ∧ l.gq.val = lv.gq ∧ l.t.val = lv.t

/-- Rust's bytes as those of the decoder that Lean can run. -/
def _root_.Refine.Aggregate.u8s (l : List U8) : List UInt8 := l.map fun x => UInt8.ofNat x.val

namespace Mod
open Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.KeyLists (Dig7)

/-- The words of the payload of system b. -/
def _root_.Refine.Aggregate.size (b : Cls) : ℕ := innerCount b * ((shape b).lc - (shape b).ln + 2 ^ (shape b).ln / 64 + 7)
/-- The shape of the proof is that of system b. -/
def _root_.Refine.Aggregate.ParamsOk (b : Cls) (payload : ℕ) (k : Params) : Prop :=
  ∃ kd ∈ Mod.Compiled.kindOf Mod.Compiled.own b, k.ix.val = 0 ∧ absLayout k.lay = (Mod.Compiled.pinOf Mod.Compiled.own b).ly ∧
    k.gm.val = kd.gm ∧ k.levels.val.length = kd.levels.length ∧
    (∀ i, ∀ l ∈ k.levels.val[i]?, ∀ lv ∈ kd.levels[i]?, LevelOk (Mod.Compiled.pinOf Mod.Compiled.own b).cols kd i l lv) ∧
    k.acc_vars.val = nv b ∧ k.payload.val = payload ∧ k.nonce_bits.val = nonceBits (Mod.Compiled.pinOf Mod.Compiled.own b).ly kd

variable (F : Fixed Nw)

/-- The decoded system is system b with the matrices of F. -/
def _root_.Refine.Aggregate.SysOk (b : Cls) (sys : system.System 4#usize) (kind : ℕ) : Prop :=
  let S := Mod.Scheme.sysOf F b []
  StackOk S sys.stack ∧ (∃ k ∈ sys.params.val[kind]?, ParamsOk b (size b) k) ∧
    (∃ o ∈ sys.own, OwnOk S o.val) ∧ ∃ a ∈ sys.accumulator, AccumulatorOk S (cz b) a.val

/-- The stored numbers are those of the row x of the model's table, and the key is that of F. -/
def _root_.Refine.Aggregate.PinOk (x : ℕ × ℕ × ℕ × ℕ) (p : SystemPin) : Prop :=
  p.class.val = x.1 ∧ p.pin.version.val = 0x7d ∧ p.pin.lc.val = x.2.1 ∧ p.pin.ln.val = x.2.2.1 ∧
    p.pin.label.val = 0x7d + 2 ^ 8 * x.2.1 + 2 ^ 16 * x.2.2.1 + 2 ^ 24 + 2 ^ 48 * x.1 ∧
    wds p.pin.key.val = List.ofFn (F.key (byte p.class)) ∧
    maxWords.lookup x.1 = some p.pin.max_words.val

/-- The value s holds the twelve rows, and just the systems in ready are decoded, each rightly. -/
def _root_.Refine.Aggregate.SystemsOk (ready : Cls → Prop) {S : Type} (inst : Source S) (s : S) : Prop :=
  ∃ pins, inst.pins s = .ok pins ∧ List.Forall₂ (PinOk F) table pins.val ∧
    ∀ i : Usize, ∀ p ∈ pins.val[i.val]?, ∃ r, inst.ready s i = .ok r ∧ (r.isSome ↔ ready (byte p.class)) ∧
      ∀ t ∈ r, ∃ kind, t.2.val.head? = some (some kind) ∧ SysOk F (byte p.class) t.1 kind.val

/-- The prefix starts with the model's numbers, and the packed bytes decode to the list that file holds in plain form. -/
def _root_.Refine.Aggregate.Unpacks [X : aggregate_verify.Ext] (file : ℕ → List UInt8) (p : SystemPin) : Prop :=
  Packed.packedTest p.class.val (u8s (X.files p.pin.files).1.val)
    (u8s (X.files p.pin.files).2.1.val) (file p.class.val) = true

open Aggregate.Iop.Fidelity in
/-- The digest of a list of messages, under the hash that the circuit evaluates. -/
noncomputable def _root_.Refine.Aggregate.messageDigest (s : List Word) (code : List MessageClaim.W) : Dig7 := fun i =>
  KeyLists.wd (Ran.num ((Built.hashed limbs (fun j => Fields.word (s.getD j 0).val) 1 PinsTie.doms.msgList
    (code.map fun w => Fields.word w.toNat)).getD i 0))

/-- **The premise on the crate's files.** The fixed parts F have the crate's keys, the matrices of the plain lists and
the circuit's hash. A script proves Unpacks on the shipped files (Packed.Dumped). -/
structure _root_.Refine.Aggregate.Stored [aggregate_verify.Ext] (file : ℕ → List UInt8) : Prop where
  keys : ∀ p ∈ TWO_LAYER.val, wds p.pin.key.val = List.ofFn (F.key (byte p.class))
  packed : ∀ p ∈ TWO_LAYER.val, Unpacks file p
  matrices : ∀ b L, Tie.read (file b.val) = some L → F.Ms b = Tie.mats L
  digest : F.dig = messageDigest

end Mod
end Aggregate.Reader
