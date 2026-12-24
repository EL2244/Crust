import Refine.GyreHelpedBatch.Proof.IsPlan
import Refine.GyreHelpedBatch.Proof.EngineWire
import Refine.GyreHelpedBatch.Proof.Sigmas
import Refine.GyreHelpedBatch.Main.Pack
import Refine.GyreHelpedBatch.Main.Engine
import Refine.GyreHelpedBatch.Main.Levels
import Refine.GyreHelpedBatch.Main.Links
/-! # What a party keeps through key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable (O : Oracles) (w : Member) (y : Party w.c) (x : keygen.Party)
/-- The fields that no step changes. -/
structure Unmoved : Prop where
  shape : Committee.of x.committee = w.c
  geo : IsGeometry x.geo w.c.geo
  me : x.me.val = w.me
  task : bytes x.task.val = w.task
  run : bytes x.run.val = w.run O
/-- The pair keys are live, and with `Linked` the run keys too. -/
def Lasts : Prop := ∃ l, x.links = some l ∧ Strings l.lasting.val ((List.range w.c.parties).map y.lasting)
def Linked : Prop := ∃ l, x.links = some l ∧ IsLinks w.c.parties l (y.lasting, y.runKey)
def Drawn : Prop := Holds x.values.val ((List.range (w.c.count w.me)).map (w.values O))
/-- Helper `j`'s points of party `p`'s dealing. -/
def takenOf (j : Fin w.c.M) (p : ℕ) : List Fq := inTurn w.c.l (w.c.count p) fun c f =>
  Deal.formTaken [w.c.l] (w.c.seeds p) (w.c.helper p) (w.values O) (fun a => y.stream O w p a) j (y.got p) c f
def Dealt (j : Fin w.c.M) : Prop := Rows x.dealt.val ((List.range w.c.parties).map (takenOf O w y j))
/-- The crate's helper of a batch follows the specification's from here on. -/
def Sim {g : Geometry} {P α : Type} [X : Streams] (I : shows.Program P) (Y : P → α → Prop) (geo : pack.Geometry) (p : Part g α)
    (h : engine.Helper P) (z : Helper g) : Prop := ∃ R : engine.Helper P → Helper g → Prop, R h z ∧
  ∀ h z, R h z → Tells O p z I Y h ∧ ∀ b : Slice U8, Small b.val →
    h.round I geo b ⦃ r h' => Gives Sent r (z.round O p (bytes b.val)).1 ∧ R h' (z.round O p (bytes b.val)).2 ⦄
/-- The keys that the party holds. -/
structure Keys : Prop where
  key : Out True (IsPublic · (y.setting w)) x.public
  holder : Out (w.c.IsHolder w.me) (fun k => ∃ i : Fin w.c.N, w.c.holder i = w.me ∧ IsHolderKey k (y.holderKey O w i)) x.holder_key
  helper : Out (w.me < w.c.M) (fun k => ∃ j : Fin w.c.M, j.val = w.me ∧ IsHelperKey k (y.helperKey O w j)) x.helper_key
/-- Before the keys are made. -/
structure Keyless : Prop where
  steady : Unmoved O w x
  drawn : Drawn O w x
  dg : bytes x.dg.val = y.dg
  holder : x.holder_key = none
  helper : x.helper_key = none
/-- While the links are made. -/
structure Joining : Prop extends Keyless O w y x where
  seed : bytes x.seed.val = w.seed
  view : y.view = []
  link : ∃ l, x.linking = some l ∧ IsLinking l y.link ∧ y.link.n = w.c.parties
/-- A helper that has taken all dealings. -/
structure Helping (j : Fin w.c.M) : Prop extends Keyless O w y x where
  me : j.val = w.me
  linked : Linked w y x
  dealt : Dealt O w y x j
/-- The name and the seed of batch 2 wait for it. -/
def batchTask (what : String) : Bytes := ofFn (O.short (label "keygen-batch") [w.run O, what.toList.map fun x => .ofNat 256 x.toNat])
def batchSeed (what : String) : Bytes := ofFn (O.short (label "nonce-seed") [w.seed, batchTask O w what])
def Awaits : Prop := bytes x.products_task.val = batchTask O w "products" ∧ bytes x.products_nonce.val = batchSeed O w "products"
/-- Where a helper stands between the batches. -/
def Between (j : Fin w.c.M) (o : Key.Out1 Fq) : keygen.Step → Prop
  | .Coin => y.seals w = 0 ∧ StandsAt O w j y (tailC w j o (y.forms O w j)) ∧ Holds x.opened.val (ofFn o.coins)
  | .CoinEcho => y.seals w = 0 ∧ ∃ δ, (StandsAt O w j y fun τ => .echo (tailF w j o (y.forms O w j) τ δ)) ∧ IsCoin x.form_coin δ ∧
      x.sealed.val = []
  | .Form => y.seals w = 0 ∧ ∃ δ, (StandsAt O w j y fun τ => tailF w j o (y.forms O w j) τ δ) ∧
      Holds x.opened.val (ofFn ((y.forms O w j).shareComb δ) ++ ofFn ((y.forms O w j).levelComb w.c.l δ))
  | .Rho => y.seals w = 0 ∧ StandsAt O w j y (tailR w j o (y.forms O w j)) ∧ Holds x.sealed.val (ofFn o.rho)
  | .Vector => y.seals w = 1 ∧ (StandsAt O w j y fun τ => tailT w j o (y.forms O w j) τ y.rho) ∧
      Holds x.sealed.val (ofFn (Gyre.Circuit.matAct ((expand y.rho).getD 0) o.s1 + o.s2)) ∧ bytes x.rho.val = ofFn y.rho ∧
      expand y.rho ≠ none
  | _ => False
/-- The relation between the crate's party and the specification's. -/
def Rel [X : Streams] : Prop := match y.phase with
  | .start => x.step = .Start ∧ Joining O w y x
  | .keys => x.step = .Keys ∧ Joining O w y x
  | .ciphers => x.step = .Ciphers ∧ Joining O w y x
  | .deals => x.step = .Deals ∧ Keyless O w y x ∧ bytes x.seed.val = w.seed ∧ y.view = [] ∧ Linked w y x ∧
      x.dealt.val.length = w.c.parties ∧ ∃ j : Fin w.c.M, j.val = w.me ∧ Holds x.dealt.val[w.me]!.val (takenOf O w y j w.me)
  | .circuit => x.step = .Circuit ∧ y.view = [] ∧ ∃ j h, Helping O w y x j ∧ Awaits O w x ∧ x.circuit = some h ∧
      Sim O keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram Drew x.geo (y.first O w j) h y.one
  | .middle => ∃ j o, Helping O w y x j ∧ Awaits O w x ∧ y.drawn O w j = some o ∧ Holds x.s.val (ofFn o.s1 ++ ofFn o.s2) ∧
      Holds x.rho_points.val (ofFn o.rho) ∧ Between O w y x j o x.step
  | .products => x.step = .Products ∧ ∃ j o p h, Helping O w y x j ∧ y.drawn O w j = some o ∧ Holds x.s.val (ofFn o.s1 ++ ofFn o.s2) ∧
      bytes x.rho.val = ofFn y.rho ∧ Holds x.t.val (ofFn y.t) ∧ expand y.rho ≠ none ∧ x.public = some p ∧
      bytes p.pk.val = (PK.of (y.rho, (expand y.rho).getD 0) y.t).encode ∧ x.products = some h ∧
      Sim O keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram (fun p x => p.sigmas ⦃ s => BySlot s.val x ⦄) x.geo (y.second O w j) h y.two
  | .final => x.step = .Final ∧ Unmoved O w x ∧ if w.me < w.c.M then Lasts w y x ∧ bytes x.kid.val = ofFn y.kid ∧ Keys O w y x
      else Linked w y x ∧ Drawn O w x ∧ x.helper_key = none
  | .done => x.step = .Done ∧ Keys O w y x
  | .failed => x.step = .Failed
/-- A step gives the specification's reply and state, or its refusal. -/
def Steps [X : Streams] (out : Except Abort (Bytes × Party w.c)) (r : core.result.Result (alloc.vec.Vec U8) Abort) (x' : keygen.Party) : Prop :=
  Gives (fun v z => Sent v z.1 ∧ Rel O w z.2 x') r out

variable {O w y x}
theorem Unmoved.sizes (h : Unmoved O w x) : x.committee.holders.val = w.c.N ∧ x.committee.threshold.val = w.c.T ∧
    x.committee.helpers.val = w.c.M ∧ x.committee.corrupt.val = w.c.h ∧ x.committee.lanes.val = w.c.k ∧ x.committee.level.val = w.c.l ∧
    x.committee.shared = w.c.shared := by
  rw [← h.shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Linked.lasts (h : Linked w y x) : Lasts w y x := let ⟨l, a, b⟩ := h; ⟨l, a, b.1⟩
theorem Member.bounds (w : Member) : 1 ≤ w.c.T ∧ w.c.T ≤ w.c.N ∧ w.c.N ≤ 1024 ∧ 2 ≤ w.c.M ∧ w.c.M ≤ 128 ∧ w.c.h < w.c.M ∧ 1 ≤ w.c.l ∧
    w.c.l ≤ w.c.M ∧ w.c.M ≤ w.c.parties ∧ w.c.parties ≤ 1152 ∧ w.me < w.c.parties ∧ (∀ i < w.c.N, w.c.holder i < w.c.parties) ∧
    (w.c.shared → w.c.M = w.c.N) := by
  obtain ⟨a, b, c, d⟩ := w.valid
  have m := w.mem
  unfold Committee.holder
  unfold Committee.parties at *
  cases e : w.c.shared <;> simp only [e, Bool.false_eq_true, if_false, if_true, forall_const, false_implies] at * <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_⟩ <;> first | omega | trivial
end Refine.GyreHelpedBatch
