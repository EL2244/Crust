import OutsideTables.Statement.Engine.Translator
import OutsideTables.Statement.Wire.Honest
import OutsideTables.Witness.Engine.Passes
import MoulinCores.Witness.Engine.Honest.Meet
import MoulinCores.Witness.Engine.Runs.Post

/-! # An honest coordinator around the engine

No helper is corrupt. The helpers run one batch on the engine. Then the signers join its request, the helpers hand off from their own points and enrol the set, and
the coordinator of `Statement/Wire/Honest` serves two lists, on the items under the name of the batch. -/
noncomputable section
namespace OutsideTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Result committed KeyTest)
open MoulinCores.Run.Honest (drive host)
open MoulinCores.Run (Post.post)
open Moulin (Digits)

/-! ## The steps after the batch, on the items under the name `b` -/
section After
variable {p : Profile} {R : Rings p} (b : Name) (Cs : Finset p.Holder) (v : Choices p)
def firstAt (w : ℕ → Digits) (s : Sealed p) (msg : Bytes) : Listing p :=
  ⟨v.signers, msg, nameOf b 0, s.2 0, (List.range v.stock).map fun i => ⟨nameOf b i, w i, nameOf b i⟩⟩
def secondAt (w : ℕ → Digits) (s : Sealed p) (x : Result) (msg : Bytes) : Listing p :=
  ⟨v.signers, msg, nameOf b 1, s.2 1, (List.range' (x.position + 1) (v.stock - (x.position + 1))).map fun i =>
    ⟨nameOf b i, w i, nameOf b (if i < x.masked then v.stock + i else i)⟩⟩
/-- `Hands.lists` under the name `b`. -/
def listsAt {Q τ : Type} {A : Q → Type} (h : Hands p Q A τ) (k : Public) (terms : ℕ → List (Vec 6 Fq)) (s : Sealed p) (msg msg' : Bytes) : Prog Q A (Outcome p) := do
  let w (i : ℕ) := committed v.digits k.1.2 0 (terms i)
  let o ← h.serve k (v.helped ∅) (firstAt b v w s msg) v.lead
  let some x := o.result | pure ⟨terms, some o, none⟩
  if x.position + 1 < v.stock then (⟨terms, some o, some ·⟩) <$> h.serve k (v.helped ∅) (secondAt b v w s x msg') v.lead' else pure ⟨terms, some o, none⟩
/-- The request at the signers, hand-offs, enrolment, Take and both lists, as in `Wire.coordinate`. The value `ν` is what is named at the hand-off. -/
def after (k : Public) (ν : Named R) (msg msg' : Bytes) : Wire.Player R (Outcome p) := do
  let _ ← Wire.everyone Cs v.signers fun j => do let _ ← Wire.play (R := R) (.call (.draw j)); Prod.fst <$> Wire.play (R := R) (.call (.join j b))
  let handed : p.Helper → Handed R ← each p.M fun a => (·.getD ⟨0, 0, 0, 0⟩) <$> Wire.play (.hand a b ν)
  let enrolled : p.Helper → Rows R ← each p.M fun a => (·.getD 0) <$> Wire.play (.enrol a v.signers)
  let sealed : Sealed p := (fun i t => (handed (p.keeper (.attempt (nameOf b i)) t)).sealed.1 i t, fun i t => (handed (p.keeper (.coin (nameOf b i)) t)).sealed.2 i t)
  let T : Tally R := ⟨fun _ => {}, {}, handed, enrolled, sealed⟩
  let terms (i : ℕ) := (p.narrow (nameOf b i)).toList.map fun a => (T.gift (nameOf b i) a).2.1
  let _ ← Wire.everyone Cs v.signers fun j => Wire.play (.take j b (fun i => committed v.digits k.1.2 0 (terms i)) sealed (∑ a, (handed a).macs j))
  listsAt b v (T.hands ∅ Cs v) k terms sealed msg msg'
end After

variable {p : Profile} {F : Frame p} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder)
/-! ## Moves behind any ports -/
section Ports
variable {Q Z β τ : Type} {A : Q → Type} {B : Z → Type}
def askOn (β : Type) (B : Z → Type) (x : Bytes ⊕ F.Turn ∅ C' Z) : F.Player ∅ C' Z β B (Two (fun _ => Out) (Turn.Reply β B) x) :=
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := ∅) (C' := C') β B)) x
/-- A move of `Wire/Game` after the batch with the request `o`, which is the first run of each helper. Nothing is named at a hand-off. -/
def lower (β : Type) (B : Z → Type) (o : F.Order) : (x : Bytes ⊕ Move F.R) → F.Player ∅ C' Z β B (Two (fun _ => Out) Move.Reply x)
  | .inl z => askOn β B (.inl z)
  | .inr (.hand a ..) => askOn β B (.inr (.hand a 1 {}))
  | .inr (.call (.join j _)) => (·, none) <$> askOn β B (.inr (.join j o))
  | .inr x => askOn β B (.inr (.late x))
variable (cap : ℕ) (H : Bytes → Out) (g : (z : Wire.Table F.R) → z.Val)
/-- The code with `H` and `g` in place of the oracles beside the engine. -/
def plainOn {α : Type} (m : F.Code Q A α) : Prog Q A α :=
  m.via fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (g z)
/-- One move, with the memory of helpers and signers and the state of a host `h` behind the ports. -/
def stepOn (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) (υ : F.Dg → F.Rounds) :
    (x : Bytes ⊕ F.Turn ∅ C' Z) → F.Home × τ → PMF (Two (fun _ => Out) (Turn.Reply β B) x × F.Home × τ) :=
  under h fun x s => plainOn H g (match x with | .inl z => (·, s) <$> Frame.hashed z | .inr x => turn Cs cap E key υ x s)
/-- The coordinator, from the code for the key and the batch, which gives the key, the request and its name. -/
def coordinator (batch : F.Player ∅ C' Z β B (Option Public × F.Order × F.Dg)) (v : Choices p) (msg msg' : Bytes) : F.Player ∅ C' Z β B (Outcome p) := do
  let (some k, o, rid) ← batch | pure {}
  (after (F.number rid) Cs v k {} msg msg').via (lower β B o)

/-- Behind the ports, the request has this name, and each helper has passed with points of the true values on the streams `t`, through the points `y` of `C⁺`. -/
structure Passed (X : F.Rules ∅ C') (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) (o : F.Order) (rid : F.Dg) (t : F.Streams)
    (y : (F.setting ∅ C').Outs) (u : τ) : Prop where
  name : lawWith h (E.name o) u = .pure (rid, u)
  result : ∃ (hand : (F.setting ∅ C').Hand) (named : _) (out : p.Helper → (F.setting ∅ C').Result), let P := o.program (X.layout o)
    hand.t = t ∧ (∀ l, hand.las (.ring 16) l = (coefficient key l.2 : ℤ)) ∧ ∀ a, lawWith h (E.result a 1) u = .pure (some (out a), u) ∧ ∀ k n,
      ((out a).held k n).map (·.point) = (P.out k n).map fun w =>
        (F.kind k).pts.fill ((F.kind k).slot w.wire.slot) C'.1 (P.wire w.wire none hand (P.run hand (fun _ => ()) named P.depth)) (y k n) a
end Ports

/-! ## The batch -/
variable (X : F.Rules ∅ C')
/-- All known streams are zero but for `side`, the part that serves the link and the check, which holds one arbitrary value. -/
def zero (F : Frame p) (C' : Sets p.Helper p.h) : (F.setting ∅ C').Table := ⟨fun _ _ => (default, 0), fun _ _ => Classical.arbitrary _, 0, 0, 0, 0, 0⟩
/-- The key, the known streams and one batch on the functionality, which ends with the digest `d`. -/
def prepare (x : OutsideTables.Order p) (d : F.Dg) : F.RunPlayer ∅ C' (Option Public × F.Order × F.Dg) := do
  let ask := askOn (F := F) (C' := C') ℕ (Adv.Ans (F.setting ∅ C'))
  let k ← ask (.inr (.key (fun _ _ => {}) fun _ => 0))
  ask (.inr (.fix (zero F C')))
  let M := (univ : Finset p.Helper).toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD d)) <$> ask (.inr (.draw j))) fun _ => d
  let o : F.Order := ⟨x, salt⟩
  let rid ← M.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inr (.start j (.inl o)))) d
  let _ ← (drive (o.program (X.layout o)) (fun _ _ => 0) rid 1 d).via fun z => ask (.inr (.engine z))
  pure (k, o, rid)
/-- The first state of the functionality, with the hidden streams `t`. -/
def start (t : F.Dg → F.Sources × F.Values) : (F.setting ∅ C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩
variable (write : ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Helper) (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)
def mail (x : Bytes ⊕ F.Turn ∅ C' (F.Mail ∅ C')) := askOn (p.Helper → F.Mac) (fun z : F.Mail ∅ C' => Setting.Call.Ans _ z.call) x
/-- The calls of a batch, as moves of the game. -/
def toMail : (z : (F.setting ∅ C').Call) → F.MailPlayer ∅ C' (Setting.Call.Ans _ z)
  | .hash z => mail (.inr (.engine (.hash z))) | .join j n y _ => mail (.inr (.engine (.join j n y)))
  | .reply j n e _ => mail (.inr (.engine (.reply j n e))) | .verdict j n y => mail (.inr (.engine (.verdict j n y)))
  | .fix _ | .store .. | .aside .. => pure () | .draw _ | .start .. | .result .. | .peek .. => pure none
/-- The key, the known streams and one batch on the messages of the engine. The coordinator adds the MACs of Join, the messages of each round and those of Verdict,
and keeps the chain of digests by calls of the engine's hash. -/
def prepareMail (x : OutsideTables.Order p) (d : F.Dg) : F.MailPlayer ∅ C' (Option Public × F.Order × F.Dg) := do
  let k ← mail (.inr (.key (fun _ _ => {}) fun _ => 0))
  mail (.inr (.fix (zero F C')))
  let M := (univ : Finset p.Helper).toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD d)) <$> mail (.inr (.draw j))) fun _ => d
  let b ← M.foldlM (fun t j => (fun a : Option (F.Dg × (p.Helper → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
    mail (.inr (.start j (.inl ⟨x, salt⟩)))) (d, 0)
  let u := Witness.plan X ⟨x, fun _ => d⟩ 0 0 (zero F C') write lead back
  let _ ← (Post.post u.prog u.gather write 1 () b.1 b.2).via toMail
  pure (k, ⟨x, salt⟩, b.1)

end OutsideTables.Run.Honest
