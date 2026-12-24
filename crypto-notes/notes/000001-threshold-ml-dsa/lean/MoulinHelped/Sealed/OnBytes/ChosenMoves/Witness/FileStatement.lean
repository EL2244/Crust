import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Statement
/-! # Helped Moulin: a run on bytes that signs a key file in four rounds

The network of `Witness/Signing/Statement` takes three honest machines through key generation at 2 of 3 and a plain batch for two signers and a helper. The machines approve 255 and the hash of the report on their sharing.
The signers answer the bid for the key file and three replies, and their bytes with the helper's term give a valid signature on the approved string. The controls say that a bid on a report that is not that of the batch is refused at each table, and so is each bid at a helper and at a signer with no approval.

Limits. They are those of that file: one path, no corrupt machine, no resharing, and a key, tags and MAC keys that are 0. H is constant, so the signature is valid on each string, and Hash gives 0 on each report and committee. The old name is
empty, no last reply of key generation comes before the approval, and no machine reads the file. The helper approves too, and refuses the bid. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types)
open Moulin.Proof.Box (Ora X)

/-- The report on the sharing with this name and key, in the committee with the hash cx. -/
def reportOn (cx name : Bytes) (key : KeyInfo) (version old : Bytes) : Bytes :=
  encode [cx, name, List.ofFn key.rho, MoulinHelped.pack [(true, 1536)] (ofQ (Moulin.Engine.nth key.t)), version, old]
/-- Each machine keeps the sharing of the report, each signer answers the bid for the file under the identifier of the batch, and the phase gives a valid signature on the approved string. -/
def FileSigns : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : _) (key : KeyInfo) (report : Bytes) (rid : Dig) (σ : Sig), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  G.members key.committee = univ ∧ G.n = 3 ∧ G.threshold key.committee = 2 ∧ Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧
  ∀ m, ∃ y ∈ (fixed (tableAt g f e m) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => telling K l)).support,
    let c := RealKem.plain (asRead y.2); let t : Task G := .batch univ key ⟨4, 0, 0, {1, 2}⟩; let msg : Bytes := 255 :: List.ofFn (f (hashIn "holds" [report]))
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧ Excused c.log key msg ∧
    (∀ i, ∃ name about, (name, key, about) ∈ (y.2.state i).2.2 ∧ report = reportOn (List.ofFn (f (hashIn "cohort" [about]))) name key (text "moulin-h-1") []) ∧
    (∀ i ∈ t.signers, ∃ said, .step i 0 (.inr (.file 1 0 report [0])) said [] ∈ y.2.log.events ∧ said.mark = some (t, rid, 19)) ∧
    Yields g c.log t key msg rid σ ∧ fixed g (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True
/-- At all answers, the order that a bid for a file gives is refused, with no word and no change, unless the report holds the hash of the committee, the name and the version in the task of the batch, and its key. -/
def FalseRefused : Prop := ∀ (G : Setup) (W : Wire G) (i : Party G) (d : Desk G) (p k : ℕ) (numbers msg report : Bytes) (a : (x : Wish G) → x.Ans), Brief [encode [numbers, msg, report]] →
  (∀ x ∈ d.procs p, ∀ key ∈ keyIn x.proc.t, ∀ old, report ≠ reportOn (x.proc.parts.getD 3 []) (x.proc.parts.getD 5 []) key (x.proc.parts.getD 0 []) old) →
  Hop.eval a (d.step i W (.inr (.feed p (.sign k (encode [numbers, msg, report]))))) = ({}, d)
/-- At all answers, a helper refuses the request for a key file, approved or not, and a signer refuses it unless this string is approved with these attempts. -/
def Unapproved : Prop := ∀ (G : Setup) (W : Wire G) (i : Party G) (d : Desk G) (p k : ℕ) (numbers msg report : Bytes) (a : (x : Wish G) → x.Ans), Brief [encode [numbers, msg, report]] →
  ((∀ x ∈ d.procs p, i ∉ x.proc.t.signers) ∨ ∀ r ∈ d.armed, r.msg ≠ msg ∨ r.aux ≠ .attempts (numbers.map (·.val))) →
  Hop.eval a (d.step i W (.inr (.feed p (.sign k (encode [numbers, msg, report]))))) = ({}, d)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
