import Refine.RimeWider.Statement.Bodies
/-! # Witnesses: runs of the calls that a host makes to their ends

The runs are at toy functions under which the matrix, pieces, noises, nonces, pads, masks and weights are all zero and each identity
signature verifies. Sessions run on dealt keys at 7 of 10 and at 3 of 10, and key generation at 7 of 10. No witness has a key other
than zero, a drawn family, the Load for measurements or a session on a generated key. -/
noncomputable section
namespace Refine.RimeWider
open Aeneas Aeneas.Std Result rime_wider
open Aeneas.Std.alloc.vec (Vec)

/-- Party x gives the four replies r to the request ask of Commit and to the three requests q. -/
def Answers [rime_wider.Ext] (x : party.Signer) (fresh : Array U8 48#usize) (ctx msg : Slice U8) (ask : Vec U8) (q r : ℕ → Vec U8) :
    Prop := ∃ s₁ s₂ s₃, named.Signer.on_commit x ask.deref fresh = ok (.Ok (s₁, r 0)) ∧
    named.Signer.on_reveal x s₁ (q 0).deref ctx msg = ok (.Ok (.Done (s₂, r 1))) ∧
    named.Signer.on_flag x s₂ (q 1).deref = ok (.Ok (.Done (s₃, r 2))) ∧ named.Signer.on_respond x s₃ (q 2).deref = ok (.Ok (.Done (r 3)))
/-- The coordinator makes the requests ask and q from its name, the set and the replies r, and gives out sig. -/
def Steers [rime_wider.Ext] (g : group.Group) (set : U64) (ctx msg : Slice U8) (ask : Vec U8) (q : ℕ → Vec U8) (r : ℕ → Vec (Vec U8))
    (sig : Vec U8) : Prop :=
  ∃ nm d₁ d₂ d₃ d₄ d₅, named.Session.ask g nm = ok ask ∧ named.Session.committed g set nm (r 0).deref = ok (.Ok d₁) ∧
    d₁.reveal g ctx msg = ok (.Ok (q 0), d₂) ∧ d₂.revealed g (r 1).deref = ok (.Ok (q 1), d₃) ∧
    d₃.flagged g (r 2).deref = ok (.Ok (some (q 2)), d₄) ∧ d₄.responded g (r 3).deref = ok (.Ok (some sig), d₅)
/-- Under some outside calls, at a row of the form, a dealer deals a key, the members of a signer set load it, and they and the
coordinator run a session to a signature. -/
def SessionRuns (form : ℕ) : Prop := ∃ (_ : rime_wider.Ext) (φ : Fns), Computes φ ∧
  ∃ x ρ e s record parcels g set ask q r sig ctx msg, IsRow x ρ ∧ ρ.form = form ∧ dealer.deal x e s = ok (.Ok (record, parcels)) ∧
    group.Group.read record.deref = ok (.Ok g) ∧ Steers g set ctx msg ask q r sig ∧ ∀ l < ρ.T, ∃ seed i p fresh,
      i.val = (members (setOf set.val))[l]! ∧ keygen.enrol seed = ok e.val[i.val - 1]! ∧
      party.Signer.load x seed i record.deref e (parcels.val[i.val - 1]!).deref = ok (.Ok p) ∧
      Answers p fresh ctx msg ask q fun k => (r k).val[l]!
/-- Party i sends the entries m on the replies q, and ends with the record and the certificate. -/
def Founds [rime_wider.Ext] (i : U16) (d : Slice U8) (q m : ℕ → Vec U8) (record certificate : Vec U8) : Prop :=
  ∃ (seed : _) (fresh : _) (u : ℕ → keygen.KeyGen) (x : _), keygen.KeyGen.start seed i d fresh = ok (.Ok (u 0, m 0)) ∧
    (∀ k < 7, named.KeyGen.on_reply (u k) (q k).deref = ok (.Ok (.Done (.Send (u (k + 1)) (m (k + 1)))))) ∧
    named.KeyGen.on_reply (u 7) (q 7).deref = ok (.Ok (.Done (.Done x record certificate)))
/-- Under some outside calls, ten parties and the relay make a key, whose record passes CheckRecord. -/
def KeysRun : Prop := ∃ (_ : rime_wider.Ext) (φ : Fns), Computes φ ∧
  ∃ (d : Slice U8) (y : ℕ → keygen.Relay) (q : ℕ → Vec U8) (m : ℕ → Vec (Vec U8)) (record certificate : Vec U8) (g : _),
    keygen.Relay.new d = ok (.Ok (y 0)) ∧ (∀ k < 8, keygen.Relay.impl.round (y k) (m k).deref = ok (.Ok (q k), y (k + 1))) ∧
    keygen.check_record d record.deref certificate.deref = ok (.Ok g) ∧ (m 0).length = 10 ∧
    ∀ l < 10, ∃ i : U16, i.val = l + 1 ∧ Founds i d q (fun k => (m k).val[l]!) record certificate
/-- The laws on outside calls can be met with SHAKE256 for the families, as Bodies and Verifies ask. -/
def Met : Prop := ∃ (_ : rime_wider.Ext) (φ : Fns), Computes φ ∧ φ.shake = Fips204.Keccak.shake256
/-- Control: at each row the key check passes the zero rest and refuses another, on a ramp one within its range. -/
def Decides : Prop := ∀ ρ ∈ nine, KeyCheck ρ 0 ∧ ∃ r, ¬ KeyCheck ρ r ∧ (ρ.form = 1 → Common.size r.1 ≤ 2 ^ 30 ∧ Common.size r.2 ≤ 2 ^ 30)
/-- Control on the step of the relay alone, at any state: at some functions it refuses entries of their lengths for their signatures,
and at some it names a party. -/
def Drops : Prop := (∃ φ, ∃ (t : Relay) (v : List Common.Bytes), t.d.ρ ∈ nine ∧ v.length = t.d.ρ.N ∧ t.seen.round ≤ 8 ∧
    (∀ j ∈ t.d.ρ.parties, v[j - 1]!.length = t.d.ρ.bodyLen φ t.seen.round j + 4627) ∧ t.step φ v = .error .nobody) ∧
  ∃ φ, ∃ (t : Relay) (v : List Common.Bytes) (j : ℕ), t.d.ρ ∈ nine ∧ t.step φ v = .error (.party j)
end Refine.RimeWider
