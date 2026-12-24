import Refine.Mqom.Spec.Rounds
/-! # Sharing in the MPC, and the coordinator's interpolation -/
namespace Refine.Mqom
open Faest hiding Params PK
open Selection.Protocol hiding K Rule
open Aeneas Aeneas.Std Result Selection Selection.Mqom TfCore mqom_threshold
variable {P : Params} {seeded : Bool} [DecidableEq (PK P)] {n t : Nat} {corrupt : List (Fin n)}

/-- `c` lists the padded shares of `x`, as `maskedShares` does, for the coins that make those of the first `t - 1` signers zero.
These are left out. That such coins are as safe as uniform ones is argued in the paper (change (d) of `prop:keycheck`). -/
def Dealt {m : Nat} (sid : Sid (protocol P seeded n t corrupt)) (rows : List Nat) (x : Vector K m)
    (pad : Fin n → Vector K m) (c : List K) : Prop :=
  ∃ r, let padded i := pick rows (plus ((protocol P seeded n t corrupt).shareOf x r i) (pad i))
  (∀ i ∈ sid.signers.take (t - 1), padded i = rows.map fun _ => 0) ∧ c = (sid.signers.drop (t - 1)).flatMap padded

/-- The shares come from the listed parties and hold the values `y`. -/
def SharesOf (shares : Slice sharing.Share) (l : List (Fin n)) (y : Fin n → List K) : Prop :=
  shares.val.map (fun x => (x.party.val, x.values.val)) = l.map fun i => (i.val, y i)

/-- The secret and the first `t - 1` pads fix the polynomial, so the output is linear in `x` and the pads. -/
def Deals : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt id s (sid : Sid (protocol P seeded n t corrupt)),
  SidOf id s sid → ∃ w, s.weights = ok w ∧
  ∀ m (rows : List Nat) (x : Vector K m) pad (values : Slice (alloc.vec.Vec K)), rows.length ≤ 2 ^ 16 →
  values.val.map (·.val) = pick rows x :: sid.signers.map (pick rows <| pad ·) →
  ∃ c, s.corrections w.deref values = ok c ∧ Dealt sid rows x pad c.val

/-- From the answers of a quorum, in any order, with masks that both ends of a pair share. -/
def Tickets : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt D,
  let G := protocol P seeded n t corrupt
  ∀ k (s : presign.Presignature) (sid : Sid G) tk (c : Fin n → Coins G) Q (msg : Slice U8) Y (M : Fin n → Fin n → G.Word) shares l,
  Set P k.params → SidOf s.sid s.sharing sid → Dealt sid (ticketRows sid.signers) tk (c · |>.s) s.shared_ticket.val →
  G.isQuorum sid Q → Gives D ((scheme P).others (bound (pkOf P k) (bits msg.val))) Y → (∀ i j, M i j = M j i) →
  l.Perm (G.members Q) →
  SharesOf shares l (fun i => wordOf sid.signers (G.answer (c i) i Q Y (((G.members Q).filter (· ≠ i)).map (M i)))) →
  ∃ out, coordinator.Presignature.tickets s k msg shares = ok (.Ok out) ∧ out.val.map (fun x => (x.a.val, x.mac)) =
    sid.signers.map fun j : Fin n => (pick (List.range 4) (G.eval tk Y), (G.eval tk Y).getD (4 + j.val) 0)

/-- From the answers of `t` or more signers, the signature of `Fin` on the output of `Pre`. -/
def Combines : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt D,
  let G := protocol P seeded n t corrupt
  ∀ k (s : presign.Presignature) (sid : Sid G) w seed salt roots (p : (scheme P).Presig) pad (msg : Slice U8) μ R ch
    (ticket : sign.Ticket) shares (l : List (Fin n)),
  Set P k.params → SidOf s.sid s.sharing sid → Gives D ((scheme P).others (publicKey w seed)) (pkOf P k) →
  Gives D ((scheme P).others (preFrom (pkOf P k) w salt roots)) p → PublicOf s.public p.1 →
  Dealt sid (tableRows P) p.2.2 pad s.shared_table.val → ticket.a.val = p.2.1.toList →
  Gives D (digest P (bits msg.val)) μ → Gives D ((scheme P).challenge p.1 p.2.1 μ) (R, ch) →
  l.Nodup → t ≤ l.length → (∀ i ∈ l, i ∈ sid.signers) → SharesOf shares l (fun i => (scheme P).phi ch (pad i)) →
  ∃ o σ, coordinator.Presignature.combine s k msg ticket shares = ok o ∧ Gives D ((scheme P).fin p μ) σ ∧
  (value o).map (bits ·.val) = σ.map Signature.bits

def EncodesPresignature : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt k (s : presign.Presignature)
    (sid : Sid (protocol P seeded n t corrupt)) (pub : Pub P),
  SidOf s.sid s.sharing sid → 2 ≤ t → PublicOf s.public pub → s.public.params = k.params →
  let corrected := sid.signers.length + 1 - t
  s.shared_ticket.length = corrected * (4 + 3 * sid.signers.length) → s.shared_table.length = corrected * P.entries →
  ∃ b, s.to_bytes = ok b ∧ presign.Presignature.from_bytes k b.deref = ok (.Ok s)

/-- There are `t` or more shares, each from a different signer. -/
def Quorate (s : sharing.Sharing) (shares : Slice sharing.Share) : Prop := s.threshold.val ≤ shares.length ∧
  (List.range 32).countP (fun j => s.holders.val.testBit j && j ∈ shares.val.map (·.party.val)) = shares.length

/-- Any bytes are read or refused. The calls then return on any answers, accept only those of a quorum, and give only
signatures that verify. -/
def ReadsPresignature : Prop := ∀ P k (b : Slice U8), Set P k.params →
  ∃ o, presign.Presignature.from_bytes k b = ok o ∧ ∀ s, o = .Ok s → ∀ msg ticket shares,
  (∃ out, coordinator.Presignature.tickets s k msg shares = ok out ∧ ∀ v, out = .Ok v → Quorate s.sharing shares) ∧
  ∃ out, coordinator.Presignature.combine s k msg ticket shares = ok out ∧
    ∀ σ, out = .Ok σ → Quorate s.sharing shares ∧ k.verify msg σ.deref = ok true

/-! ## Key shares -/

def SharesKey : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt,
  let G := protocol P seeded n t corrupt
  ∀ (x : Vector K 4) (r : Vector (Vector K 4) (t - 1)) (i : Fin n) (secrets coins : Slice K) (me : U8),
  secrets.val = x.toList → coins.val = r.toList.flatMap (·.toList) → me.val = i →
  ∃ y, key.shares secrets coins me = ok y ∧ y.val = (G.shareOf x r i).toList

/-- A term of `interpolate`. -/
def Weighs : Prop := ∀ P seeded [DecidableEq (PK P)] n t corrupt,
  let G := protocol P seeded n t corrupt
  ∀ (k : key.KeyShare) q Q (i : Fin n), SetOf q Q → k.me.val = i →
  ∃ y, k.summands q = ok y ∧ y.val = k.secrets.val.map (G.weight (G.members Q) i * ·)

end Refine.Mqom
