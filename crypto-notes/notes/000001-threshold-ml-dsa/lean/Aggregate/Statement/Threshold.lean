import Aggregate.Statement
import Common.Threshold.Abort
/-! # An aggregate as a threshold signature

Let a verifier trust a list of stock keys with a threshold, and accept an aggregate on one message from enough members.
This is a threshold signature with no key generation and no interaction: each party signs alone, and anyone aggregates.
A forgery of it holds a pair that an honest key never signed, so it is a forgery of the aggregate. This step loses
nothing if the check reads the trusted list itself, and one extraction term if it reads weights that it is shown. The
aggregate's own bound then loses the count of honest keys.

The result is a proof and no FIPS 204 signature. Keys must sign nothing else that begins as `encode` does. At level 4
the signers are fixed before they sign, so a silent signer forces a new request. `Weighted` holds for each machine,
those of quantum adversaries too. `Unforgeable` is for forms with no registration call and no cap on the
length of messages, and `Statement.ThresholdQuantum` carries it to quantum adversaries. Its adversary gets the digest's
table whole. `Statement.LazyThreshold` has the form with hashed salts, hashed requests and a table that is read by calls. -/
noncomputable section
namespace Aggregate.Silent
open Classical Common Common.Threshold Finset Function Form
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)

/-- The keys that a submission names as signers. -/
def signers (o : F.Sub) : Finset Γ.PK := ((F.asserts o).map Prod.fst).toFinset

/-! ## With weights, in the aggregate's own game -/
/-- The members and weights of the list that the verifier trusts, the weights as the check reads them from what it is
shown, the threshold and the one message. The adversary names the trusted list in its submission. -/
structure Policy where
  (members : F.Sub → Finset Γ.PK) (weight seen : F.Sub → Γ.PK → ℕ) (threshold : F.Sub → ℕ) (message : F.Sub → Bytes)
variable {F U} in
/-- The check accepts signers of enough weight, while the members that are the adversary's, are corrupt or signed the
message weigh less. -/
def Policy.forged (P : Policy F) (M : F.Machine U) : ℝ := chance do
  let keys ← each U fun _ => Γ.keygen
  let r ← play M keys (← sample (unif D.Table)) (← sample (unif F.Salt))
  let o := r.sub
  pure (r.accepted ∧ (∀ e ∈ F.asserts o, e.2 = P.message o) ∧ signers F o ⊆ P.members o ∧
    P.threshold o ≤ ∑ k ∈ signers F o, P.seen o k ∧ ∑ k ∈ P.members o with
      ∀ u, pub keys u = k → u ∈ r.view.corrupt ∨ (u, P.message o) ∈ r.view.signed, P.weight o k < P.threshold o)
/-- **Weighted threshold.** If the check reads the trusted weights themselves, nothing is lost. If the relation binds the
weights that it is shown to the trusted ones, the extraction term stands once more. -/
def Weighted : Prop := ∀ (P : Policy F) (M : F.Machine U), (P.seen = P.weight → P.forged M ≤ advantage M) ∧
  ((∀ T s o w, F.proof.rel (F.stmt T s o) w → P.seen o = P.weight o) → P.forged M ≤ unextracted M + advantage M)

/-- The same with the total that the check counts, from the positions that it is shown. -/
structure Tally where
  (members : F.Sub → Finset Γ.PK) (weight : F.Sub → Γ.PK → ℕ) (counted threshold : F.Sub → ℕ) (message : F.Sub → Bytes)
variable {F U} in
/-- The check accepts one message with a total that meets the threshold, while the willing members weigh less. -/
def Tally.forged (P : Tally F) (M : F.Machine U) : ℝ := chance do
  let keys ← each U fun _ => Γ.keygen
  let r ← play M keys (← sample (unif D.Table)) (← sample (unif F.Salt))
  let o := r.sub
  pure (r.accepted ∧ (∀ e ∈ F.asserts o, e.2 = P.message o) ∧ P.threshold o ≤ P.counted o ∧ ∑ k ∈ P.members o with
      ∀ u, pub keys u = k → u ∈ r.view.corrupt ∨ (u, P.message o) ∈ r.view.signed, P.weight o k < P.threshold o)
/-- **Counted threshold.** Let the relation bind the total to the trusted weights of signers that are members. -/
def Tallied : Prop := ∀ (P : Tally F) (M : F.Machine U), (∀ T s l o w, F.admitted T l o → F.proof.rel (F.stmt T s o) w →
  P.counted o ≤ ∑ k ∈ signers F o ∩ P.members o, P.weight o k) → P.forged M ≤ unextracted M + advantage M

/-! ## In the game for threshold signatures -/
/-- A key is a threshold with a set of members, and a signature is a submission with a proof. The set-up gives the keys and
a value in `P`. -/
abbrev types (P : Type := D.Table × F.Salt) : Types :=
  { Id := Fin U, Card := Γ.PK, Pub := (Fin U → Γ.PK) × P, Key := ℕ × Finset Γ.PK, Msg := Bytes,
    Sig := F.Sub × F.proof.Pf, Label := Unit }
variable {F U} (encode : (ℕ × Finset Γ.PK) × Finset Γ.PK × Bytes → Bytes) (whole : Bool) {P Q : Type} {R : Q → Type}
/-- What is signed: the key and the message, and the set of signers too if `whole` holds. -/
def text (key : ℕ × Finset Γ.PK) (by' : Finset Γ.PK) (m : Bytes) : Bytes := encode (key, if whole then by' else ∅, m)
/-- The committee is the key. -/
def Given (h : Holding (types F U P)) : Prop := h.key = (h.com.T, h.com.parties)
/-- A party signs a request that names it, under a committee that is its key, and notes a release also when its signer gives up. A coordinator passes an aggregate on. -/
def respond (pk : Γ.PK) (sign : Bytes → Prog Q R (Option Γ.Sig)) :
    Command (types F U P) ⊕ (types F U P).Sig → Prog Q R (Option Γ.Sig × List (Note (types F U P)))
  | .inl (.sign r) => if Given r.share ∧ pk ∈ r.signers then
      (·, [.release ()]) <$> sign (text encode whole r.share.key r.signers r.msg) else pure (none, [])
  | .inl _ => pure (none, [])
  | .inr s => pure (none, [.signature s])
/-- Enough members signed the text of the key and the message. -/
def Meets (key : ℕ × Finset Γ.PK) (m : Bytes) (o : F.Sub) : Prop :=
  signers F o ⊆ key.2 ∧ key.1 ≤ #(signers F o) ∧ ∀ e ∈ F.asserts o, e.2 = text encode whole key (signers F o) m
variable (F U) in
/-- The parties, for a set-up value from `value` and a check `accepts` of the aggregate. -/
abbrev signing (value : PMF P) (accepts : P → F.Sub × F.proof.Pf → Prog Q R Prop) : Threshold.Scheme (types F U P) Q R where
  In := F.Sub × F.proof.Pf
  Out := Option Γ.Sig
  State := Γ.PK × Γ.SK
  setup := do let keys ← inside (each U fun _ => Γ.keygen); pure ((pub keys, ← sample value), keys, ())
  card p := p.1
  given _ := Given
  coins := pure ()
  step _ _ x _ k := (·, k) <$> respond encode whole k.1 (fun m => inside (Γ.sign k.2 m)) x
  ideal _ _ x := x.elim
  verify p key m s := do pure ((← accepts p.2 s) ∧ Meets encode whole key m s.1)
variable (F U) in
/-- The scheme. Its check reads no registered list, so keys come in the clear, or salts from the set-up's value. -/
abbrev scheme : Threshold.Scheme (types F U) F.proof.In fun _ => F.proof.Out :=
  signing F U encode whole (unif _) fun p s => do
    pure ((← F.proof.verify (F.stmt p.1 p.2 s.1) s.2) ∧ F.admitted p.1 [] s.1)
variable {encode whole} (M : Model (scheme F U encode whole)) (pk : Fin U → Γ.PK)
variable (F U) in
/-- The reduction's programs call the honest parties of the aggregate's game and the hash. -/
abbrev Calling := Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out)
@[inherit_doc Calling] def party (c : F.Call U) : Calling F U c.Answer := .ask (.inl c) .ret
/-- It answers each move as the game does, from a log of its own. It decides the rules of the model `M`, so their cost is part of its cost. -/
def relay : (x : Move (scheme F U encode whole)) → Log (scheme F U encode whole) →
    Calling F U (x.Reply × Log (scheme F U encode whole))
  | .oracle x, w => Prog.ask (.inr x) fun y => pure (y, w)
  | .step i run x, w => if ¬ w.Corrupt i ∧ M.allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
      (fun y => (some y, w.add (.step i run x y.1 y.2))) <$>
        respond encode whole (pk i) (fun m => party (.sign i m)) x
    else pure (none, w)
  | .corrupt i, w => if M.corruptible w i ∧ ¬ w.Corrupt i then
      (fun sk => (some (pk i, sk), w.add (.corrupt i))) <$> party (.corrupt i) else pure (none, w)
  | .ideal _ x, _ => x.elim
/-- It first corrupts the machines that are corrupt from the start. -/
def seize : List (Fin U) → Calling F U (Fin U → Option (Γ.PK × Γ.SK))
  | [] => pure fun _ => none
  | i :: l => do let sk ← party (.corrupt i); pure (update (← seize l) i (some (pk i, sk)))
/-- The reduction runs the adversary once and submits its signature. -/
def reduce (C : Finset (Fin U)) (A : Threshold.Adversary (scheme F U encode whole) (Forgery (types F U))) :
    F.Adversary U := fun pk T s₀ => do
  let r ← (A ((pk, T, s₀), ← seize pk C.toList)).serve (relay M pk) ⟨(pk, T, s₀), C.toList.map .corrupt⟩
  pure r.1.sig
variable (F U) in
/-- **Threshold unforgeability,** in any model of corruption and with the proof's hash as a random oracle: level 1, and
level 4 if parties sign the set of signers too. The reduction calls the hash as often as the adversary. -/
def Unforgeable : Prop := ∀ encode whole (M : Model (scheme F U encode whole)) C A, Injective encode →
  M.adv (.random fun _ => unif F.proof.Out) C (M.unanswered (if whole then 4 else 1)) A ≤
    advantage (reduce M C A).machine ∧ ∀ n, (∀ x, (A x).Calls Move.isOracle n) → Hashes (reduce M C A) n
end Aggregate.Silent
