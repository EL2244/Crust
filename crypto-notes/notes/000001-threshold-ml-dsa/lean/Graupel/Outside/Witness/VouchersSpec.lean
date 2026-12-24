import Graupel.Outside.Statement.Vouchers
/-! # Outside evaluators: the game on vouchers can be won, honest vouchers pass, and controls -/
noncomputable section
namespace Graupel.Outside.Witness
open Classical Finset Function Common
variable {S : Type} (W : Vouchers S) (e : Member) (i : Party) (s s' : S)

/-- One test of signer i, on a voucher of e that the forger forms from what it is shown. -/
def tester (w : W.Shown → W.Word) : W.Forger := fun x => (fun _ => ()) <$> call (Vouchers.Use.test e i s (w x))
/-- The forger asks e for its vouchers on s, and has i test its own on s'. -/
def relay : W.Forger := fun _ => do
  let v ← call (Vouchers.Use.vouch e s)
  (v i).elim (pure ()) fun w => (fun _ => ()) <$> call (Vouchers.Use.test e i s' w)
/-- The forger takes r for the string of the pair, reads the key from G and forms the tag. -/
def reader (tag : Key → TagInput S → Key) (pair : Member → Party → Prop) (r : Key) : (tagged tag pair).Forger := fun _ => do
  let k ← call (Vouchers.Use.label (.key r e i))
  (fun _ => ()) <$> call (Vouchers.Use.test (W := tagged tag pair) e i s (tag k (e, i, s)))

/-- An honest voucher passes: each tag of a pair, and each signature that Sign gives an honest listed evaluator, under a scheme whose signatures verify.
A voucher that is tested on its own string never counts as false. -/
def HonestPasses : Prop :=
  (∀ (S : Type) (tag : Key → TagInput S → Key) pair, let W := tagged tag pair
    ∀ d ∈ ((Env.random G.dist).law W.deal).support, ∀ e i s, pair e i →
      ∃ w, W.vouch (d.2.1 e) e s i = some w ∧ W.test d.1 (d.2.2 i) e i s w) ∧
  (∀ (S : Type) (Γ : Signing) members (encode : S → Bytes) listed, let W := signed Γ members encode listed
    (∀ k ∈ Γ.keygen.support, ∀ m, ∀ σ ∈ Γ.sign k.2 m, Γ.verify k.1 m σ) →
    ∀ d ∈ ((Env.random G.dist).law W.deal).support, ∀ e ∈ members, (∀ pk, listed pk e = pk e) → ∀ i s,
      W.vouch (d.2.1 e) e s i = Γ.sign (d.2.1 e) (encode s) ∧ ∀ w ∈ W.vouch (d.2.1 e) e s i, W.test d.1 (d.2.2 i) e i s w) ∧
  ∀ (S : Type) (W : Vouchers S) bad C e i s, W.forged bad C (relay W e i s s) = 0
/-- The bound on tags is met with equality. Under the function that returns its key, one guess of a tag wins with chance
2 ^ (-256), and the reduction's advantage is 0. -/
def GuessedTag : Prop := ∀ (S : Type) (pair : Member → Party → Prop) (bad : Finset Member) (C : Finset Party) e i (s : S) (w : Key),
  pair e i → e ∉ bad → i ∉ C → let tag : Key → TagInput S → Key := fun k _ => k
  let X := tester (tagged tag pair) e i s fun _ => w
  (tagged tag pair).forged bad C X = 1 / 2 ^ 256 ∧ advantage (tagPrf tag) (toTagPrf bad C tag pair X) = 0
/-- Under each PRF, one guess of a pair's string wins with chance 2 ^ (-256) or more, by one call of G and one test. -/
def GuessedString : Prop := ∀ (S : Type) (tag : Key → TagInput S → Key) pair (bad : Finset Member) (C : Finset Party) e i s r,
  pair e i → e ∉ bad → i ∉ C → 1 / 2 ^ 256 ≤ (tagged tag pair).forged bad C (reader e i s tag pair r)
/-- The first 32 bytes of an entry. -/
def head (h : Digest) : Key := fun j => h (j.castLE (by decide))
/-- Tags with one label for key and entry: the key is the head of the entry. -/
abbrev oneLabel (tag : Key → TagInput S → Key) (pair : Member → Party → Prop) : Vouchers S :=
  { tagged tag pair with
    deal := (fun d => (d.1, fun e i => ((d.2.1 e i).1, head (d.1 e i)), fun i e => ((d.2.2 i e).1, head (d.1 e i)))) <$> dealTags pair }
/-- Control: with one label a forger wins for sure under each PRF, with no call of G and one test. -/
def OneLabel : Prop := ∀ (S : Type) (tag : Key → TagInput S → Key) pair (bad : Finset Member) (C : Finset Party) e i s,
  pair e i → e ∉ bad → i ∉ C →
  (oneLabel tag pair).forged bad C (tester (oneLabel tag pair) e i s fun x => tag (head (x.1 e i)) (e, i, s)) = 1

/-- A scheme whose verifier accepts all signatures under the key true, and none under the key false. Keys are drawn as b. -/
def flag (b : Bool) : Signing := ⟨Bool, Unit, Unit, pure (b, ()), fun _ _ => some (), fun k _ _ => k = true⟩
/-- The game on signatures can be won. If the verifier accepts all, one test wins for sure, and so does the named forger. -/
def Accepting : Prop := ∀ e i (s : Bytes), let W := signed (flag true) {e} id id
  W.forged ∅ ∅ (tester W e i s fun _ => ()) = 1 ∧ (flag true).euf (toEuf (flag true) {e} id id ∅ ∅ e (tester W e i s fun _ => ())) = 1
/-- Control: if two strings have one encoding, a voucher on one passes on the other, and the named forger never wins. -/
def TwoReadings : Prop := ∀ e i, let W := signed (flag true) {e} (fun _ : Bool => []) id
  W.forged ∅ ∅ (relay W e i true false) = 1 ∧
  (flag true).euf (toEuf (flag true) {e} (fun _ : Bool => []) id ∅ ∅ e (relay W e i true false)) = 0
/-- Control: if the list holds another key for an honest evaluator, one test wins for sure under a scheme that no program
breaks. -/
def OtherKey : Prop := (∀ B, (flag false).euf B = 0) ∧ ∀ e i (s : Bytes), let W := signed (flag false) {e} id fun _ _ => true
  W.forged ∅ ∅ (tester W e i s fun _ => ()) = 1
end Graupel.Outside.Witness
