import Graupel.Statement.Problems
import Common.Hardness
/-! # Outside evaluators: vouchers

A voucher is an evaluator's signature or tag on a string. This file holds the two kinds, the game in which a voucher of
an honest evaluator passes on a string that it never vouched for, and the reductions that bound this game. The strings
are values of any type S here. -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Function Common

/-- An evaluator's number, in one byte. A holder keeps its number as a party, and the numbers from 128 on are free for
evaluators outside the committee (parties count from 0 here). -/
abbrev Member := Fin 256
def member (i : Party) : Member := i.castLE (by decide)
/-- The two labels of G that serve tags alone: the key and the entry of a pair, from the pair's string. -/
inductive G | key (string : Key) (e : Member) (i : Party) | entry (string : Key) (e : Member) (i : Party)
abbrev G.Ans : G → Type | key .. => Key | entry .. => Digest
def G.dist : (z : G) → PMF z.Ans | key .. | entry .. => unif _

/-- A kind of voucher. The deal gives the entries in the group key, a record for each evaluator and a record for each
signer. An evaluator e forms a voucher for each receiver from its record. A signer i tests a voucher of e with the entries and
its record. -/
structure Vouchers (S : Type) where
  (Entries Own Held Word : Type)
  deal : Prog G G.Ans (Entries × (Member → Own) × (Party → Held))
  vouch : Own → Member → S → Party → Option Word
  test : Entries → Held → Member → Party → S → Word → Prop
variable {S : Type}
namespace Vouchers
variable (W : Vouchers S)
abbrev Dealt := W.Entries × (Member → W.Own) × (Party → W.Held)
/-- What the adversary sees of the deal: the entries, and the records of corrupt evaluators and signers. -/
abbrev Shown := W.Entries × (Member → Option W.Own) × (Party → Option W.Held)
def shown (bad : Member → Prop) (C : Party → Prop) (k : W.Dealt) : W.Shown :=
  (k.1, fun e => if bad e then some (k.2.1 e) else none, fun i => if C i then some (k.2.2 i) else none)
/-- A call of G, the vouchers of e on a string, or the test of signer i on a voucher of e. -/
inductive Use | label (z : G) | vouch (e : Member) (s : S) | test (e : Member) (i : Party) (s : S) (w : W.Word)
abbrev Use.Ans {W : Vouchers S} : W.Use → Type | label z => z.Ans | vouch .. => Party → Option W.Word | test .. => Prop
def Use.isLabel {W : Vouchers S} : W.Use → Bool | label _ => true | _ => false
def Use.isVouch {W : Vouchers S} : W.Use → Bool | vouch .. => true | _ => false
def Use.isTest {W : Vouchers S} : W.Use → Bool | test .. => true | _ => false
/-- The answers from the dealt records. -/
def answer (k : W.Dealt) : (c : W.Use) → Prog G G.Ans c.Ans
  | .label z => call z
  | .vouch e s => pure (W.vouch (k.2.1 e) e s)
  | .test e i s w => pure (W.test k.1 (k.2.2 i) e i s w)
/-- The strings that evaluators vouched for, and the vouchers that passed. -/
abbrev Book := List (Member × S) × List (Member × Party × S × W.Word)
def Book.note {W : Vouchers S} (b : W.Book) : (c : W.Use) → c.Ans → W.Book
  | .label _, _ => b
  | .vouch e s, _ => ((e, s) :: b.1, b.2)
  | .test e i s w, ok => if ok then (b.1, (e, i, s, w) :: b.2) else b
/-- An answer, with its line in the book. -/
def noting {Z : Type} {V : Z → Type} (f : (c : W.Use) → Prog Z V c.Ans) (c : W.Use) (b : W.Book) :
    Prog Z V (c.Ans × W.Book) := (fun r => (r, b.note c r)) <$> f c
abbrev Forger := W.Shown → Prog W.Use Use.Ans Unit
variable (bad : Finset Member) (C : Finset Party)
/-- A voucher of an honest evaluator passed at an honest signer, on a string for which this evaluator never vouched.
The book is read at the end, so a later request for the string excuses the voucher. -/
def Book.False {W : Vouchers S} (b : W.Book) : Prop := ∃ x ∈ b.2, x.1 ∉ bad ∧ x.2.1 ∉ C ∧ (x.1, x.2.2.1) ∉ b.1
/-- The chance of this event, where G is a random oracle and the evaluators in bad and the signers in C are corrupt. -/
def forged (X : W.Forger) : ℝ := (Env.random G.dist).Pr do
  let k ← W.deal
  let r ← (X (W.shown (· ∈ bad) (· ∈ C) k)).serve (W.noting (W.answer k)) ([], [])
  pure (r.2.False bad C)
end Vouchers

/-! ## Signatures -/
/-- A signature scheme with a deterministic signer, as fixed functions that call no oracle. No definition here ties the scheme to ML-DSA-87, and its hash is taken as
apart from the random oracle H of Graupel's game. A scheme under which nothing verifies has no forger, and serves no signer. -/
structure Signing where
  (VK SK Sig : Type) [sig : Inhabited Sig]
  (keygen : PMF (VK × SK)) (sign : SK → Bytes → Option Sig) (verify : VK → Bytes → Sig → Prop)
attribute [instance] Signing.sig
variable (Γ : Signing)
def Signing.scheme : SigScheme Empty Nothing :=
  ⟨Γ.VK, Γ.SK, Γ.Sig, sample Γ.keygen, fun k m => pure (Γ.sign k m), fun k m s => pure (Γ.verify k m s)⟩
/-- The chance of a forgery under a chosen-message attack. -/
def Signing.euf (B : Γ.scheme.Forger (Bytes × Γ.Sig)) : ℝ := Γ.scheme.euf .closed B
variable (members : Finset Member) (encode : S → Bytes) (listed : (Member → Γ.VK) → Member → Γ.VK)
/-- Each evaluator draws a key pair, and the operator lists the keys listed pk, where pk holds the drawn keys. The claims let
the keys of corrupt evaluators be any function of pk, with no oracle call. The forger below runs this function, so its time
is the adversary's. A signature names no receiver. -/
abbrev signed : Vouchers S where
  Entries := Member → Γ.VK
  Own := Γ.SK
  Held := Unit
  Word := Γ.Sig
  deal := (fun k => (listed fun e => (k e).1, fun e => (k e).2, fun _ => ())) <$> sample (each 256 fun _ => Γ.keygen)
  vouch sk _ s _ := Γ.sign sk (encode s)
  test pk _ e _ s w := e ∈ members ∧ Γ.verify (pk e) (encode s) w
variable (bad : Finset Member) (C : Finset Party)
/-- The forger against the key of the evaluator e. It draws all other keys, passes the strings of e to its signer, and
returns a signature of e that passed on a new string. -/
def toEuf (e : Member) (X : (signed Γ members encode listed).Forger) : Γ.scheme.Forger (Bytes × Γ.Sig) := fun pk =>
  let W := signed Γ members encode listed
  aside G.dist do
    let k ← sample (each 256 fun _ => Γ.keygen)
    let d : W.Dealt := (listed (update (fun e' => (k e').1) e pk), fun e' => (k e').2, fun _ => ())
    let r ← (X (W.shown (· ∈ bad) (· ∈ C) d)).serve (W.noting fun c => match c with
      | .vouch e' s => if e' = e then (fun σ _ => σ) <$> call (R := Two (Two Nothing fun _ => Option Γ.Sig) G.Ans) (.inl (.inr (encode s)))
          else pure (W.vouch (d.2.1 e') e' s)
      | c => (W.answer d c).via fun z => call (Sum.inr z)) ([], [])
    pure ((r.2.2.find? fun x => x.1 = e ∧ (e, x.2.2.1) ∉ r.2.1).elim ([], default) fun x => (encode x.2.2.1, x.2.2.2))
/-- With signatures the chance is at most the sum of the forgers' chances, one for each honest evaluator. Each forger calls its
signer at most as often as X asks for vouchers. A repeated string gets the same signature, so a cache cuts the calls to the distinct strings. -/
def Signatures : Prop := ∀ (S : Type) (Γ : Signing) (members : Finset Member) (encode : S → Bytes) listed
  (bad : Finset Member) (C : Finset Party) (X : (signed Γ members encode listed).Forger),
  Injective encode → (∀ pk, ∀ e ∉ bad, listed pk e = pk e) →
  (signed Γ members encode listed).forged bad C X ≤ ∑ e ∈ members \ bad, Γ.euf (toEuf Γ members encode listed bad C e X) ∧
  ∀ n e pk, (∀ x, Law.Calls Vouchers.Use.isVouch (X x) n) →
    Law.Calls Sum.isRight (toEuf Γ members encode listed bad C e X pk) n

/-! ## Tags -/
/-- The input of the PRF for a tag: evaluator, signer and string, under a label of its own. -/
abbrev TagInput (S : Type) := Member × Party × S
variable (tag : Key → TagInput S → Key) (pair : Member → Party → Prop)
/-- The dealer draws a string of 32 bytes for each pair of an evaluator and a signer. The key and the entry of the pair are
values of G on it. A record holds strings and keys. -/
def dealTags : Prog G G.Ans ((Member → Party → Digest) × (Member → Party → Key × Key) × (Party → Member → Key × Key)) := do
  let r ← sample (unif (Member → Party → Key))
  let y ← each 256 fun e => each 128 fun i => if pair e i then do
    pure (← call (G.key (r e i) e i), ← call (G.entry (r e i) e i)) else pure (0, 0)
  pure (fun e i => (y e i).2, fun e i => (r e i, (y e i).1), fun i e => (r e i, (y e i).1))
/-- A tag has 32 bytes and convinces its receiver alone. -/
abbrev tagged : Vouchers S where
  Entries := Member → Party → Digest
  Own := Party → Key × Key
  Held := Member → Key × Key
  Word := Key
  deal := dealTags pair
  vouch own e s i := if pair e i then some (tag (own i).2 (e, i, s)) else none
  test _ held e i s w := pair e i ∧ w = tag (held e).2 (e, i, s)
/-- The PRF under an independent uniform key for each pair, or a random function. -/
def tagPrf : Bool → Game Unit (fun _ : TagInput S => Key) Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (Member → Party → Key)))
      (fun c K => pure (tag (K c.1 c.2.1) c, K)) fun b _ => pure b
  | false => .on (V := fun _ => Key) (fun _ => unif _) (pure ((), ())) (fun c u => (·, u) <$> call c) fun b _ => pure b
/-- The reduction to the PRF plays the game with G as its own oracle. For a pair of an honest evaluator and an honest signer
it draws a uniform entry, holds no string and no key, and asks the problem for each tag. It returns the game's verdict. -/
def toTagPrf (X : (tagged tag pair).Forger) : Prog (TagInput S) (fun _ => Key) Bool :=
  let W := tagged tag pair
  let Hidden (e : Member) (i : Party) : Prop := e ∉ bad ∧ i ∉ C
  aside G.dist do
    let d ← (dealTags fun e i => pair e i ∧ ¬ Hidden e i).via fun z => call (Sum.inr z)
    let h ← sample (unif (Member → Party → Digest))
    let value (e i s) : Prog (TagInput S ⊕ G) (Two (fun _ => Key) G.Ans) Key :=
      if Hidden e i then call (Sum.inl (e, i, s)) else pure (tag (d.2.1 e i).2 (e, i, s))
    let r ← (X (W.shown (· ∈ bad) (· ∈ C) (fun e i => if pair e i ∧ Hidden e i then h e i else d.1 e i, d.2))).serve
      (W.noting fun c => match c with
        | .label z => call (Sum.inr z)
        | .vouch e s => each 128 fun i => if pair e i then some <$> value e i s else pure none
        | .test e i s w => if pair e i then (w = ·) <$> value e i s else pure False) ([], [])
    pure (decide (r.2.False bad C))
/-- With tags the chance is at most the advantage against the PRF, plus 2 ^ (-256) for each call of G and for each test.
TagCalls counts the reduction's calls. -/
def Tags : Prop := ∀ (S : Type) (tag : Key → TagInput S → Key) (pair : Member → Party → Prop) (bad : Finset Member)
  (C : Finset Party) (X : (tagged tag pair).Forger) (q t : ℕ),
  (∀ x, Law.Calls Vouchers.Use.isLabel (X x) q ∧ Law.Calls Vouchers.Use.isTest (X x) t) →
  (tagged tag pair).forged bad C X ≤ advantage (tagPrf tag) (toTagPrf bad C tag pair X) + q / 2 ^ 256 + t / 2 ^ 256
/-- The reduction calls the PRF at most 128 times for each request for vouchers and once for each test, and only under keys of pairs
of an honest evaluator and an honest signer. -/
def TagCalls : Prop := ∀ (S : Type) (tag : Key → TagInput S → Key) (pair : Member → Party → Prop) (bad : Finset Member)
  (C : Finset Party) (X : (tagged tag pair).Forger) (n t : ℕ),
  (∀ x, Law.Calls Vouchers.Use.isVouch (X x) n ∧ Law.Calls Vouchers.Use.isTest (X x) t) →
  Law.Calls (fun _ => true) (toTagPrf bad C tag pair X) (128 * n + t) ∧
  Law.Calls (fun c => decide ¬ (pair c.1 c.2.1 ∧ c.1 ∉ bad ∧ c.2.1 ∉ C)) (toTagPrf bad C tag pair X) 0
end Graupel.Outside
