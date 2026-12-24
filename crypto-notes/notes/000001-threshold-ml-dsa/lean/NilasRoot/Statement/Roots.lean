import NilasRoot.Statement
import Common.Threshold
import Common.Hardness
/-! # Roots, and a certificate format

Each threshold scheme of `Common.Threshold` is a root, with any level counted at approval as its notion, and so is a
single signer with EUF-CMA. A one-to-one encoding under a reserved context string meets both conditions on the format. -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Threshold
variable {O : Oracles} {α : Type}

/-! ## A threshold scheme as root -/
variable {τ : Types} {S : Scheme τ O.Z O.V}
/-- A machine with the card `c` is asked, in one of the moves `l`, to sign on the request `r`. -/
def Asks (w : Log S) (l : List {x : Threshold.Move S // ¬ x.isOracle}) (c : τ.Card) (r : Request τ) : Prop :=
  w.Party c fun i => ∃ run, ⟨.step i run (.inl (.sign r)), nofun⟩ ∈ l
/-- The game of the model `M` with the machines of `C` corrupt from the start. A command to sign names the bytes `enc` of its
message under the key of its holding, and is taken if an honest machine runs it. The requests are enough if they excuse
the message at the given level, so only parties of a committee that holds the key count. A witness is a forgery under a
key that the model protects at the end of the game. That fails, for earlier signatures too, once the log shows enough commands, refused
ones included, to move the key to a committee that the model does not bear. `NilasRoot/Refused` has roots whose key counts from its birth. -/
abbrev Root.threshold (M : Model S) (C : Finset τ.Id) (enc : τ.Msg → Bytes) (level : Fin 5) : Root O where
  I := τ.Pub × (τ.Id → Option S.State)
  Q := {x : Threshold.Move S // ¬ x.isOracle}
  σ := Config S
  R x := x.1.Reply
  first := (fun (pub, state, shared) => ((pub, fun i => if i ∈ C then some (state i) else none),
    ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩)) <$> S.setup
  host x := M.answer x.1
  names x := match x.1 with | .step _ _ (.inl (.sign r)) => some (r.share.key, enc r.msg) | _ => none
  took | ⟨.step .., _⟩, y => y.isSome | _, _ => false
  Key := τ.Key
  Witness := Forgery τ
  valid k m f g := do pure ((← M.valid g.log level f) ∧ f.origin.key = k ∧ enc f.msg = m)
  enough f g l := ¬ M.New g.log (Asks g.log l) false level f
/-- The same adversary, with its oracle calls written as moves of the threshold game. -/
def asThreshold {M : Model S} {C enc level} (B : (Root.threshold M C enc level).logged.Adversary (τ.Key × Bytes × Forgery τ)) :
    Adversary S (Forgery τ) := fun i => (·.2.2) <$> (B i).via fun
  | .inl z => call (R := Threshold.Move.Reply) (.oracle z)
  | .inr x => call (R := Threshold.Move.Reply) x.1
/-- A forgery against the root is a win at its level, under static, adaptive or mobile corruption as the model says. If no
committee bears `T` corrupt parties, enough requests for a protected key hold one to a party of a committee that holds it. -/
def ThresholdRoot : Prop := ∀ (O : Oracles) (τ : Types) (S : Scheme τ O.Z O.V) (M : Model S) C enc level,
  (∀ B, (Root.threshold M C enc level).forge B ≤ M.adv (.random O.ν) C (M.unapproved level) (asThreshold B) ∧
    ∀ q, (∀ i, Law.Calls Sum.isLeft (B i) q) → ∀ i, Law.Calls Threshold.Move.isOracle (asThreshold B i) q) ∧
  ((∀ c B, M.tolerates c B → B.card < c.T) → ∀ f g l, M.Protects g.log (strictAt level) f.origin →
    (Root.threshold M C enc level).enough f g l →
    ∃ r c, M.Line g.log (strictAt level) f.origin r.share ∧ r.msg = f.msg ∧ c ∈ r.share.com.parties ∧ Asks g.log l c r)

/-! ## A single signer as root -/
/-- A move asks for a signature, and a witness is a signature. -/
abbrev Root.single (Γ : SigScheme O.Z O.V) : Root O where
  I := Γ.PK
  Q := Bytes
  σ := Γ.PK × Γ.SK
  R _ := Option Γ.Sig
  first := (fun k => (k.1, k)) <$> Γ.keygen
  host m k := (·, k) <$> Γ.sign k.2 m
  Key := Unit
  names m := some ((), m)
  took _ _ := true
  Witness := Γ.Sig
  valid _ m s k := Γ.verify k.1 m s
  enough _ _ l := l ≠ []
def SingleRoot : Prop := ∀ (O : Oracles) (Γ : SigScheme O.Z O.V) B, 
  (Root.single Γ).forge B = Γ.euf (.random O.ν) fun pk => Prod.snd <$> B pk

/-! ## A format -/
/-- FIPS 204's formatted message: a zero byte, the length of the context, the context and the message. The standard
allows contexts of at most 255 bytes. -/
def formatted (ctx M : Bytes) : Bytes := 0 :: .ofNat 256 ctx.length :: ctx ++ M
/-- The root signs `enc f` under the context `ctx`, and every message under another context is free. A real verifier
decodes `enc` where this definition chooses a preimage. -/
abbrev Join.plain (S Z₀ Z₁ : Oracles) (root : Root (S.sum Z₀)) (leaf : Leaf (S.sum Z₁))
    (holds : root.I × leaf.I → root.Q → leaf.Cert → Prop) (ctx : Bytes) (enc : leaf.Fields → Bytes) : Join where
  S := S
  Z₀ := Z₀
  Z₁ := Z₁
  root := root
  leaf := leaf
  holds := holds
  forms _ f m := pure (m = formatted ctx (enc f))
  View := leaf.Fields
  view := id
  verify := leaf.passes
  read m := if h : ∃ f, m = formatted ctx (enc f) then some h.choose else none
  free m := ¬ formatted ctx [] <+: m
def PlainFormat : Prop := ∀ S Z₀ Z₁ root leaf holds ctx enc, Injective enc → (∀ c, NoDraw (leaf.check c)) →
  (Join.plain S Z₀ Z₁ root leaf holds ctx enc).Ok
end NilasRoot
