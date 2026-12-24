import RobustTools.Statement.Keys
import Adaptive.Records.Statement.Signing
/-! # Tools for robust signers on seeds: signed claims, the dispute on a key, and certificates

Each holder has a key for *claims*. It signs the digest of a summary of its own account, its value on the summary of another party,
the value that a key `k_B` gives at some place, and its point of such a key. A holder answers on a summary only on the signature of the
prover, and it sends its point of `k_B` only on signatures of two members of `B` with different values. A *certificate* holds `2f + 1`
signed values that fit, and names a party.

The signatures are the service of `Adaptive.Records`, with one reduction to EUF-CMA for each holder. Digests come from calls to any
environment, and a *clash* is one digest for two items under one name. What honest holders compute under a name `kid` is a `World`, which
the adversary names once, at any time. It wins only under a name whose world meets `Ok`, which no party and no forger tests. `Ok` stands for
agreement on seeds and stored points of degree `f`, through `DescribedWires`, `KeyWire` and `TrueAnswers`. That a prover signs only a
summary on which its own value is zero is a premise on honest code, which `OwnValue` serves. No claim joins these steps.

The game has one list of keys for claims, so one set-up, and it draws the keys of corrupt holders too. The scheme is any one, with no
instance for ML-DSA-87 and no context string. Calls of the hash before the set-up are calls like any other. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Points)
open Adaptive.Records (Scheme)
open scoped Polynomial

/-- What is signed: a name, a tag, the signer, a digest and values. `other` stands for all further tags. -/
inductive Text (Kid H Dg Vals Val Key Extra : Type)
  | summary (κ : Kid) (j : H) (sm : Dg)
  | value (κ : Kid) (l : H) (sm : Dg) (v : Vals)
  | claim (κ : Kid) (m : H) (D : Dg) (v : Val)
  | point (κ : Kid) (l : H) (D : Dg) (y : Key)
  | other (κ : Kid) (l : H) (x : Extra)

/-- Names of keys, digests, rings with points, summaries with their provers, and the parts of a digest `D`: a set `B` and a rule that
reads a value from `k_B`. Keys lie in the ring `keys`, at `slot`. -/
structure Judging (N f : ℕ) where
  (Kid Dg Rg Summary Parts Val Extra : Type)
  K : Rg → Type
  [ring : ∀ c, CommRing (K c)]
  pts : ∀ c, Points (Fin N) (K c)
  keys : Rg
  slot : K keys
  prover : Summary → Fin N
  members : Parts → Finset (Fin N)
  read : Parts → K keys → Val
  code : Text Kid (Fin N) Dg ((c : Rg) → K c) Val (K keys) Extra → Bytes
  corrupt : Finset (Fin N)

attribute [instance] Judging.ring

namespace Judging
variable {N f : ℕ} (J : Judging N f) (Γ : Scheme)
/-- At most `f` are corrupt, and each signed text has one reading. -/
def Ok : Prop := #J.corrupt ≤ f ∧ Injective J.code
abbrev Vals := (c : J.Rg) → J.K c
abbrev Item := J.Summary ⊕ J.Parts
abbrev Said := Text J.Kid (Fin N) J.Dg J.Vals J.Val (J.K J.keys) J.Extra
/-- What holders compute under one name: values on summaries with their digests, points of keys, and keys at their members. -/
structure World where (value : J.Summary → J.Dg → Fin N → J.Vals) (point key : J.Parts → Fin N → J.K J.keys)
variable {J} in
/-- Honest values lie on polynomials of degree `f`, and honest points of a key share what its honest members hold. -/
def World.Ok (ω : J.World) : Prop := (∀ s g c, Lies (J.pts c) ↑J.corruptᶜ f (ω.value s g · c)) ∧
  ∀ d, ∃ k, (J.pts J.keys).Shares J.slot ↑J.corruptᶜ f (ω.point d) k ∧ ∀ m ∈ J.members d \ J.corrupt, ω.key d m = k
/-- A signed claim of a member. -/
structure Claimed where (m : Fin N) (v : J.Val) (σ : Γ.Sig)
/-- What the adversary asks. -/
inductive Act
  | keys | secret (j : Fin N) | store (κ : J.Kid) (ω : J.World)
  | vouch (κ : J.Kid) (s : J.Summary) | value (κ : J.Kid) (l : Fin N) (s : J.Summary) (σ : Γ.Sig)
  | claim (κ : J.Kid) (m : Fin N) (d : J.Parts) | point (κ : J.Kid) (l : Fin N) (d : J.Parts) (a b : J.Claimed Γ)
  | other (κ : J.Kid) (l : Fin N) (x : J.Extra)
inductive Answer
  | refused | done | keys (k : Fin N → Γ.PK) | secret (k : Γ.SK) | signed (σ : Option Γ.Sig)
  | value (v : J.Vals) (σ : Option Γ.Sig) | point (y : J.K J.keys) (σ : Option Γ.Sig)
/-- The stored worlds, the items that honest holders have hashed under each name, with their digests, the summaries that honest provers have tried to sign, and the names under which a guard
has fallen: an answer on a summary that its honest prover has not tried to sign, or a point of a key with no corrupt member. -/
structure State where (store : J.Kid → Option J.World) (seen : List (J.Kid × J.Item × J.Dg)) (vouched : List (J.Kid × J.Summary)) (fallen : J.Kid → Prop)
/-- A certificate holds signed values, the signers `T` whose values fit the polynomial `g`, and the party that it names. -/
inductive Cert
  | account (κ : J.Kid) (j : Fin N) (sm : J.Dg) (σ : Γ.Sig) (v : Fin N → J.Vals) (σs : Fin N → Γ.Sig) (c : J.Rg) (T : Finset (Fin N))
      (g : (J.K c)[X]) (named : Fin N)
  | key (κ : J.Kid) (d : J.Parts) (a : J.Claimed Γ) (y : Fin N → J.K J.keys) (σs : Fin N → Γ.Sig) (T : Finset (Fin N)) (g : (J.K J.keys)[X])
      (named : Fin N)

variable {J Γ} {G : Type} {RG : G → Type}
/-- Programs over further calls and the service for signatures. -/
abbrev Code (Γ : Scheme) (N : ℕ) (RG : G → Type) := Prog (G ⊕ Γ.Call N) (Two RG (Scheme.Call.Reply Γ N))
/-- A call to the service. -/
def service (x : Γ.Call N) : Code Γ N RG x.Reply := call (R := Two RG (Scheme.Call.Reply Γ N)) (.inr x)
def signs (l : Fin N) (x : J.Said) : Code Γ N RG (Option Γ.Sig) := service (.sign l (J.code x))
def checks (l : Fin N) (x : J.Said) (σ : Γ.Sig) : Code Γ N RG Prop := service (.check l (J.code x) σ)
variable (hash : J.Item → Prog G RG J.Dg)
/-- The digest of an item. -/
def digest (x : J.Item) : Code Γ N RG J.Dg := (hash x).via fun y => call (R := Two RG (Scheme.Call.Reply Γ N)) (.inl y)
/-- The honest holders. A prover signs a summary only if its own value there is zero. -/
def parties : (x : G ⊕ J.Act Γ) → J.State → Code Γ N RG (Two RG (fun _ => J.Answer Γ) x × J.State)
  | .inl y, s => (·, s) <$> call (R := Two RG (Scheme.Call.Reply Γ N)) (.inl y)
  | .inr .keys, s => (fun k => (.keys k, s)) <$> service .keys
  | .inr (.secret j), s => if j ∈ J.corrupt then (fun k => (.secret k, s)) <$> service (.show j) else pure (.refused, s)
  | .inr (.store κ ω), s => pure (if s.store κ = none then (.done, { s with store := update s.store κ (some ω) }) else (.refused, s))
  | .inr (.vouch κ x), s => do
    let g ← digest hash (.inl x)
    if J.prover x ∉ J.corrupt ∧ ∃ ω ∈ s.store κ, ω.value x g (J.prover x) = 0 then
      (fun σ => (.signed σ, { s with seen := (κ, .inl x, g) :: s.seen, vouched := (κ, x) :: s.vouched })) <$>
        signs (J.prover x) (.summary κ (J.prover x) g)
    else pure (.refused, s)
  | .inr (.value κ l x σ), s => (s.store κ).elim (pure (.refused, s)) fun ω => do
    let g ← digest hash (.inl x)
    if l ∉ J.corrupt ∧ (← checks (J.prover x) (.summary κ (J.prover x) g) σ) then
      (fun σ' => (.value (ω.value x g l) σ', { s with
        seen := (κ, .inl x, g) :: s.seen, fallen := fun κ' => s.fallen κ' ∨ (κ' = κ ∧ J.prover x ∉ J.corrupt ∧ (κ, x) ∉ s.vouched) })) <$>
        signs l (.value κ l g (ω.value x g l))
    else pure (.refused, s)
  | .inr (.claim κ m d), s => (s.store κ).elim (pure (.refused, s)) fun ω => do
    let g ← digest hash (.inr d)
    if m ∈ J.members d \ J.corrupt then
      (fun σ => (.signed σ, { s with seen := (κ, .inr d, g) :: s.seen })) <$> signs m (.claim κ m g (J.read d (ω.key d m)))
    else pure (.refused, s)
  | .inr (.point κ l d a b), s => (s.store κ).elim (pure (.refused, s)) fun ω => do
    let g ← digest hash (.inr d)
    let ok ← checks a.m (.claim κ a.m g a.v) a.σ
    let ok' ← checks b.m (.claim κ b.m g b.v) b.σ
    if l ∉ J.corrupt ∧ a.m ∈ J.members d ∧ b.m ∈ J.members d ∧ a.m ≠ b.m ∧ a.v ≠ b.v ∧ ok ∧ ok' then
      (fun σ' => (.point (ω.point d l) σ', { s with
        seen := (κ, .inr d, g) :: s.seen, fallen := fun κ' => s.fallen κ' ∨ (κ' = κ ∧ Disjoint (J.members d) J.corrupt) })) <$>
        signs l (.point κ l g (ω.point d l))
    else pure (.refused, s)
  | .inr (.other κ l x), s => (fun σ => (.signed σ, s)) <$> signs l (.other κ l x)
/-- The party that the judge names, if any, and the item that it hashes. The signature of `j` on the summary may stand for its value
zero. -/
def judge : J.Cert Γ → Code Γ N RG (Option (Fin N) × List (J.Kid × J.Item × J.Dg))
  | .account κ j sm σ v σs c T g named => do
    let own ← checks j (.summary κ j sm) σ
    let ok ← each N fun l => checks l (.value κ l sm (v l)) (σs l)
    pure (if 2 * f + 1 ≤ #T ∧ g.natDegree ≤ f ∧ (∀ l ∈ T, (ok l ∨ (l = j ∧ own ∧ v j c = 0)) ∧ g.eval ((J.pts c).x l) = v l c) ∧
      ((named = j ∧ own ∧ g.eval ((J.pts c).x j) ≠ 0) ∨ (ok named ∧ g.eval ((J.pts c).x named) ≠ v named c)) then some named else none, [])
  | .key κ d a y σs T g named => do
    let D ← digest hash (.inr d)
    let own ← checks a.m (.claim κ a.m D a.v) a.σ
    let ok ← each N fun l => checks l (.point κ l D (y l)) (σs l)
    pure (if 2 * f + 1 ≤ #T ∧ g.natDegree ≤ f ∧ (∀ l ∈ T, ok l ∧ g.eval ((J.pts _).x l) = y l) ∧
      ((named = a.m ∧ own ∧ J.read d (g.eval J.slot) ≠ a.v) ∨ (ok named ∧ g.eval ((J.pts _).x named) ≠ y named)) then some named else none,
      [(κ, .inr d, D)])
variable (J Γ RG) in
abbrev Adversary := Prog (G ⊕ J.Act Γ) (Two RG fun _ => J.Answer Γ) (J.Cert Γ)
variable (B : J.Adversary Γ RG)
/-- The name of the key in a certificate. -/
def Cert.kid : J.Cert Γ → J.Kid | .account κ .. | .key κ .. => κ
/-- One run of the adversary and the judge: the named party with the name of the key, the state of the parties, and all hashed items. -/
def play : Code Γ N RG (Option (Fin N × J.Kid) × J.State × List (J.Kid × J.Item × J.Dg)) := do
  let (x, s) ← B.serve (parties hash) ⟨fun _ => none, [], [], fun _ => False⟩
  let y ← judge hash x
  pure (y.1.map (·, x.kid), s, y.2 ++ s.seen)
/-- The world under the name meets `Ok`, if there is one. -/
def State.Sound (s : J.State) (κ : J.Kid) : Prop := ∀ ω ∈ s.store κ, ω.Ok
/-- The certificate names an honest party. -/
def frames : Code Γ N RG Prop := (fun y => ∃ z ∈ y.1, z.1 ∉ J.corrupt ∧ y.2.1.Sound z.2) <$> play hash B
/-- A guard has fallen. -/
def draws : Code Γ N RG Prop := (fun y => ∃ κ, y.2.1.fallen κ ∧ y.2.1.Sound κ) <$> play hash B
/-- Two hashed items under one name have one digest. -/
def clashes : Code Γ N RG Prop := (fun y => ∃ κ x x' g, x ≠ x' ∧ (κ, x, g) ∈ y.2.2 ∧ (κ, x', g) ∈ y.2.2) <$> play hash B
/-- One term of EUF-CMA for each holder, for forgers that run the game once, and the chance of a clash while no forgery passes. -/
def bound (E : Env G RG) : ℝ :=
  ∑ j, (Γ.scheme RG).euf E (Scheme.forger ((fun _ => True) <$> play hash B) j) + (Γ.beside N True E).Pr (clashes hash B)
end Judging

/-- **No certificate names an honest party** (Proposition 5), whatever the coordinator does, but for a forgery or a clash. -/
def Certificates : Prop := ∀ (N f : ℕ) (J : Judging N f) (Γ : Scheme), J.Ok → ∀ (G : Type) (RG : G → Type) (E : Env G RG)
  (hash : J.Item → Prog G RG J.Dg) (B : J.Adversary Γ RG),
  (Γ.beside N False E).Pr (Judging.frames hash B) ≤ Judging.bound hash B E

/-- **The guards hold.** But for a forgery or a clash, no honest holder answers on a summary that its honest prover has not tried to sign, and none
sends a point of a key whose members are all honest. -/
def Guards : Prop := ∀ (N f : ℕ) (J : Judging N f) (Γ : Scheme), J.Ok → ∀ (G : Type) (RG : G → Type) (E : Env G RG)
  (hash : J.Item → Prog G RG J.Dg) (B : J.Adversary Γ RG),
  (Γ.beside N False E).Pr (Judging.draws hash B) ≤ Judging.bound hash B E

/-- **The count of signatures.** An adversary with at most `q` acts that ask holder `j` to sign gets at most `q` signatures under its key. -/
def SignCounts : Prop := ∀ (N f : ℕ) (J : Judging N f) (Γ : Scheme) (G : Type) (RG : G → Type) (hash : J.Item → Prog G RG J.Dg)
    (B : J.Adversary Γ RG) (j : Fin N) (q : ℕ),
  B.Calls (fun
    | .inr (.vouch _ s) => J.prover s = j
    | .inr (.value _ l ..) | .inr (.claim _ l _) | .inr (.point _ l ..) | .inr (.other _ l _) => l = j
    | _ => false) q → (Judging.play hash B).Calls (fun | .inr (.sign l _) => l = j | _ => false) q

/-- **Clashes are rare under a random oracle:** a game with at most `Q` calls of the hash has one with chance at most `Q² / |Dg|`. -/
def ClashesRarely : Prop := ∀ (N f : ℕ) (J : Judging N f) (Γ : Scheme) [Fintype J.Dg] [Nonempty J.Dg]
  (B : J.Adversary Γ fun _ : J.Item => J.Dg) (Q : ℕ), (Judging.play call B).Calls Sum.isLeft Q →
  (Γ.beside N True (Env.random fun _ => unif J.Dg)).Pr (Judging.clashes call B) ≤ Q ^ 2 / Fintype.card J.Dg

/-- **A dispute on a key ends with a name.** Let honest members claim what their key gives, let honest holders send their points, and let
`2f + 1` points fit `g`, as the honest ones do among `3f + 1` (`Verdict`). Then `g` refutes no honest member, and of two members with
different claims it refutes one, who is corrupt. -/
def KeyDispute : Prop := ∀ (N f : ℕ) (J : Judging N f) (ω : J.World) (d : J.Parts) (claim : Fin N → J.Val) (y : Fin N → J.K J.keys)
    (T : Finset (Fin N)) (g : (J.K J.keys)[X]), #J.corrupt ≤ f → ω.Ok → (∀ m ∈ J.members d \ J.corrupt, claim m = J.read d (ω.key d m)) →
  (∀ l ∉ J.corrupt, y l = ω.point d l) → 2 * f + 1 ≤ #T → g.natDegree ≤ f → (∀ l ∈ T, g.eval ((J.pts _).x l) = y l) →
    (∀ m ∈ J.members d \ J.corrupt, J.read d (g.eval J.slot) = claim m) ∧
    ∀ m ∈ J.members d, ∀ m' ∈ J.members d, claim m ≠ claim m' →
      ∃ l ∈ ({m, m'} : Finset (Fin N)), J.read d (g.eval J.slot) ≠ claim l ∧ l ∈ J.corrupt

end RobustTools
