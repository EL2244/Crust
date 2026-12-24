import Gyre.Links.Statement.Extractor
import Common.Tools.Coupled
import Common.Tools.OracleTable
/-! # The record of names, and the worlds between the two games -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

def somes {ι : Type} [Fintype ι] (d : ι → Option Digest) : Finset Digest := univ.biUnion fun i => (d i).toFinset
def Job.names : Job → Finset Digest | .keygen => ∅ | .sign d .. => {d}
def Claim.names : Claim → Finset Digest | .vouch V => {V} | .shares V d => {V, d} | .vote => ∅
/-- The digests whose meanings an input reads. -/
def In.names : In p π → Finset Digest
  | .mask _ _ _ sid .. | .kappa _ sid .. | .stream _ sid .. | .half _ sid .. => {sid}
  | .tag _ sid _ _ y => insert sid y.names | .pad _ sid V .. => {sid, V} | .deal sid _ d => insert sid (somes d) | .coin V => {V}
  | .hash (.list job M _) => job.names ∪ somes fun i => (M i).map (·.1)
  | .hash (.first sid _ h) => insert sid (somes fun y : Party p × Party p => (h y.1).bind (·.digests y.2))
  | .hash (.next V _) => {V} | .hash (.name sid V ..) => {sid, V} | _ => ∅
/-- The inputs that change the record. -/
def In.loud : In p π → Bool | .deal .. | .hash _ | .nonce .. => true | _ => false
/-- The named digests, each hashed input with its digest and number, and whether a new digest was named before. -/
structure Ghost (p : Setup) (π : Primitives) where (named : Finset Digest) (log : List (In p π × Digest × ℕ)) (bad : Prop)
variable [Inhabited π.kem.CT]
def Ghost.step (G : Ghost p π) (c : Core p π) (x : In p π) (v : x.Out) : Ghost p π :=
  let S := if x.loud then G.named ∪ x.names else G.named
  let big := 2 ^ 300 ≤ (c.before x).entries.length
  match x.digest v with
  | some d => if x ∈ c.seen then ⟨S, G.log, G.bad ∨ big⟩ else ⟨insert d S, (x, d, c.seen.length) :: G.log, G.bad ∨ big ∨ d ∈ S⟩
  | none => ⟨S, G.log, G.bad ∨ big⟩
abbrev Rec (p : Setup) (π : Primitives) := Core p π × Ghost p π
def Rec.empty : Rec p π := (⟨[], [], []⟩, ⟨∅, [], False⟩)
def noteG {Q : Type} {R : Q → Type} (back : Core p π → (x : In p π) → Prog Q R x.Out) (x : In p π) (r : Rec p π) :
    Prog Q R (x.Out × Rec p π) := (fun y => (y.1, y.2, r.2.step r.1 x y.1)) <$> note back x r.1
/-- The record after a call with the challenges `γ` and the value `v`. -/
def Core.after (c : Core p π) (x : In p π) (γ : Party p → Ext Fq) (v : x.Out) : Core p π :=
  let c := c.before x
  match x.digest v with
  | some d => if x ∈ c.seen then c else { c with seen := x :: c.seen, means := c.means ++ ((c.meaning γ x).map (d, ·)).toList }
  | none => c
def Core.sized (c : Core p π) (k : ℕ) : Core p π := { c with seen := List.replicate k (.coin 0) }
def counter (k : ℕ) : Parcel p π := ⟨false, (default : π.kem.CT), 0, 0, fun t => (k / q ^ t.val : ℕ)⟩
/-- What holds of the record while no new digest was named before. -/
structure Wf (c : Core p π) (G : Ghost p π) : Prop where
  seen : ∀ x, x ∈ c.seen ↔ ∃ d k, (x, d, k) ∈ G.log
  one : ∀ x d k d' k', (x, d, k) ∈ G.log → (x, d', k') ∈ G.log → d = d' ∧ k = k'
  lt : ∀ x d k, (x, d, k) ∈ G.log → k < c.seen.length ∧ d ∈ G.named ∧ x.names ⊆ G.named
  apart : ∀ x d k x' k', (x, d, k) ∈ G.log → (x', d, k') ∈ G.log → x = x'
  spec : ∀ x d k, (x, d, k) ∈ G.log → (∃ γ, c.get d = (c.sized k).meaning γ x) ∨
    ∃ n i job ek, x = .nonce n i job ek ∧ ∀ m ∈ c.get d, m = .nonce n i job ek
  source : ∀ y ∈ c.means, c.get y.1 = some y.2 ∧ ∃ x k, (x, y.1, k) ∈ G.log
  inj : ∀ d d' m, c.get d = some m → c.get d' = some m → d = d'
  number : ∀ d d' n i j e i' j' e', c.get d = some (.nonce n i j e) → c.get d' = some (.nonce n i' j' e') → d = d'
  sighted : ∀ sid D h d k, (.hash (.first sid D h), d, k) ∈ G.log → ∀ i ∈ p.C, ∀ a ∈ h i, (c.wires sid i a.digests).isSome
  entry : ∀ k sid i d w, c.entries[k]? = some ((sid, i, d), w) → i ∈ p.C ∧ insert sid (somes d) ⊆ G.named ∧
    c.wires sid i d = some w ∧ w = fun l => if l = i then some (counter k) else if l ∈ p.C then none else (d l).bind c.wire
  short : c.entries.length < 2 ^ 300

/-! ## Hosts -/
section Hosts
variable {Q Z σ : Type} {R : Q → Type} {V : Z → Type}
/-- A host beside random oracles, and beside fixed tables. -/
def lazily (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) : (x : Q ⊕ Z) → σ × Tab V → PMF (Two R V x × σ × Tab V)
  | .inl x, s => (h x s.1).map fun r => (r.1, r.2, s.2)
  | .inr z, s => (ro ν z s.2).map fun r => (r.1, s.1, r.2)
def fixedly (g : (z : Z) → V z) (h : (x : Q) → σ → PMF (R x × σ)) : (x : Q ⊕ Z) → σ → PMF (Two R V x × σ)
  | .inl x, s => h x s
  | .inr z, s => .pure (g z, s)
end Hosts
/-- The ideal service as a host. -/
def svc {π : Primitives} (z : Seeds p.N π) (x : Service p.N π) (b : Book p.N π) : PMF (x.Reply × Book p.N π) :=
  fixed (fun _ => ()) (service (Q := Empty) (R := Nil) p.C True True z x b)
abbrev Tables (p : Setup) (π : Primitives) := ((x : Links.In p π.bare) → x.Out) × ((x : In p π) → x.Out)
/-- The value of an input under fixed tables. -/
def val (g : Tables p π) (c : Core p π) (x : In p π) : x.Out := match c.route x with
  | some y => cast y.2 (g.1 y.1)
  | none => g.2 x
def gammas (g : Tables p π) (c : Core p π) : In p π → Party p → Ext Fq
  | .hash (.first sid _ h) => fun i => (h i).elim 0 fun k => val g c (.deal sid i k.digests)
  | _ => 0
/-- The record after a call under fixed tables. -/
def Rec.next (g : Tables p π) (r : Rec p π) (x : In p π) : Rec p π :=
  let c := r.1.before x
  (r.1.after x (gammas g c x) (val g c x), r.2.step r.1 x (val g c x))
/-- The parties with digests, on routed tables. -/
def host1 (g : Tables p π) (z : Seeds p.N π) : (x : Service p.N π ⊕ In p π) → Book p.N π × Rec p π →
    PMF (Two Service.Reply In.Out x × Book p.N π × Rec p π)
  | .inl x, s => (svc z x s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => .pure (val g (s.2.1.before x) x, s.1, s.2.next g x)
/-- The seeds of the game below. -/
def lower (z : Seeds p.N π) : Seeds p.N π.bare := ⟨fun _ => ((), ()), z.kem, z.link, z.uniform⟩
variable (enc₀ : Links.Text p π.bare → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The game below the extractor, on fixed tables. -/
def host2 (g : Tables p π) (z : Seeds p.N π) : (x : (Links.In p π.bare ⊕ Links.Move p π.bare) ⊕ In p π) →
    Links.State p π.bare × Book p.N π.bare → PMF (Below p π x × Links.State p π.bare × Book p.N π.bare) :=
  fixedly g.2 (under (fixedly g.1 (svc (lower z))) (Links.answer enc₀ Γ H E))
def Accepts (rho : Rho) (t : Vec 6 Fq) (m : Bytes) (σ : Sig) : Prop :=
  fixed (fun _ => ()) (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (rho, E rho) t) m σ) = .pure True
def Won (NG N : ℕ) (y : Digest × Bytes × Sig) (s : State p π) : Prop := ∃ k ∈ s.disk.find? (·.name = y.1),
  Accepts H E k.rho k.t y.2.1 y.2.2 ∧ ¬ s.Excused y.1 y.2.1 ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2.2)).sum ≤ N
def WonBelow (NG N : ℕ) (y : Label p π.bare × Bytes × Sig) (s : Links.State p π.bare) : Prop :=
  Accepts H E y.1.rho y.1.t y.2.1 y.2.2 ∧ (∃ i, (s.stored i y.1).isSome) ∧ ¬ s.Excused y.1 y.2.1 ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2)).sum ≤ N

/-! ## The steps -/
/-- The record only grows, stays well formed, and keeps the routes of inputs whose names avoid the new digest. -/
def Keeps : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] (c : Core p π) (G : Ghost p π) x γ v,
  ((∀ d, ∀ m ∈ c.get d, (c.after x γ v).get d = some m) ∧ (∀ sid i d, i ∈ p.C → ∀ w ∈ c.wires sid i d, (c.after x γ v).wires sid i d = some w) ∧
    G.named ⊆ (G.step c x v).named ∧ (∀ y ∈ G.log, y ∈ (G.step c x v).log) ∧ (G.bad → (G.step c x v).bad)) ∧
  (Wf c G → ¬ (G.step c x v).bad → Wf (c.after x γ v) (G.step c x v) ∧ Wf (c.before x) ⟨if x.loud then G.named ∪ x.names else G.named, G.log, G.bad⟩ ∧
    ∀ y : In p π, (∀ d ∈ x.digest v, x ∉ c.seen → d ∉ y.names) → (c.before x).route y = (c.after x γ v).route y) ∧
  ∀ y : In p π, (∀ sid i d, y = .deal sid i d → i ∈ p.C → (c.wires sid i d).isSome) → c.route y = (c.before x).route y
/-- Routes are one to one, and so are the parts of meanings. -/
def OneToOne : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] (c : Core p π) (G : Ghost p π), Wf c G →
  (∀ x x' y y', c.route x = some y → c.route x' = some y' → y.1 = y'.1 → x = x') ∧
  (∀ sid i d d' w, c.wires sid i d = some w → c.wires sid i d' = some w → d = d') ∧
  (∀ a a' j, c.job a = some j → c.job a' = some j → a = a') ∧ ∀ b y y' z, c.claim b y = some z → c.claim b y' = some z → y = y'
def router : (x : Service p.N π ⊕ In p π) → Rec p π →
    Prog ((Service p.N π ⊕ Links.In p π.bare) ⊕ In p π) (Two (Two Service.Reply Links.In.Out) In.Out) (Two Service.Reply In.Out x × Rec p π)
  | .inl x, r => (·, r) <$> call (R := Two (Two Service.Reply Links.In.Out) In.Out) (.inl (.inl x))
  | .inr x, r => noteG (fun c x => match c.route x with
    | some y => cast y.2 <$> call (R := Two (Two Service.Reply Links.In.Out) In.Out) (.inl (.inr y.1))
    | none => call (R := Two (Two Service.Reply Links.In.Out) In.Out) (.inr x)) x r
/-- One random oracle is two, joined by routes, until a new digest was named before. -/
def Reroutes : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] (α : Type) (z : Seeds p.N π) (P : Code p π α) (Q : ℕ)
  (φ : α → Prop), p.Ok → P.Calls Sum.isRight Q → Q ≤ 2 ^ 250 →
  mean (lawWith (lazily In.law (svc z)) P (.empty, fun _ => none)) (fun r => ind (φ r.1)) ≤
  mean (lawWith (lazily In.law (lazily Links.In.law (svc z))) (P.serve router Rec.empty) ((.empty, fun _ => none), fun _ => none))
    (fun r => ind (φ r.1.1 ∧ ¬ r.1.2.2.bad)) + .ofReal (clashes p Q)
/-- On fixed tables the extractor and the game below run as the parties with digests do. -/
def Follows : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] (enc : Text p π → Bytes) (enc₀ : Links.Text p π.bare → Bytes)
  Γ H E (𝒜 : Adversary p π) (NG N : ℕ) (g : Tables p π) (z z' : Seeds p.N π), Function.Injective enc → Function.Injective enc₀ →
  z'.id = z.id → (∀ i, (z'.kem i).1 = (z.kem i).1) →
  mean (lawWith (host1 g z) (served enc Γ H E 𝒜 z.public) (.empty, Rec.empty))
    (fun r => ind (Won H E NG N r.1.1 r.1.2 ∧ ¬ r.2.2.2.bad)) ≤
  mean (lawWith (host2 enc₀ Γ H E g z) ((𝒜 z.public).serve (respond z' enc) ⟨⟨[], [], []⟩, .empty, []⟩) (⟨[], [], []⟩, .empty))
    (fun r => ind (WonBelow H E NG N ((r.1.2.core.label r.1.1.1).getD ⟨fun _ => none, ⟨∅, fun _ => none, []⟩, 0, 0⟩, r.1.1.2) r.2.1))
def Counts : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] (enc : Text p π → Bytes) (𝒜 : Adversary p π) (Q a : ℕ),
  (∀ k, (𝒜 k).Calls Sum.isLeft Q ∧ (𝒜 k).Calls Sum.isRight a) → Links.Counted (extractor enc 𝒜) ((p.N + 1) * (Q + 2 * a)) (3 * a)
end Gyre.Links.Hashed
