import Gyre.Keyed.Statement.Reader
import Common.Tools.Coupled
import Common.Tools.OracleTable
/-! # The record of names, and the worlds between the two games -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

def somes {ι : Type} [Fintype ι] (d : ι → Option Digest) : Finset Digest := univ.biUnion fun i => (d i).toFinset
/-- The digests whose meanings an input reads. -/
def In.names : In p π → Finset Digest
  | .mask _ _ _ sid .. | .kappa _ sid .. | .stream _ sid .. | .half _ sid .. | .tagKey _ sid .. => {sid}
  | .tag _ sid _ _ y => {sid, y} | .pad _ sid _ _ d _ => {sid, d} | .coin d => {d}
  | .hash (.task (.sign name ..) _ k) => insert name k.toFinset
  | .hash (.list task M _) => insert task (somes fun i => (M i).map (·.1))
  | .hash (.gamma sid _ d) => insert sid (d.take p.N).toFinset
  | .hash (.first sid _ h m) => insert sid (m.toFinset ∪ somes fun y : Party p × Party p => (h y.1).bind (·.digests[y.2.val]?))
  | .hash (.next V _) | .hash (.group V _) => {V} | .hash (.name sid V k) | .hash (.statement _ sid V k) => {sid, V, k} | _ => ∅
/-- The inputs that change the record. -/
def In.loud : In p π → Bool | .hash _ | .nonce .. => true | _ => false
/-- The named digests, each hashed input with its digest and number, and whether a new digest was named before. -/
structure Ghost (p : Setup) (π : Primitives) where (named : Finset Digest) (log : List (In p π × Digest × ℕ)) (bad : Prop)
variable [Inhabited π.kem.CT]
def Ghost.step (G : Ghost p π) (c : Core p π) (x : In p π) (v : x.Out) : Ghost p π :=
  let S := G.named ∪ x.names
  match x.digest v with
  | some d => if x ∈ c.seen then G else
    ⟨insert d S, (x, d, c.seen.length) :: G.log, G.bad ∨ 2 ^ 300 ≤ (c.before x).entries.length ∨ d ∈ S⟩
  | none => G
abbrev Rec (p : Setup) (π : Primitives) := Core p π × Ghost p π
/-- The digest of zeros counts as named from the start. -/
def Rec.empty : Rec p π := (⟨[], [], []⟩, ⟨{0}, [], False⟩)
def Core.sized (c : Core p π) (k : ℕ) : Core p π := { c with seen := List.replicate k (.coin 0) }
def counter (k : ℕ) : Wire p π.bare := ⟨false, (default : π.kem.CT), 0, 0, fun t => (k / q ^ t.val : ℕ)⟩
def Meaning.unique : Meaning p π → Prop | .task _ => False | _ => True
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- One small step on the record. -/
def Rec.after (r : Rec p π) (x : In p π) (γ : Party p → Ext Fq) (v : x.Out) : Rec p π := (r.1.after mat Γ H E x γ v, r.2.step r.1 x v)
def noteG {Q : Type} {R : Q → Type} (back : Core p π → (x : In p π) → Prog Q R x.Out) (x : In p π) (r : Rec p π) :
    Prog Q R (x.Out × Rec p π) := (expand x).serve (fun y r => (fun v => (v, r.after mat Γ H E y.1 y.2 v)) <$> back r.1 y.1) r
/-- What holds of the record while no new digest was named before. -/
structure Wf (c : Core p π) (G : Ghost p π) : Prop where
  seen : ∀ x, x ∈ c.seen ↔ ∃ d k, (x, d, k) ∈ G.log
  one : ∀ x d k d' k', (x, d, k) ∈ G.log → (x, d', k') ∈ G.log → d = d' ∧ k = k'
  lt : ∀ x d k, (x, d, k) ∈ G.log → k < c.seen.length ∧ d ∈ G.named ∧ d ≠ 0 ∧ x.names ⊆ G.named
  zero : 0 ∈ G.named
  apart : ∀ x d k x' k', (x, d, k) ∈ G.log → (x', d, k') ∈ G.log → x = x'
  spec : ∀ x d k, (x, d, k) ∈ G.log → (∃ γ, c.get d = (c.sized k).meaning mat Γ H E γ x) ∨
    ∃ n i task ek, x = .nonce n i task ek ∧ ∀ m ∈ c.get d, m = .nonce n i task ek
  source : ∀ y ∈ c.means, c.get y.1 = some y.2 ∧ ∃ x k, (x, y.1, k) ∈ G.log
  inj : ∀ d d' m, m.unique → c.get d = some m → c.get d' = some m → d = d'
  batch : ∀ d d' b, c.batch d = some b → c.batch d' = some b → d = d'
  number : ∀ d d' n i j e i' j' e', c.get d = some (.nonce n i j e) → c.get d' = some (.nonce n i' j' e') → d = d'
  sighted : ∀ sid i d e k, (.hash (.gamma sid i d), e, k) ∈ G.log → i ∈ p.C → (c.wires sid i d).isSome
  before : ∀ sid D h m e k, (.hash (.first sid D h m), e, k) ∈ G.log → ∀ i ∈ p.C, ∀ a ∈ h i, (c.wires sid i a.digests).isSome
  entry : ∀ k sid i d w, c.entries[k]? = some ((sid, i, d), w) → i ∈ p.C ∧ In.hash (.gamma sid i d) ∈ c.seen ∧
    c.wires sid i d = some w ∧ w = fun l => if l = i then some (counter k) else if l ∈ p.C then none else c.wire sid i d l
  short : c.entries.length ≤ 2 ^ 300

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
abbrev Tables (p : Setup) (π : Primitives) := ((x : Keyed.In p π.bare) → x.Out) × ((x : In p π) → x.Out)
/-- The value of an input under fixed tables. -/
def val (g : Tables p π) (c : Core p π) (x : In p π) : x.Out := match c.route x with
  | some y => cast y.2 (g.1 y.1)
  | none => g.2 x
/-- A program of small steps under fixed tables. -/
def steps (g : Tables p π) {α : Type} : Prog (In p π × (Party p → Ext Fq)) (fun y => y.1.Out) α → Rec p π → α × Rec p π
  | .ret a, r => (a, r)
  | .draw l k, r => steps g (k l.support_nonempty.some) r
  | .ask y k, r => steps g (k (val g r.1 y.1)) (r.after mat Γ H E y.1 y.2 (val g r.1 y.1))
/-- The record after a call under fixed tables. -/
def Rec.next (g : Tables p π) (r : Rec p π) (x : In p π) : Rec p π := (steps mat Γ H E g (expand x) r).2
/-- The parties with typed inputs, on routed tables. -/
def host1 (g : Tables p π) (z : Seeds p.N π) : (x : Service p.N π ⊕ In p π) → Book p.N π × Rec p π →
    PMF (Two Service.Reply In.Out x × Book p.N π × Rec p π)
  | .inl x, s => (svc z x s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => .pure (val g s.2.1 x, s.1, s.2.next mat Γ H E g x)
/-- The seeds of the game below. -/
def lower (z : Seeds p.N π) : Seeds p.N π.bare := ⟨fun _ => ((), ()), z.kem, z.link, z.uniform⟩
variable (enc₀ : Keyed.Text p π.bare → Bytes)
/-- The game below the extractor, on fixed tables. -/
def host2 (g : Tables p π) (z : Seeds p.N π) : (x : (Keyed.In p π.bare ⊕ Keyed.Move p π.bare) ⊕ In p π) →
    Keyed.State p π.bare × Book p.N π.bare → PMF (Under p π x × Keyed.State p π.bare × Book p.N π.bare) :=
  fixedly g.2 (under (fixedly g.1 (svc (lower z))) (Keyed.answer enc₀ Γ H E))
def Accepts (rho : Rho) (t : Vec 6 Fq) (m : Bytes) (σ : Sig) : Prop :=
  fixed (fun _ => ()) (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (rho, E rho) t) m σ) = .pure True
def Won (NG N : ℕ) (y : Digest × Bytes × Sig) (s : State p π) : Prop := s.forged ∨ ∃ k ∈ s.disk.find? (·.name = y.1),
  Accepts H E k.rho k.t y.2.1 y.2.2 ∧ #p.C + #{j | (j, (k.rho, k.t), y.2.1) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2.2)).sum ≤ N
def WonBelow (NG N : ℕ) (y : Label p π.bare × Bytes × Sig) (s : Keyed.State p π.bare) : Prop :=
  Accepts H E y.1.rho y.1.t y.2.1 y.2.2 ∧ (∃ i, (s.stored i y.1).isSome) ∧ ¬ s.Excused y.1 y.2.1 ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2)).sum ≤ N

/-! ## The steps -/
/-- A small step is in order if the corrupt headers of a first view have been read. -/
def Ready (c : Core p π) : In p π → Prop
  | .hash (.first sid _ h _) => ∀ i ∈ p.C, ∀ a ∈ h i, (c.wires sid i a.digests).isSome | _ => True
/-- The record only grows, stays well formed, and keeps the routes of inputs whose names avoid the new digest. -/
def Keeps : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] mat Γ H E (r : Rec p π) x γ v, p.Ok →
  let r' := r.after mat Γ H E x γ v
  ((∀ d, ∀ m ∈ r.1.get d, r'.1.get d = some m) ∧ (∀ sid i d, i ∈ p.C → ∀ w ∈ r.1.wires sid i d, r'.1.wires sid i d = some w) ∧
    r.2.named ⊆ r'.2.named ∧ (∀ y ∈ r.2.log, y ∈ r'.2.log) ∧ (r.2.bad → r'.2.bad)) ∧
  (Wf mat Γ H E r.1 r.2 → Ready r.1 x → ¬ r'.2.bad → Wf mat Γ H E r'.1 r'.2) ∧
  ∀ y : In p π, (∀ d ∈ x.digest v, x ∉ r.1.seen → d ∉ y.names) → r.1.route y = r'.1.route y
/-- Routes are one to one, and so are the parcels behind headers. -/
def OneToOne : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] mat Γ H E (c : Core p π) (G : Ghost p π), p.Ok → Wf mat Γ H E c G →
  (∀ x x' y y', c.route x = some y → c.route x' = some y' → y.1 = y'.1 → x = x') ∧
  ∀ sid i d d' w, c.wires sid i d = some w → c.wires sid i d' = some w → d = d'
def router : (x : Service p.N π ⊕ In p π) → Rec p π →
    Prog ((Service p.N π ⊕ Keyed.In p π.bare) ⊕ In p π) (Two (Two Service.Reply Keyed.In.Out) In.Out) (Two Service.Reply In.Out x × Rec p π)
  | .inl x, r => (·, r) <$> call (R := Two (Two Service.Reply Keyed.In.Out) In.Out) (.inl (.inl x))
  | .inr x, r => noteG mat Γ H E (fun c x => match c.route x with
    | some y => cast y.2 <$> call (R := Two (Two Service.Reply Keyed.In.Out) In.Out) (.inl (.inr y.1))
    | none => call (R := Two (Two Service.Reply Keyed.In.Out) In.Out) (.inr x)) x r
/-- One random oracle is two, joined by routes, until a new digest was named before. -/
def Reroutes : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] mat Γ H E (α : Type) (z : Seeds p.N π) (P : Code p π α) (Q : ℕ)
  (φ : α → Prop), p.Ok → P.Calls Sum.isRight Q → Q ≤ 2 ^ 250 →
  mean (lawWith (lazily In.law (svc z)) P (.empty, fun _ => none)) (fun r => ind (φ r.1)) ≤
  mean (lawWith (lazily In.law (lazily Keyed.In.law (svc z))) (P.serve (router mat Γ H E) Rec.empty) ((.empty, fun _ => none), fun _ => none))
    (fun r => ind (φ r.1.1 ∧ ¬ r.1.2.2.bad)) + .ofReal (clashes p Q)
/-- The lock and the number of the opening read no share. -/
def Shaped (Γ : Suite) : Prop := ∀ (p : Setup) H E n s1 τ (task : Task p) (V : View p),
  ((program Γ H E n s1 τ task).run V).2 = ((program Γ H E n 0 0 task).run V).2 ∧
    opens (program Γ H E n s1 τ task) V = opens (program Γ H E n 0 0 task) V
/-- On fixed tables the extractor and the game below run as the parties with typed inputs do. -/
def Follows (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] enc (enc₀ : Keyed.Text p π.bare → Bytes)
  mat H E (𝒜 : Adversary p π) (NG N : ℕ) (g : Tables p π) (z z' : Seeds p.N π), p.Ok → Function.Injective enc → Function.Injective enc₀ →
  z'.id = z.id → (∀ i, (z'.kem i).1 = (z.kem i).1) →
  mean (lawWith (host1 mat Γ H E g z) (served enc mat Γ H E 𝒜 z.public) (.empty, Rec.empty))
    (fun r => ind (Won H E NG N r.1.1 r.1.2 ∧ ¬ r.2.2.2.bad)) ≤
  mean (lawWith (host2 Γ H E enc₀ g z) ((𝒜 z.public).serve (respond z' enc mat Γ H E) ⟨⟨[], [], []⟩, .empty, [], ∅, none, []⟩)
    (⟨[], [], []⟩, .empty))
    (fun r => ind (WonBelow H E NG N ((r.1.2.core.label r.1.1.1).getD ⟨fun _ => none, ⟨∅, fun _ => none, []⟩, 0, 0⟩, r.1.1.2) r.2.1))
def Counts : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] enc mat Γ H E (𝒜 : Adversary p π) (Q a : ℕ),
  (∀ k, (𝒜 k).Calls Sum.isLeft Q ∧ (𝒜 k).Calls Sum.isRight a) →
  Keyed.Counted (extractor enc mat Γ H E 𝒜) ((p.N + 1) * (Q + 3 * a)) ((p.N + 3) * a)
end Gyre.Keyed.Typed
