import Gyre.Records.Statement.Reader
import Common.Tools.Coupled
import Common.Tools.OracleTable
/-! # The record of names, and the worlds between the two games -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The digest in the last 64 bytes. -/
def lastDigest (rest : Bytes) : Digest := Party.Bridge.digestOf (rest.drop (rest.length - 64))
/-- The digests whose meanings an input reads. A list with a meaning has at most `p.T` entries. The digests in the headers of a first view
are named when their challenges are read. -/
def In.names : In p π → Finset Digest
  | .mask _ _ _ sid .. | .kappa _ sid .. | .stream _ sid .. | .half _ sid .. | .tagKey _ sid .. => {sid}
  | .tag _ sid _ _ y => {sid, y} | .pad _ sid _ _ d _ | .give _ _ sid d .. => {sid, d} | .coin d => {d}
  | .hash (.purpose _ origin parent ..) => {origin, parent} | .hash (.record u _) | .hash (.link u _) => {u}
  | .hash (.task job who k next) =>
    insert who (k.toFinset ∪ next.toFinset ∪ match job with | .keygen _ => ∅ | .sign name .. | .reshare name _ => {name})
  | .hash (.given task sid V d) => {task, sid, V} ∪ (d.take p.T).toFinset | .hash (.approval a _) => {a.1, a.2}
  | .hash (.list task L _) => insert task ((L.take p.T).map (·.2.1)).toFinset
  | .hash (.gamma sid _ d) => insert sid (d.take p.T).toFinset
  | .hash (.first sid _ rest) => {sid, lastDigest rest}
  | .hash (.next V _) | .hash (.group V _) => {V} | .hash (.name sid V k) | .hash (.statement _ sid V k) => {sid, V, k} | _ => ∅
theorem unread_inj {r r' : ℕ} {n n' : Unread} (h : Nat.pair r (Nat.pair n.1 n.2) = Nat.pair r' (Nat.pair n'.1 n'.2)) : n = n' := by
  simp only [Nat.pair_eq_pair] at h; exact Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2)
/-- The inputs that change the record. -/
def In.loud : In p π → Bool | .hash _ | .nonce .. => true | _ => false
/-- The named digests, each hashed input with its digest and number, and whether a new digest was named before. -/
structure Ghost (p : Setup) (π : Primitives) where (named : Finset Digest) (log : List (In p π × Digest × ℕ)) (bad : Prop)
variable [Inhabited π.kem.CT] [Inhabited π.kem.EK]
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
/-- The numbers and digests of the headers whose challenges are read before a first view is hashed. -/
def Core.due (c : Core p π) (sid : Digest) (L : List ℕ) (rest : Bytes) : List (ℕ × List Digest) :=
  ((c.parse sid L rest).elim [] fun y => (everyone y.1.1.com).filterMap fun i => (y.2.1 i).map fun k => (num y.1.1.com i, k.digests)).take p.T
def counter (k : ℕ) : Wire p π.bare := ⟨false, (default : π.kem.CT), 0, 0, fun t => (k / q ^ t.val : ℕ)⟩
/-- The meanings that one digest alone has: all of them, since a task names its records. -/
def Meaning.unique (_ : Meaning p π) : Prop := True
variable (pub : Public p.N π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- One small step on the record. -/
def Rec.after (r : Rec p π) (x : In p π) (γ : ℕ → Ext Fq) (v : x.Out) : Rec p π := (r.1.after pub mat Γ H E x γ v, r.2.step r.1 x v)
def noteG {Q : Type} {R : Q → Type} (back : Core p π → (x : In p π) → Prog Q R x.Out) (x : In p π) (r : Rec p π) :
    Prog Q R (x.Out × Rec p π) := (expand r.1 x).serve (fun y r => (fun v => (v, r.after pub mat Γ H E y.1 y.2 v)) <$> back r.1 y.1) r
/-- What holds of the record while no new digest was named before. -/
structure Wf (c : Core p π) (G : Ghost p π) : Prop where
  seen : ∀ x, x ∈ c.seen ↔ ∃ d k, (x, d, k) ∈ G.log
  one : ∀ x d k d' k', (x, d, k) ∈ G.log → (x, d', k') ∈ G.log → d = d' ∧ k = k'
  lt : ∀ x d k, (x, d, k) ∈ G.log → k < c.seen.length ∧ d ∈ G.named ∧ d ≠ 0 ∧ x.names ⊆ G.named
  zero : 0 ∈ G.named
  apart : ∀ x d k x' k', (x, d, k) ∈ G.log → (x', d, k') ∈ G.log → x = x'
  spec : ∀ x d k, (x, d, k) ∈ G.log → (∃ γ, c.get d = (c.sized k).meaning pub mat Γ H E γ x) ∨
    ∃ n i task ek, x = .nonce n i task ek ∧ ∀ m ∈ c.get d, m = .nonce n i task ek
  source : ∀ y ∈ c.means, c.get y.1 = some y.2 ∧ ∃ x k, (x, y.1, k) ∈ G.log
  inj : ∀ d d' m, m.unique → c.get d = some m → c.get d' = some m → d = d'
  batch : ∀ d d' b, c.batch d = some b → c.batch d' = some b → d = d'
  number : ∀ d d' n i j e i' j' e', c.get d = some (.nonce n i j e) → c.get d' = some (.nonce n i' j' e') → d = d'
  sighted : ∀ sid n d e k, (.hash (.gamma sid n d), e, k) ∈ G.log → ∀ b ∈ c.batch sid, ∀ i ∈ member b.1.com n, i ∈ p.C →
    (c.wires sid i d).isSome
  before : ∀ sid L rest e k, (.hash (.first sid L rest), e, k) ∈ G.log → ∀ y ∈ c.due sid L rest, In.hash (.gamma sid y.1 y.2) ∈ c.seen
  entry : ∀ k sid i d w, c.entries[k]? = some ((sid, i, d), w) → i ∈ p.C ∧
    (∃ b ∈ c.batch sid, i ∈ b.1.com.members ∧ In.hash (.gamma sid (num b.1.com i) d) ∈ c.seen) ∧
    c.wires sid i d = some w ∧ w = fun l => if l = i then some (counter k) else if l ∈ p.C then none else c.wire sid i d l
  short : c.entries.length ≤ 2 ^ 300
  index : ∀ x d k x' d', (x, d, k) ∈ G.log → (x', d', k) ∈ G.log → x = x'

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
abbrev Tables (p : Setup) (π : Primitives) := ((x : Records.In p π.bare) → x.Out) × ((x : In p π) → x.Out)
/-- The value of an input under fixed tables. -/
def val (g : Tables p π) (c : Core p π) (x : In p π) : x.Out := match c.route x with
  | some y => c.turn x (cast y.2 (g.1 y.1))
  | none => g.2 x
/-- A program of small steps under fixed tables. -/
def steps (g : Tables p π) {α : Type} : Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) α → Rec p π → α × Rec p π
  | .ret a, r => (a, r)
  | .draw l k, r => steps g (k l.support_nonempty.some) r
  | .ask y k, r => steps g (k (val g r.1 y.1)) (r.after pub mat Γ H E y.1 y.2 (val g r.1 y.1))
/-- The record after a call under fixed tables. -/
def Rec.next (g : Tables p π) (r : Rec p π) (x : In p π) : Rec p π := (steps pub mat Γ H E g (expand r.1 x) r).2
/-- The parties with typed inputs, on routed tables. -/
def host1 (g : Tables p π) (z : Seeds p.N π) : (x : Service p.N π ⊕ In p π) → Book p.N π × Rec p π →
    PMF (Two Service.Reply In.Out x × Book p.N π × Rec p π)
  | .inl x, s => (svc z x s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => .pure (val g s.2.1 x, s.1, s.2.next z.public mat Γ H E g x)
/-- The seeds of the game below. -/
def lower (z : Seeds p.N π) : Seeds p.N π.bare := ⟨fun _ => ((), ()), z.kem, z.link, z.uniform⟩
/-- The book of the game below once all corrupt parties are enrolled. -/
def enrolled : Book p.N π.bare := ⟨fun i => if i ∈ p.C then some () else none, [], [], []⟩
variable (enc₀ : Records.Text p π.bare → Bytes)
/-- The game below the extractor, on fixed tables. -/
def host2 (g : Tables p π) (z : Seeds p.N π) : (x : (Records.In p π.bare ⊕ Records.Move p π.bare) ⊕ In p π) →
    Records.State p π.bare × Book p.N π.bare → PMF (Under p π x × Records.State p π.bare × Book p.N π.bare) :=
  fixedly g.2 (under (fixedly g.1 (svc (lower z))) (Records.answer enc₀ Γ H E))
def Accepts (rho : Rho) (t : Vec 6 Fq) (m : Bytes) (σ : Sig) : Prop :=
  fixed (fun _ => ()) (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (rho, E rho) t) m σ) = .pure True
def Won (NG N : ℕ) (y : Digest × Bytes × Sig) (s : State p π) : Prop := ∃ k ∈ s.disk.find? (·.1.name = y.1),
  Accepts H E k.1.rho k.1.t y.2.1 y.2.2 ∧ k.1.fit ∧ (∀ x ∈ s.first, x.root = k.1.root → ¬ x.breaks) ∧ ¬ s.Excused k.1.root y.2.1 ∧
    s.born.length ≤ NG ∧ (s.first.map (·.count)).sum ≤ N
def WonBelow (NG N : ℕ) (y : Label p π.bare × Bytes × Sig) (s : Records.State p π.bare) : Prop :=
  Accepts H E y.1.bare.key.1 y.1.bare.key.2 y.2.1 y.2.2 ∧ (∃ i, (s.stored i y.1).isSome) ∧ y.1.bare.Fit ∧ s.Protects y.1.root ∧
    ¬ s.Excused y.1.root y.2.1 ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N
/-- The name that the extractor returns when a digest has no meaning. -/
def junk : Label p π.bare := Core.blank (none, 0, ⟨∅, 0, 0, 0⟩) ⟨0, ⟨∅, 0, 0, 0⟩, fun _ => (default : π.kem.EK)⟩

/-! ## The steps -/
/-- A small step is in order if the challenges of the headers in a first view have been read. -/
def Ready (c : Core p π) : In p π → Prop
  | .hash (.first sid L rest) => ∀ y ∈ c.due sid L rest, In.hash (.gamma sid y.1 y.2) ∈ c.seen | _ => True
/-- The record only grows, stays well formed, and keeps the routes of inputs whose names avoid the new digest. -/
def Keeps : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] pub mat Γ H E (r : Rec p π) x γ v,
  let r' := r.after pub mat Γ H E x γ v
  ((∀ d, ∀ m ∈ r.1.get d, r'.1.get d = some m) ∧ (∀ sid i d, i ∈ p.C → ∀ w ∈ r.1.wires sid i d, r'.1.wires sid i d = some w) ∧
    r.2.named ⊆ r'.2.named ∧ (∀ y ∈ r.2.log, y ∈ r'.2.log) ∧ (r.2.bad → r'.2.bad)) ∧
  (Countable π.sig.PK → Wf pub mat Γ H E r.1 r.2 → Ready r.1 x → ¬ r'.2.bad → Wf pub mat Γ H E r'.1 r'.2) ∧
  ∀ y : In p π, (∀ d ∈ x.digest v, x ∉ r.1.seen → d ∉ y.names) → r.1.route y = r'.1.route y ∧ r.1.turn y = r'.1.turn y
/-- Routes are one to one, and so are the parcels behind headers. -/
def OneToOne : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] pub mat Γ H E (c : Core p π) (G : Ghost p π),
  Wf pub mat Γ H E c G →
  (∀ x x' y y', c.route x = some y → c.route x' = some y' → y.1 = y'.1 → x = x') ∧
  ∀ sid i d d' w, c.wires sid i d = some w → c.wires sid i d' = some w → d = d'
def router : (x : Service p.N π ⊕ In p π) → Rec p π →
    Prog ((Service p.N π ⊕ Records.In p π.bare) ⊕ In p π) (Two (Two Service.Reply Records.In.Out) In.Out) (Two Service.Reply In.Out x × Rec p π)
  | .inl x, r => (·, r) <$> call (R := Two (Two Service.Reply Records.In.Out) In.Out) (.inl (.inl x))
  | .inr x, r => noteG pub mat Γ H E (fun c x => match c.route x with
    | some y => (c.turn x ∘ cast y.2) <$> call (R := Two (Two Service.Reply Records.In.Out) In.Out) (.inl (.inr y.1))
    | none => call (R := Two (Two Service.Reply Records.In.Out) In.Out) (.inr x)) x r
/-- One random oracle is two, joined by routes, until a new digest was named before. -/
def Reroutes : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] pub mat Γ H E (α : Type) (z : Seeds p.N π) (P : Code p π α) (Q : ℕ)
  (φ : α → Prop), Countable π.sig.PK → P.Calls Sum.isRight Q → Q ≤ 2 ^ 250 →
  mean (lawWith (lazily In.law (svc z)) P (.empty, fun _ => none)) (fun r => ind (φ r.1)) ≤
  mean (lawWith (lazily In.law (lazily Records.In.law (svc z))) (P.serve (router pub mat Γ H E) Rec.empty) ((.empty, fun _ => none), fun _ => none))
    (fun r => ind (φ r.1.1 ∧ ¬ r.1.2.2.bad)) + .ofReal (clashes p Q)
/-- The lock and the number of the opening read no share. -/
def Shaped (Γ : Suite) : Prop := ∀ (p : Setup) H E n (s1 : Vec 5 Fq) τ (task : Reshare.Kind p) (V : View p),
  ((program Γ H E n s1 τ task).run V).2 = ((program Γ H E n (0 : Vec 5 Fq) 0 task).run V).2 ∧
    opens (program Γ H E n s1 τ task) V = opens (program Γ H E n (0 : Vec 5 Fq) 0 task) V
/-- On fixed tables the extractor and the game below run as the parties with typed inputs do. -/
def Follows (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] enc (enc₀ : Records.Text p π.bare → Bytes)
  mat H E (𝒜 : Adversary p π) (NG N : ℕ) (g : Tables p π) (z z' : Seeds p.N π), Blind p → Countable π.sig.PK → Function.Injective enc →
  Function.Injective enc₀ → z'.id = z.id →
  mean (lawWith (host1 mat Γ H E g z) (served enc mat Γ H E 𝒜 z.public) (.empty, Rec.empty))
    (fun r => ind (Won H E NG N r.1.1 r.1.2 ∧ ¬ r.2.2.2.bad)) ≤
  mean (lawWith (host2 Γ H E enc₀ g z) ((𝒜 z.public).serve (respond z' enc mat Γ H E) ⟨⟨[], [], []⟩, .empty, [], [], []⟩)
    (⟨[], [], [], []⟩, enrolled))
    (fun r => ind (WonBelow H E NG N ((r.1.2.core.label r.1.1.1).getD junk, r.1.1.2) r.2.1))
def Counts : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] enc mat Γ H E (𝒜 : Adversary p π) (Q a : ℕ),
  (∀ k, (𝒜 k).Calls Sum.isLeft Q ∧ (𝒜 k).Calls Sum.isRight a) →
  Records.Counted (extractor enc mat Γ H E 𝒜) ((p.T + 1) * (Q + 3 * a)) (p.N + 5 * a)
end Gyre.Records.Typed
