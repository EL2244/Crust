import Gyre.Records.Quantum.Statement.Claims
import Gyre.Keyed.Quantum.Statement.Stays
/-! # The solvers of `Below` are quantum circuits

Each solver is named code around the adversary's own circuit, as in `Gyre.Keyed.Quantum.Statement.Stays`. The circuit keeps the adversary's queries
and layers, answers a query by at most `k` values of private oracles, and adds at most `c` classical calls of them for each move. `Joins` states that
each term of `Below` is the advantage of such a circuit, and `ByCircuits` gives the bound in these terms. The figures below are for `2^10` parties,
committees of up to 25 members with bounds up to 8, `2^24` rows, `2^64` processes, `2^30` link keys, `a = 2^60` moves and `q = h = 2^96`. What the counts
leave out:

* Size of a value. A value of a private oracle may be a stream or a column of a pad, a `Long` of `2^25` field elements. The online forger answers
  a query by at most 5 values, one of them long, so in the usual model a query costs 10 queries in 10 layers (`Quantum.Unrolls`), and 2 for the
  parties over the service. A move of parts fetches a whole column for each place that it reads.
* Parties against members. Private calls are counted by all parties and not by committees. Honest code hashes each objection that the adversary
  lists among all parties, and the proof bounds a group by `p.N`. So `spent` is `2^37`, moves cost `2^97` calls, and the count in `Joins` is `2^98.8`
  (`CountSizes`), below `10 q = 2^99.3`. Among `2^20` parties it is `2^108.6`. A count by committees would give about `2^28` pads for a move (estimated,
  not proved).
* Draws, state and work are free in `Stays`. The named code draws all link keys and `2^35.6` links in its first step, and the coins of all processes,
  `2^91.2` field elements, whatever `a` is. Honest code looks for each hidden key among all links. The code around the parties sets the mark of
  `Givers.marked` by linear algebra on what a newcomer reads, with no further call. No claim ties `procs` or `slots` to `a`.
* Reads of state. A routine reads the solver's state in superposition: the dealings, the opened and disclosed batches, and the programmed streams,
  `rows + 16` values for each address and member. Without a memory that can be read in superposition, a scan at each query costs about `2^189` bit
  operations (estimated), near the `2^192` of ML-DSA-65's own level.
* Private oracles. They are random functions on infinite domains, which `Quantum.Unaided` does not remove. So the assumptions are read for
  algorithms that hold an independent random oracle. In practice a PRF that is secure against quantum queries stands in their place. Put in term
  by term, its advantage comes `2 NG (2 N + 1)` times for the keys and `2^36.6` times for the identity keys and links. With a key of 256 bits,
  a generic search makes the first void from `NG N = 2^56` on, and puts the second above `2^-26`, over the `2^-28` that `Statement/Prices` gives for the
  links (both estimated). So `Gyre.Prf.Records` makes the exchange before the sums, with `NG` terms under the root and 2 outside.
* Signing and decapsulation. These are counted by committees: `(p.T + 1) a` and `p.T a` are `2^64.7`, above the usual cap of `2^64` queries. They stay
  under it for `a ≤ 2^59`. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Quantum
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay circuit Stays Plainly played)
open Gyre.Engine (stockLayer mlweLayer codeLayer AtMost privately)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- The replies to the adversary of the typed game. -/
abbrev RT (p : Setup) (π : Primitives) : In p π ⊕ Move p π → Type := Two In.Out fun _ => Sent p π
/-- The replies of the late game. -/
abbrev RL (κ : Late.Kinds p) : Late.In κ ⊕ Late.Move κ → Type := Two Late.In.Out fun _ => Late.Reply κ
variable [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)
/-- The code of `simulator`. -/
def simLayer : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Seeds p.N π) (RL (kinds p π)) (Digest × Bytes × Sig) :=
  ⟨Seeds p.N π × Mem p π, Side p π, Side.Out, Side.law, fun z => pure (z.public, z, .empty),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> respond s.1 enc mat gyre H E x s.2, fun a _ => pure a⟩
/-- The code that draws the seeds and runs `Late.toOnline`. -/
def lateLayer (g N : ℕ) : Layer (Seeds p.N π) (RL (kinds p π)) (Digest × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig) :=
  ⟨(Online.Key × Public p.N π × Late.Draws (kinds p π)) × Late.State (kinds p π) × Late.Script (kinds p π) × ℕ, Late.In (kinds p π),
    Late.In.Out, Late.In.law,
    fun pk => closed (seeds π) >>= fun z => (fun ω => (z, (pk, z.public, ω), ⟨[], [], [], [], [], []⟩, [], 0)) <$> sample (unif (Late.Draws (kinds p π))),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Late.answer (format mat s.1.2.1) gyre H E (Late.planted gyre H E g N s.1.1.1.1 s.1.1.2 fun x =>
      let d : Vec 6 Fq := fun k => x.1.getD k 0
      openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) s.1.2.2 x s.2,
    fun a _ => pure a.2⟩
/-- A pad as one value: its key, batch, group, block and ends. -/
abbrev Column (p : Setup) := Option Key × Digest × Digest × Fin (p.N + 1) × ℕ × ℕ
/-- The private oracles of the simulator and of the late game. -/
abbrev Both (p : Setup) (π : Primitives) := Side p π ⊕ Late.In (kinds p π)
abbrev Both.Out : Both p π → Type := Two Side.Out Late.In.Out
/-- Their values, and a column of a pad. -/
abbrev Wide.Out : Both p π ⊕ Column p → Type := Two Both.Out fun _ => Long
/-- A value of a pad is read from its column, and the last column is kept. -/
def cached {G : Type} {RG : G → Type} : (y : G ⊕ Both p π) → Option (Column p × Long) →
    Prog (G ⊕ Both p π ⊕ Column p) (Two RG Wide.Out) (Two RG Both.Out y × Option (Column p × Long))
  | .inl y, s => (·, s) <$> call (R := Two RG Wide.Out) (.inl y)
  | .inr (.inr (.pad k sid d u i l)), s => let a : Column p := (k, sid, d, u.1, i, l)
    (s.filter (·.1 = a)).elim ((fun v => (v u.2, some (a, v))) <$> call (R := Two RG Wide.Out) (.inr (.inr a))) fun w => pure (w.2 u.2, s)
  | .inr y, s => (·, s) <$> call (R := Two RG Wide.Out) (.inr (.inl y))
/-- The program with its reads of pads taken from columns. -/
def gathered {G γ : Type} {RG : G → Type} (c : Prog (G ⊕ Both p π) (Two RG Both.Out) γ) := Prod.fst <$> c.serve cached none
/-- The code of `online`, with pads as columns. -/
def onlineLayer (g N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig) :=
  let L := (simLayer enc mat H E).comp (lateLayer mat H E g N)
  ⟨L.σ, Both p π ⊕ Column p, Wide.Out, fun | .inl y => L.ν y | .inr _ => unif Long,
    fun pk => gathered (L.first pk), fun x s => gathered (L.host x s), fun a s => gathered (L.last a s)⟩
/-- The rule for winning of `Givers.client`, on the last state and the mark. -/
def ruling (NG N : ℕ) (y : (Digest × Bytes × Sig) × State p π × Prop) : Prog Empty Nil Prop := let s := y.2.1
  match s.disk.find? (·.1.name = y.1.1) with
  | some (k, _) => do pure (((← accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (k.rho, E k.rho) k.t) y.1.2.1 y.1.2.2) ∧ k.fit ∧
      (∀ x ∈ s.first, x.root = k.root → ¬ x.breaks) ∧ ¬ s.Excused k.root y.1.2.1 ∧ s.born.length ≤ NG ∧ (s.first.map (·.count)).sum ≤ N) ∨ y.2.2)
  | none => pure y.2.2
/-- The code of `Givers.client`. -/
def clientLayer (NG N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop :=
  ⟨Public p.N π × State p π × Prop, In p π, In.Out, In.law, fun k => pure (k, k, ⟨[], [], [], [], []⟩, False),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Givers.marked enc mat gyre H E s.1 x s.2, fun a s => closed (ruling H E NG N (a, s.2))⟩
/-- Classical calls of private oracles in one move of the online forger. A move of parts has at most `2 ^ 24` places, and each costs at most the digest of its
group and a pad for each other member of the group. -/
def spent (p : Setup) : ℕ := 2 ^ 27 * (p.N + 1) + 16 * busy p
/-- The forger of the online game and the parties over the service stay quantum, with 5 values and 1 value for each query. The four
solvers are code around them. -/
def StaysQuantum : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (NG N L : ℕ), let W := World.plain H E
  (∀ g, Stays Sum.isLeft (online enc mat H E g N) (onlineLayer (p := p) (π := π) enc mat H E g N) 5 (spent p)) ∧
  Stays Sum.isLeft (Givers.client enc mat gyre H E NG N) (clientLayer (p := p) (π := π) enc mat H E NG N) 1 (busy p) ∧
  Plainly (Online.toStock W L) ∧ (∀ τ, Plainly fun B => Function.uncurry (Online.toMlwe W false L B τ)) ∧
  (∀ i, Plainly fun B : Client p.N π => forger p.C B i) ∧ ∀ i l, Plainly fun B : Client p.N π => distinguisher p.C B i l
/-- Against `a` moves, each forger of the stock signer asks for at most `N` signatures, where `N` bounds the attempts that open in all.
A forger of identity signatures asks for at most `(p.T + 1) a` signatures, and a distinguisher for at most `p.T a` decapsulations. -/
def Asks : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (𝒜 : Adversary p π) (NG N L a : ℕ),
  (∀ k, Law.Calls Sum.isRight (𝒜 k) a) → let B := Givers.client enc mat gyre H E NG N 𝒜
  (∀ g pk, (Online.toStock (.plain H E) L (online enc mat H E g N 𝒜) pk).Calls Sum.isRight N) ∧
  (∀ i vk, Law.Calls Sum.isRight (forger p.C B i vk) ((p.T + 1) * a)) ∧
  ∀ i l x, Law.Calls Sum.isRight (distinguisher p.C B i l x) (p.T * a)
/-- How `forger` answers a call of the parties, with its key and its seeds. -/
def forgerHost [Inhabited π.sig.Sig] (i : Party p) (k : Seeds p.N π × π.sig.PK) (w : Service p.N π) (u : Book p.N π × Option (Bytes × π.sig.Sig)) :
    Prog (Empty ⊕ Bytes) (Two Nil fun _ : Bytes => Option π.sig.Sig) (w.Reply × Book p.N π × Option (Bytes × π.sig.Sig)) :=
  (fun y => (y.1, y.2, u.2 <|> match w with
    | .verify j m t => if j = i ∧ π.checks k.2 m t ∧ (i, m) ∉ u.1.signed then some (m, t) else none
    | _ => none)) <$> serveWith (Q := Empty ⊕ Bytes) (R := Two Nil fun _ : Bytes => Option π.sig.Sig) p.C True False k.1
    (fun j m => if j ≠ i then closed (π.sig.sign (k.1.id j).2 m) else if u.2.isSome then pure none
      else call (R := Two Nil fun _ => Option π.sig.Sig) (Sum.inr m))
    (fun l c => pure (π.opens (k.1.kem l).2 c)) w u.1
/-- The code of `forger`. -/
def forgerLayer [Inhabited π.sig.Sig] (i : Party p) : Layer (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop π.sig.PK
    (Two Nil fun _ : Bytes => Option π.sig.Sig) (Bytes × π.sig.Sig) :=
  codeLayer (fun vk => (fun z₀ : Seeds p.N π => (({ z₀ with id := Function.update z₀.id i (vk, (z₀.id i).2) } : Seeds p.N π), vk)) <$> closed (seeds π))
    (·.1.public) (Book.empty, none) (forgerHost i) fun _ r => pure (r.2.2.getD ([], default))
/-- How `distinguisher` answers a call of the parties, with its seeds. -/
def distinguisherHost (l : Slot π) (z : Seeds p.N π) (w : Service p.N π) (b : Book p.N π) :
    Prog (Empty ⊕ π.kem.CT) (Two Nil fun _ : π.kem.CT => Option Key) (w.Reply × Book p.N π) :=
  serveWith p.C True True z (fun j m => closed (π.sig.sign (z.id j).2 m))
    (fun j c => if j = l then (·.getD 0) <$> call (R := Two Nil fun _ => Option Key) (Sum.inr c) else pure (π.opens (z.kem j).2 c)) w b
/-- The code of `distinguisher`. -/
def distinguisherLayer (i : Tag π.seats) (l : Slot π) : Layer (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop (π.kem.EK × π.kem.CT × Key)
    (Two Nil fun _ : π.kem.CT => Option Key) Prop :=
  codeLayer (fun x => closed (seeds (n := p.N) π) >>= fun z₀ => (fun fresh : Tag π.seats → π.kem.CT × Key => ({ z₀ with
      kem := Function.update z₀.kem l (x.1, (z₀.kem l).2)
      link := fun a b => if b ≠ l then z₀.link a b else if a = i then x.2 else fresh a
      uniform := fun a b => if (a, b) = (i, l) then x.2.2 else if toLex (a, b) < toLex (i, l) then z₀.uniform a b
        else if b = l then (fresh a).2 else (z₀.link a b).2 } : Seeds p.N π)) <$> closed (each (π.seats * 2) fun _ => π.kem.encaps x.1))
    (·.public) Book.empty (distinguisherHost l) fun _ r => pure r.1
/-- Each term of `Below` for a quantum adversary is the advantage of a circuit that keeps its queries and layers, with private values
and signing or decapsulation queries counted. -/
def Joins : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E
  (A : Quantum.Attacker (Public p.N π) (In p π ⊕ Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := spent p * (a + 2) + 5 * h; let m := busy p * (a + 2) + h
  let on g := onlineLayer (p := p) (π := π) enc mat H E g N; let cl := clientLayer (p := p) (π := π) enc mat H E NG N
  let B := Givers.client enc mat gyre H E NG N A.shadow
  (∀ g, W.euf65 true L (Online.toStock W L (online enc mat H E g N A.shadow)) = W.euf65 true L (played (β' := Bytes × Sig) A (on g) (stockLayer H E L pure) n) ∧
    (circuit A (on g) (stockLayer H E L pure) n).Caps (privately _ _) 5 q d n ∧ ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A (on g) (stockLayer H E L pure) n k) N) ∧
  (∀ g τ, W.mlwe65 (Online.toMlwe W false L (online enc mat H E g N A.shadow) τ) =
      W.mlwe65 (Function.curry (played A (on g) (mlweLayer H E L false τ) n)) ∧
    (circuit A (on g) (mlweLayer H E L false τ) n).Caps (privately _ _) 5 q d n) ∧
  (∀ i, π.sig.euf Env.closed (forger p.C B i) = π.sig.euf Env.closed (played A cl (forgerLayer i) m) ∧
    (circuit A cl (forgerLayer i) m).Caps (privately _ _) 1 q d m ∧ ∀ k, AtMost Sum.isRight (played A cl (forgerLayer i) m k) ((p.T + 1) * a)) ∧
  ∀ i l, π.kem.cca Env.closed (distinguisher p.C B i l) = π.kem.cca Env.closed (played A cl (distinguisherLayer i l) m) ∧
    (circuit A cl (distinguisherLayer i l) m).Caps (privately _ _) 1 q d m ∧
    ∀ x, AtMost Sum.isRight (played A cl (distinguisherLayer i l) m x) (p.T * a)
/-- The bound of `AgainstQuantum` with the circuits of `Joins` in its terms. -/
def ByCircuits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E
  (A : Quantum.Attacker (Public p.N π) (In p π ⊕ Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  Fair p π enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := spent p * (a + 2) + 5 * h; let m := busy p * (a + 2) + h
  let on g := onlineLayer (p := p) (π := π) enc mat H E g N; let cl := clientLayer (p := p) (π := π) enc mat H E NG N
  chance p.C False (Givers.client enc mat gyre H E NG N A.shadow) ≤ ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (played A cl (forgerLayer i) m) +
    ∑ y : Tag π.seats × Slot π, π.kem.cca Env.closed (played A cl (distinguisherLayer y.1 y.2) m) + 2 * π.seats * π.slots * π.failure +
    rooted p π a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a)
      (∑ g ∈ range NG, (W.euf65 true L (played (β' := Bytes × Sig) A (on g) (stockLayer H E L pure) n) +
        ∑ τ ∈ range N, W.mlwe65 (Function.curry (played A (on g) (mlweLayer H E L false τ) n))) +
      NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299))
/-- The counts of `Joins` and `Asks` among `2^10` parties with committees of up to 25 members, against `2^60` moves and `2^96` classical calls: the
private calls of the online forger's circuit and of the parties', and the signatures and decapsulations that the solvers ask for. -/
def CountSizes : Prop := ∀ (p : Setup) (a h : ℕ), p.N ≤ 2 ^ 10 → p.T = 25 → a ≤ 2 ^ 60 → h ≤ 2 ^ 96 →
  spent p * (a + 2) + 5 * h ≤ 2 ^ 99 ∧ busy p * (a + 2) + h ≤ 2 ^ 97 ∧ (p.T + 1) * a ≤ 2 ^ 65 ∧ p.T * a ≤ 2 ^ 65
end Gyre.Records.Typed.Lifted
