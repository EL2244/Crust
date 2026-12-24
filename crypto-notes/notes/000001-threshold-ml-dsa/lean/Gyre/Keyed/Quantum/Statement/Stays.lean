import Gyre.Keyed.Quantum.Statement.Claims
import Gyre.Engine.Statement.Quantum
import Gyre.Engine.Statement.QuantumStock
/-! # The solvers of `Below` are quantum circuits

Each solver is named code around the adversary's own circuit: the layers `onlineLayer` and `clientLayer` below, and after them
`stockLayer`, `mlweLayer`, `forgerLayer` and `distinguisherLayer`, which have no oracle of their own. The circuit keeps the
adversary's queries and layers, answers a query by at most `k` values of private oracles, and adds at most `c` classical calls of them
for each move. `Joins` states that each term of `Below` is the advantage of such a circuit, and `ByCircuits` gives the bound in these terms. What these counts leave out:

* Size of a value. A value of a private oracle may be a stream or a column of a pad, a `Long` of `2^25` field elements (92 MiB). The
  online forger answers a query by at most 5 values, so in the usual model a query costs 10 queries in 10 layers (`Quantum.Unrolls`),
  and 2 for the parties over the service. A move of parts reads pads place by place with the partners inside, so it fetches a whole
  column for each place it reads; `2^27 busy` bounds its private calls in a move, `2^39.5` at 25 parties. So the count of private
  calls in `Joins` is `2^103.5` at 17 of 25 with `a = 2^64`, above `10 q = 2^99.3` at `q = 2^96` (`CountSizes` bounds it by `2^104`). Counted
  in field elements, the circuit reads about `2^121` by queries and `2^128.5` by moves there (estimated). A PRF that is read by position computes
  only what is read.
* Draws, state and work are free in `Stays`: a layer that draws a whole table and answers from its state meets it with `k = c = 0`. The
  named code draws the coins of all `procs` processes in its first step, `(rows + 16)(f + 1)` elements each, `2^87.2` at 17 of 25 with
  `procs = 2^64` and `rows = 2^20`, whatever `a` is, and keeps the late game's log, which no step reads. No claim ties `procs` to `a`.
* Reads of state. A routine reads the solver's state in superposition: the list of processes, the opened batches, the late game's
  disclosed batches and the programmed streams of shown batches, `rows + 16` values for each address and member. Without a memory
  that can be read in superposition, a scan at each query costs about `2^186` bit operations (estimated) at 17 of 25 with `a = procs = 2^64`,
  `rows = 2^20` and `q = 2^96`, against `2^168` for the addresses alone and about `2^192` for ML-DSA-65's own level, so little margin is
  left.
* Private oracles. They are random functions on infinite domains, which `Quantum.Unaided` does not remove. So the assumptions are
  read for algorithms that hold an independent random oracle, as `Gyre.Engine.Statement.Quantum` reads them. In practice a PRF that is
  secure against quantum queries stands in their place. Put in term by term, its advantage comes once for each term, twice for a
  term that is a difference of two runs (MLWE, IND-CCA), and doubled under the root: `2 NG (2 N + 1) + 595` times at 17 of 25
  with 8 corrupt parties, and `2 NG (2 N + 1) + 1275` with none. With `N` near `2^60` and a key of 256 bits, a generic search on
  `2^103.5` calls makes that void (estimated), so `Gyre.Prf.Links` makes the exchange before the sums: `NG` terms under the root and 2 outside. Tables of limited
  independence on `10 q` points and one for each private call, with capped lengths, would cost about `2^207` products at 17 of 25 (estimated).
* Signing and decapsulation. `Asks` counts the signatures of the stock signer, and the signatures and decapsulations that an
  identity forger or a distinguisher asks for: at most `(p.N + 1) a` and `p.N a` among `p.N` parties. At 25 parties and `a = 2^64`
  these are about `2^68.7` (`CountSizes` bounds them by `2^69`), above the usual cap of `2^64` queries; they stay under it for `a ≤ 2^59`.
  One test asks for up to `p.N` of each. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Quantum
open scoped BigOperators
variable {p : Setup} {π : Primitives}

section Shared
variable {I Q α I' Q' α' J G β : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type}
/-- The adversary's own circuit inside the code of `L` and of `L'`, cut after `n` classical calls of private oracles. -/
def circuit [Nonempty β] (A : Attacker I Q R α) (L : Layer I R α I' R' α') (L' : Layer I' R' α' J RG β) (n : ℕ) :=
  (A.through (L.comp L')).trimmed (privately _ _) (Classical.arbitrary β) n
/-- Under each layer `L'` with no oracle of its own, the reduction `F` on an adversary with `M` classical moves acts as that circuit. A
query costs `k` values of private oracles, and a move costs `c` classical ones. -/
def Stays (o : Q → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α') (L : Layer I R α I' R' α') (k c : ℕ) : Prop :=
  ∀ (J G β : Type) (RG : G → Type) [Nonempty β] (L' : Layer I' R' α' J RG β), IsEmpty L'.Z → ∀ (A : Attacker I Q R α) q d h M,
    A.Caps o 1 q d h → Sends o A.shadow M → let n := c * (M + 2) + k * h
    (circuit A L L' n).Caps (privately _ _) k q d n ∧
      ∀ j, Same (L'.run (F A.shadow) j) (aside (L.comp L').ν ((circuit A L L' n).shadow j))
end Shared

/-- The replies to the adversary of the typed game. -/
abbrev RT (p : Setup) (π : Primitives) : In p π ⊕ Move p π → Type := Two In.Out fun _ => Sent p π
/-- The replies of the late game. -/
abbrev RL (κ : Late.Kinds p) : Late.In κ ⊕ Late.Move κ → Type := Two Late.In.Out fun _ => Late.Reply κ
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)
/-- The code of `simulator`. -/
def simLayer : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) Unit (RL (kinds p π)) (Digest × Bytes × Sig) :=
  ⟨Seeds p.N π × Mem p π, Side p π, Side.Out, Side.law, fun _ => closed (seeds π) >>= fun z => pure (z.public, z, .empty),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> respond s.1 enc mat gyre H E x s.2, fun a _ => pure a⟩
/-- The code of `Late.toOnline`. -/
def lateLayer {κ : Late.Kinds p} (F : Late.Format κ) (g N : ℕ) : Layer Unit (RL κ) (κ.Digest × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig) :=
  ⟨(Online.Key × Late.Draws κ) × Late.State κ × Late.Script κ × ℕ, Late.In κ, Late.In.Out, Late.In.law,
    fun pk => (fun ω => ((), (pk, ω), ⟨[], [], [], [], []⟩, [], 0)) <$> sample (unif (Late.Draws κ)),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Late.answer F gyre H E (Late.planted gyre H E g N s.1.1.1.1 s.1.1.2 fun x =>
      let d : Vec 6 Fq := fun k => x.1.getD k 0
      openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) s.1.2 x s.2,
    fun a _ => pure a.2⟩
/-- A pad as one value: its key, batch, group, block and ends. -/
abbrev Column (p : Setup) := Option Key × Digest × Digest × Fin (p.N + 1) × Party p × Party p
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
  let L := (simLayer enc mat H E).comp (lateLayer H E (format mat) g N)
  ⟨L.σ, Both p π ⊕ Column p, Wide.Out, fun | .inl y => L.ν y | .inr _ => unif Long,
    fun pk => gathered (L.first pk), fun x s => gathered (L.host x s), fun a s => gathered (L.last a s)⟩
/-- The rule for winning of `client`. -/
def ruling (NG N : ℕ) (y : (Digest × Bytes × Sig) × State p π) : Prog Empty Nil Prop :=
  if y.2.forged then pure True else match y.2.disk.find? (·.name = y.1.1) with
    | some k => do pure ((← accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (k.rho, E k.rho) k.t) y.1.2.1 y.1.2.2) ∧
      #p.C + #{j | (j, (k.rho, k.t), y.1.2.1) ∈ y.2.approved} < p.T ∧ y.2.born.length ≤ NG ∧ (y.2.first.map (·.2.2.2)).sum ≤ N)
    | none => pure False
/-- The code of `client`. -/
def clientLayer (NG N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop :=
  ⟨Public p.N π × State p π, In p π, In.Out, In.law, fun k => pure (k, k, ⟨∅, none, [], [], [], [], false⟩),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> answer enc mat gyre H E s.1 x s.2, fun a s => closed (ruling H E NG N (a, s.2))⟩
/-- `F` is the code of a layer with no oracle of its own. -/
def Plainly {I Q α J G β : Type} {R : Q → Type} {RG : G → Type} (F : (I → Prog Q R α) → J → Prog G RG β) : Prop :=
  ∃ L : Layer I R α J RG β, IsEmpty L.Z ∧ ∀ B, L.run B = F B
/-- The forger of the online game and the parties over the service stay quantum, with 5 values and 1 value for each query. The four
solvers are code around them. -/
def StaysQuantum : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E (NG N L : ℕ), let W := World.plain H E
  (∀ g, Stays Sum.isLeft (online enc mat H E g N) (onlineLayer (p := p) (π := π) enc mat H E g N) 5 (2 ^ 27 * busy p)) ∧
  Stays Sum.isLeft (client enc mat gyre H E NG N) (clientLayer (p := p) (π := π) enc mat H E NG N) 1 (busy p) ∧
  Plainly (Online.toStock W L) ∧ (∀ τ, Plainly fun B => Function.uncurry (Online.toMlwe W false L B τ)) ∧
  (∀ i, Plainly fun B : Client p.N π => forger p.C B i) ∧ ∀ i l, Plainly fun B : Client p.N π => distinguisher p.C B i l
/-- The circuit run with its private oracles drawn lazily. -/
def played {β' : Type} [Nonempty β'] {I Q α I' Q' α' J G : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} (A : Attacker I Q R α)
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' J RG β') (n : ℕ) (j : J) : Prog G RG β' := aside (L.comp L').ν ((circuit A L L' n).shadow j)
/-- Against `a` moves, each forger of the stock signer asks for at most `N` signatures, where `N` bounds the attempts that open in all.
A forger of identity signatures asks for at most `(p.N + 1) a` signatures, and a distinguisher for at most `p.N a` decapsulations. -/
def Asks : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E (𝒜 : Adversary p π) (NG N L a : ℕ),
  (∀ k, Law.Calls Sum.isRight (𝒜 k) a) → let B := client enc mat gyre H E NG N 𝒜
  (∀ g pk, (Online.toStock (.plain H E) L (online enc mat H E g N 𝒜) pk).Calls Sum.isRight N) ∧
  (∀ i vk, Law.Calls Sum.isRight (forger p.C B i vk) ((p.N + 1) * a)) ∧
  ∀ i l x, Law.Calls Sum.isRight (distinguisher p.C B i l x) (p.N * a)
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
def distinguisherHost (l : Party p) (z : Seeds p.N π) (w : Service p.N π) (b : Book p.N π) :
    Prog (Empty ⊕ π.kem.CT) (Two Nil fun _ : π.kem.CT => Option Key) (w.Reply × Book p.N π) :=
  serveWith p.C True True z (fun j m => closed (π.sig.sign (z.id j).2 m))
    (fun j c => if j = l then (·.getD 0) <$> call (R := Two Nil fun _ => Option Key) (Sum.inr c) else pure (π.opens (z.kem j).2 c)) w b
/-- The code of `distinguisher`. -/
def distinguisherLayer (i l : Party p) : Layer (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop (π.kem.EK × π.kem.CT × Key)
    (Two Nil fun _ : π.kem.CT => Option Key) Prop :=
  codeLayer (fun x => closed (seeds (n := p.N) π) >>= fun z₀ => (fun fresh : Fin p.N → π.kem.CT × Key => ({ z₀ with
      kem := Function.update z₀.kem l (x.1, (z₀.kem l).2)
      link := fun a b => if b ≠ l then z₀.link a b else if a = i then x.2 else fresh a
      uniform := fun a b => if (a, b) = (i, l) then x.2.2 else if toLex (a, b) < toLex (i, l) then z₀.uniform a b
        else if b = l then (fresh a).2 else (z₀.link a b).2 } : Seeds p.N π)) <$> closed (each p.N fun _ => π.kem.encaps x.1))
    (·.public) Book.empty (distinguisherHost l) fun _ r => pure r.1
/-- Each term of `Below` for a quantum adversary is the advantage of a circuit that keeps its queries and layers, with private values
and signing or decapsulation queries counted. -/
def Joins : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E
  (A : Attacker (Public p.N π) (In p π ⊕ Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := 2 ^ 27 * busy p * (a + 2) + 5 * h; let m := busy p * (a + 2) + h
  let on g := onlineLayer (p := p) (π := π) enc mat H E g N; let cl := clientLayer (p := p) (π := π) enc mat H E NG N
  let B := client enc mat gyre H E NG N A.shadow
  (∀ g, W.euf65 true L (Online.toStock W L (online enc mat H E g N A.shadow)) = W.euf65 true L (played (β' := Bytes × Sig) A (on g) (stockLayer H E L pure) n) ∧
    (circuit A (on g) (stockLayer H E L pure) n).Caps (privately _ _) 5 q d n ∧ ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A (on g) (stockLayer H E L pure) n k) N) ∧
  (∀ g τ, W.mlwe65 (Online.toMlwe W false L (online enc mat H E g N A.shadow) τ) =
      W.mlwe65 (Function.curry (played A (on g) (mlweLayer H E L false τ) n)) ∧
    (circuit A (on g) (mlweLayer H E L false τ) n).Caps (privately _ _) 5 q d n) ∧
  (∀ i, π.sig.euf Env.closed (forger p.C B i) = π.sig.euf Env.closed (played A cl (forgerLayer i) m) ∧
    (circuit A cl (forgerLayer i) m).Caps (privately _ _) 1 q d m ∧ ∀ k, AtMost Sum.isRight (played A cl (forgerLayer i) m k) ((p.N + 1) * a)) ∧
  ∀ i l, π.kem.cca Env.closed (distinguisher p.C B i l) = π.kem.cca Env.closed (played A cl (distinguisherLayer i l) m) ∧
    (circuit A cl (distinguisherLayer i l) m).Caps (privately _ _) 1 q d m ∧
    ∀ x, AtMost Sum.isRight (played A cl (distinguisherLayer i l) m x) (p.N * a)
/-- The bound of `AgainstQuantum` with the circuits of `Joins` in its terms. -/
def ByCircuits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E
  (A : Attacker (Public p.N π) (In p π ⊕ Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ),
  p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := 2 ^ 27 * busy p * (a + 2) + 5 * h; let m := busy p * (a + 2) + h
  let on g := onlineLayer (p := p) (π := π) enc mat H E g N; let cl := clientLayer (p := p) (π := π) enc mat H E NG N
  chance p.C False (client enc mat gyre H E NG N A.shadow) ≤ ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (played A cl (forgerLayer i) m) +
    ∑ y ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (played A cl (distinguisherLayer y.1 y.2) m) + #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure +
    rooted p a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a)
      (∑ g ∈ range NG, (W.euf65 true L (played (β' := Bytes × Sig) A (on g) (stockLayer H E L pure) n) +
        ∑ τ ∈ range N, W.mlwe65 (Function.curry (played A (on g) (mlweLayer H E L false τ) n))) +
      NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299))
/-- The counts of `Joins` and `Asks` at 25 parties, against `2^64` moves and `2^96` classical calls: the private calls of the online
forger's circuit and of the parties', and the signatures and decapsulations that the identity forgers and distinguishers ask for. -/
def CountSizes : Prop := ∀ (p : Setup) (a h : ℕ), p.N = 25 → a ≤ 2 ^ 64 → h ≤ 2 ^ 96 →
  2 ^ 27 * busy p * (a + 2) + 5 * h ≤ 2 ^ 104 ∧ busy p * (a + 2) + h ≤ 2 ^ 97 ∧ (p.N + 1) * a ≤ 2 ^ 69 ∧ p.N * a ≤ 2 ^ 69
end Gyre.Keyed.Typed.Lifted
