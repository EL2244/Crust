import Aggregate.Statement.Inner
/-! # Planting at a random set of addresses

`TwoLayer` plants the trapdoor at the address of one honest key, and so pays the hiding of the digest and the inner game
once for each of the `U` honest keys. Here the reductions plant at a random set of honest addresses, each kept with chance
`ϱ`. With chance at least `ϱ (1 - ϱ)^(min W U - 1)` the set holds the address of the forged pair and no other of the at most
`W` addresses that its digest sums. Then the trapdoor decodes as before. The scheme does not change.

**Where it helps.** The loss is never under `min W U` (`Rates`), and about `e` times that at the best rate. So the bound
gains on these two terms only above about `e W` keys. There are still `U` forgers, and each pays a further factor. `W` is
the most places of any digest in a submission that passes, so it follows the longest list that a verifier admits. The
built scheme meets this premise (`Covers`) at 4,032, where `Built.SetOnDemand` states the bound.

**What it assumes.** The inner game becomes a game on sets: the challenger plants at all places that the player names.
It holds the game at one place as a case (`Contains`). No converse is known, and a toy game on sets is easier by the size of the
set. So the saving on this term lies in the stronger premise. Its support is `Meaning`: beside a wide trapdoor, the three events of the game at one place
bound it, taken at a table that is planted at all places of the set. So inner proofs must be sound at such tables, as
they are if they are sound at each table. The reduction's player draws keys and set before the adversary runs, with
coins that do not read the keys. For trees the game on sets is not tied to the tree game.

**What it costs.** An entry of the table now depends on whether its address is in the set. So each reduction makes all
keys and coins before the first read, and keeps about `ϱ U` addresses. The reductions here draw the digest's table
whole, and `Statement.OnDemand` has the form for classical adversaries that read it by calls, and `Statement.Readers` for
quantum ones. -/
noncomputable section
namespace Aggregate.RandomSet
open Classical Common Function Form Finset
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

/-! ## Sets of planted places -/
/-- Each place of the list is kept if its own coin shows `true`. A place that stands twice is decided once. -/
def thin (coin : PMF Bool) : List Place → PMF (Finset Place)
  | [] => pure ∅
  | α :: l => do let P ← thin coin l; pure (if ← coin then insert α P else P.erase α)
variable (D) in
/-- The table, shifted at each place of `P`. -/
def shifts (P : Finset Place) : Equiv.Perm D.Table := (P.toList.map D.shift).prod
variable (D) in
/-- A shift changes the entry of its own place alone, and a digest over `s` reads the entries of `s` alone. -/
def Local : Prop :=
  (∃ σ : Place → D.Entry → D.Entry, ∀ α T, D.shift α T α = σ α (T α) ∧ ∀ β ≠ α, D.shift α T β = T β) ∧
  ∀ T T' s, (∀ β ∈ s, T β = T' β) → ∀ d, (∀ X, D.Opens T s d X → D.Opens T' s d X) ∧ ∀ K, D.decode K T s d = D.decode K T' s d
/-- The pair's place is planted, and no other place of its digest is. -/
def Alone (P : Finset Place) (o : F.Sub) (e : Γ.PK × Bytes) : Prop :=
  F.place o e ∈ P ∧ ∀ β ∈ F.cover o e, β ∈ P → β = F.place o e

/-! ## The inner game on sets -/
variable (F) in
/-- A player names a set of places, and goes on as a `Form.Player`. -/
structure Player where
  State : Type
  names : Closed (Finset Place × State)
  plays : State → D.Trapdoor → D.Table → F.Salt → Prog F.List' (fun _ => F.Salt) (Option F.Candidate)
/-- The probability that the player's candidate meets `win`. The view `h` names the candidate's own place. -/
def Player.wins (Z : Player F) (win : Finset Place → F.Held → F.Candidate → Prop) : ℝ := chance do
  let (P, z) ← Z.names
  let (K, T₀) ← sample D.world
  let T := shifts D P T₀
  let s₀ ← sample (unif F.Salt)
  let (out, lists) ← (Z.plays z K T s₀).serve (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) []
  pure (∃ y ∈ out, win P ⟨F.place y.sub y.pair, K, T, s₀, lists⟩ y)
/-- The outer relation holds, the pair's place is alone in the set, and the digest decodes to no valid signature. -/
def inner (Z : Player F) : ℝ := Z.wins fun P h y => y.Passes h ∧ Alone P y.sub y.pair ∧
  ¬ Valid Γ y.pair.1 y.pair.2 (decoded h.trapdoor h.table y.sub y.wit y.pair)

/-! ## The reductions, each of which runs the machine once -/
variable [Fintype Place] (M : F.Machine U) (addr : Γ.PK → Place) (coin : PMF Bool)
/-- The random set of honest addresses. -/
def picks (pk : Fin U → Γ.PK) : PMF (Finset Place) := thin coin (List.ofFn fun u => addr (pk u))
/-- The first forged pair whose place is alone in the set. -/
def target (r : F.Run U) (P : Finset Place) (pk : Fin U → Γ.PK) : Option (Fin U × Γ.PK × Bytes) :=
  (List.finRange U ×ˢ F.asserts r.sub).find? fun y => r.Forges pk y.1 y.2 ∧ Alone P r.sub y.2
/-- The test on tables. -/
def tester (T₀ : D.Table) : Closed Prop := do
  let keys ← each U fun _ => Γ.keygen
  let P ← sample (picks addr coin (pub keys))
  let T := shifts D P T₀
  let s₀ ← sample (unif F.Salt)
  let r ← play M keys T s₀
  pure ((target r P (pub keys)).isSome ∧ F.proof.rel (F.stmt T s₀ r.sub) r.wit)
/-- The forger puts its key at `u` and its address into the set. -/
def forger [Inhabited Γ.Sig] (u : Fin U) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let made ← inside (each U fun _ => Γ.keygen)
  let keys := update made u (pk, (made u).2)
  let P := insert (addr pk) (← sample (picks addr coin (pub keys)))
  let (K, T₀) ← sample D.world
  let T := shifts D P T₀
  let r ← play M keys T (← sample (unif F.Salt)) (sign := fun i m =>
    if i = u then call (Sum.inr m) else inside (Γ.sign (keys i).2 m))
  pure ((target r P (pub keys)).elim default fun y => (y.2.2, decoded K T r.sub r.wit y.2))
/-- The player makes all keys and the set, and hands over the extracted witness. -/
def player : Player F where
  State := (Fin U → Γ.PK × Γ.SK) × Finset Place
  names := do let keys ← each U fun _ => Γ.keygen; let P ← sample (picks addr coin (pub keys)); pure (P, keys, P)
  plays z _ T s₀ := do
    let r ← play M z.1 T s₀ (salt := call)
    pure ((target r z.2 (pub z.1)).map fun y => ⟨r.sub, r.wit, y.2⟩)

/-! ## The theorems -/
/-- The loss, at the rate `ϱ`. -/
def loss (ϱ : ℝ) (W U : ℕ) : ℝ := 1 / (ϱ * (1 - ϱ) ^ (min W U - 1))
/-- The chance that the coin shows `true`. -/
abbrev rate : ℝ := (coin true).toReal
variable (F) in
/-- A pair's place is the address of its key, and its digest sums at most `W` places, its own among them. -/
def Covers (W : ℕ) : Prop := (∀ o e, F.place o e = addr e.1) ∧
  ∀ h (y : F.Candidate), y.Passes h → F.place y.sub y.pair ∈ F.cover y.sub y.pair ∧ #(F.cover y.sub y.pair) ≤ W
/-- **Two layers, with a random set.** One test and one inner game are paid `loss` times, and each of the `U` forgers
`loss * ϱ` times. -/
def TwoLayer [Inhabited Γ.Sig] : Prop := ∀ W, Covers F addr W → 0 < rate coin → rate coin < 1 →
  advantage M ≤ unextracted M + loss (rate coin) W U * (D.gap (tester M addr coin) + inner (player M addr coin)) +
    loss (rate coin) W U * rate coin * ∑ u, Γ.euf .closed (forger M addr coin u)
/-- For `c ≥ 1` and `c W > 1`, at the rate `1 / (c W)` the loss is at most `c W e^(1/c)`, and each forger pays at most `e^(1/c)`. At each rate the loss is
at least `min W U`, and each forger pays at least 1. -/
def Rates : Prop := ∀ W U : ℕ, (∀ c : ℝ, 1 ≤ c → 1 < c * W →
  loss (1 / (c * W)) W U ≤ c * W * Real.exp (1 / c) ∧ loss (1 / (c * W)) W U * (1 / (c * W)) ≤ Real.exp (1 / c)) ∧
  ∀ ϱ, 0 < ϱ → ϱ < 1 → (min W U : ℕ) ≤ loss ϱ W U ∧ 1 ≤ loss ϱ W U * ϱ
/-- A forger asks for no more signatures than the machine, and the player for no more salts. -/
def Counts [Inhabited Γ.Sig] : Prop := ∀ n,
  ((∀ pk T s, (M pk T s).Calls (· matches .sign ..) n) → ∀ u pk, (forger M addr coin u pk).Calls (·.isRight) n) ∧
  ((∀ pk T s, (M pk T s).Calls (· matches .register _) n) →
    ∀ z K T s, ((player M addr coin).plays z K T s).Calls (fun _ => true) n)
variable (F)
/-- The inner game is the case of one place. -/
def Contains : Prop := ∀ Z : F.Player (Option F.Candidate),
  Form.inner Z = inner ⟨Z.State, (fun z => ({z.1}, z.2)) <$> Z.names, Z.plays⟩
/-- A faithful layer below the outer proof gives the premise, at the digest's limit. -/
def CoversFaithful : Prop := ∀ L : F.Layers, L.Faithful → (∀ o e, F.place o e = addr e.1) → Covers F addr D.limit
variable {F} in
/-- The event of `Form.Layers.unsound`: the inner verifier accepts a digest that no valid signatures open. -/
def FalseProof (L : F.Layers) (h : F.Held) (y : InnerStmt Γ D × L.Pf) : Prop := L.accepts h.public y.1 y.2 ∧
  ¬ ∃ X, D.Opens h.table y.1.places y.1.digest X ∧
    ∀ β ∈ y.1.places, Valid Γ (y.1.signer β).1 (y.1.signer β).2 (F.unpack (y.1.signer β).1 (y.1.signer β).2 (X β))
/-- **Meaning.** For a local digest that binds under narrow trapdoors and a faithful layer, a winner meets a wide trapdoor, or makes an accepted inner proof of
a false statement, a collision or a false fold, as in
`Aggregate.Meaning`, where the layers are free too. If the outer relation holds the digest relation itself, only a wide
trapdoor lets it win. -/
def Meaning : Prop := ∀ (Z : Player F) narrow, Local D → D.Binds narrow →
  (∀ L : F.Layers, L.Faithful → inner Z ≤ D.wide narrow + (Z.wins (fun _ h y => y.Passes h ∧ FalseProof L h (L.below y)) +
    (Z.wins (fun _ h y => y.Passes h ∧ L.Collides (L.clash h.public y)) +
      Z.wins fun _ h y => y.Passes h ∧ L.Misfolds (L.fold h.public y)))) ∧
  (F.Faithful → inner Z ≤ D.wide narrow)
end Aggregate.RandomSet
