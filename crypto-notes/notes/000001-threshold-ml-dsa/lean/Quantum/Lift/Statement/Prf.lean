import Quantum.Lift.Statement.Lift
import Common.Hops.Statement.Layers
import Common.Hardness
/-! # A keyed function in place of a reduction's private random oracles

A reduction may keep random oracles of its own, which a quantum adversary reads in superposition. If their domain is infinite, no
table of limited independence stands for them. A keyed family of functions does, at the price of its advantage as a PRF against
quantum queries. The distinguisher is named: it is the adversary's circuit inside the reduction, inside the code of the game that the
reduction plays. One term is due for each game, and a decision problem is two games, of which the second enters with the sign turned.
A search for a key of 256 bits gains about `T^2 / 2^256` in `T` steps, so a sum over `2^64` games is void from `T = 2^96` on. So the exchange belongs in the first game
below the layer that holds the oracles. Later reductions apply to the keyed layer, which has no oracle left.

How to read the term.
* It says something only at a named family with a short key. A family whose key is the whole table has the term 0 (`Witness/Prf`). `FromPrf`
  ends in `Common.prf` at a uniform key. The family calls no oracle, so it is an assumption of its own beside a random `H`.
* The counts bound queries and not time. The distinguisher holds the code of the layer and the game, and meets the environment `E`. With
  costly code the term is near 1 for each short key, so no premise can bound it for all circuits with given counts.
* A slot of the distinguisher is a routine of `k` calls. In the usual model this is `2 k q` queries in `2 k d` layers (`InSingles`), where the values have
  codes in one finite group. A keyed solver evaluates the family as often, in superposition. -/
noncomputable section
namespace Quantum
open Classical Common
variable {Q G H Z Z' I J K α β γ : Type} {R : Q → Type} {RG : G → Type} {RH : H → Type} {W : Z → Type}

/-- Marks the calls of private oracles. -/
abbrev ownCalls (G Z : Type) : G ⊕ Z → Bool := Sum.elim (fun _ => false) fun _ => true
/-- Code as a layer with no oracle of its own. -/
def Code.layer (c : Code I R α J RG β) : Layer I R α J RG β :=
  let up {γ : Type} (u : Prog G RG γ) := u.via fun a => call (R := Two RG fun _ : Empty => Unit) (.inl a)
  ⟨c.σ, Empty, fun _ => Unit, fun _ => .pure (), fun j => up (c.first j), fun x s => up (c.host x s), fun a s => up (c.last a s)⟩
/-- A family of functions on the points `Z`, with the distribution of its key. -/
structure Family (W : Z → Type) where (κ : Type) (key : PMF κ) (value : κ → (z : Z) → W z)
/-- The signed advantage of `D` in telling random oracles with the distributions `ν` from the family under a random key. -/
def Family.gap (F : Family W) (E : Env G RG) (ν : (z : Z) → PMF (W z)) (D : Prog (G ⊕ Z) (Two RG W) Prop) : ℝ :=
  E.Pr (aside ν D) - E.Pr (sample F.key >>= fun k => fixSide (F.value k) D)
/-- The same family, on the points of a layer that stands inside code. -/
def Family.inCode (F : Family W) : Family (Two W fun _ : Empty => Unit) := ⟨F.κ, F.key, fun k => fun | .inl z => F.value k z | .inr _ => ()⟩
/-- The layer draws a key, and computes each value that it read from a private oracle. -/
def keyed (L : Layer I R α J RG β) (F : Family L.V) : Layer I R α J RG β := Code.layer ⟨F.κ × L.σ,
  fun j => sample F.key >>= fun k => (fun y => (y.1, k, y.2)) <$> fixSide (F.value k) (L.first j),
  fun x s => (fun r => (r.1, s.1, r.2)) <$> fixSide (F.value s.1) (L.host x s.2), fun a s => fixSide (F.value s.1) (L.last a s.2)⟩
/-- The distinguisher: the circuit `A` inside the layer and the game `c`, cut after `n` classical calls of the challenge. -/
def teller (A : Attacker I Q R α) (L : Layer I R α J RG β) (c : Code J RG β Unit RH Prop) (n : ℕ) :=
  (A.through (L.comp c.layer)).trimmed (ownCalls _ _) False n
/-- Its advantage against the family. -/
def told (E : Env H RH) (A : Attacker I Q R α) (L : Layer I R α J RG β) (F : Family L.V) (c : Code J RG β Unit RH Prop) (n : ℕ) : ℝ :=
  F.inCode.gap E (L.comp c.layer).ν ((teller A L c n).shadow ())

/-- Let the layer answer each query by at most `k` values of its private oracles, and pass none on (`Beside` drops this limit). In each game `c`, the keyed layer does as well up to the
advantage of the distinguisher, which has the adversary's queries and layers. Under each layer with no oracle, the keyed layer around the
adversary is a circuit that holds no oracle and calls none in its routines; the cut in `C` is idle and keeps the form that users name. On each path, dead
branches included, it makes no more calls below. -/
def Keyed : Prop := ∀ (I J Q G α β : Type) (R : Q → Type) (RG : G → Type) (L : Layer I R α J RG β) (F : Family L.V),
  (∀ (A : Attacker I Q R α) o q d h k, A.Caps o 1 q d h → Law.Pointwise o (ownCalls _ _) k L.host →
    (∀ (H : Type) (RH : H → Type) (E : Env H RH) (c : Code J RG β Unit RH Prop) n, (L.comp c.layer).Own o (ownCalls _ _) A.shadow n →
      (teller A L c (n + k * h)).Caps (ownCalls _ _) k q d (n + k * h) ∧
      E.Pr (c.run (L.run A.shadow) ()) = E.Pr (c.run ((keyed L F).run A.shadow) ()) + told E A L F c (n + k * h)) ∧
    ∀ (K H γ : Type) (RH : H → Type) (L' : Layer J RG β K RH γ) b n, IsEmpty L'.Z →
      let C := (A.through ((keyed L F).comp L')).trimmed (ownCalls _ _) b n
      IsEmpty ((keyed L F).comp L').Z ∧ C.Caps (ownCalls _ _) 0 q d n ∧
        ∀ i, Same (L'.run ((keyed L F).run A.shadow) i) (aside ((keyed L F).comp L').ν (C.shadow i))) ∧
  ∀ P j c n, (L.run P j).Calls c n → ((keyed L F).run P j).Calls c n
/-- The same where the layer and the game also pass queries on to oracles below, which `a` marks. The term is then the family's advantage against a
distinguisher that reads these oracles in superposition too, which has a meaning where `E` is `Tabled` at `a`. The keyed layer keeps the premises of `Lift`, and each count of its own calls below. -/
def Beside : Prop := ∀ (I J Q G α β : Type) (R : Q → Type) (RG : G → Type) (L : Layer I R α J RG β) (F : Family L.V) o,
  (∀ (A : Attacker I Q R α) q d h k (H : Type) (RH : H → Type) (E : Env H RH) (c : Code J RG β Unit RH Prop) (a : H → Bool) n,
    let mark : H ⊕ (L.comp c.layer).Z → Bool := Sum.elim a fun _ => true
    A.Caps o 1 q d h → Law.Pointwise o mark k (L.comp c.layer).host → (L.comp c.layer).Own o mark A.shadow n →
    let D := (A.through (L.comp c.layer)).trimmed mark False (n + k * h)
    D.Caps mark k q d (n + k * h) ∧ E.Pr (c.run (L.run A.shadow) ()) =
      E.Pr (c.run ((keyed L F).run A.shadow) ()) + F.inCode.gap E (L.comp c.layer).ν (D.shadow ())) ∧
  ∀ a : G → Bool, (∀ k, Law.Pointwise o (Sum.elim a fun _ => true) k L.host →
      Law.Pointwise o (Sum.elim a fun _ => true) k (keyed L F).host) ∧
    ∀ m P n, L.Own o (Sum.elim a m) P n → (keyed L F).Own o (Sum.elim a fun _ => true) P n

/-! ## Values from blocks of one type -/
/-- The family that codes a point by `e` and turns the value there into a value of the point's own type. -/
def Family.mapped {W' : Z' → Type} (F : Family W') (e : Z → Z') (m : (z : Z) → W' (e z) → W z) : Family W :=
  ⟨F.κ, F.key, fun k z => m z (F.value k (e z))⟩
/-- The code that reads a point in this way. -/
def reading {W' : Z' → Type} (e : Z → Z') (m : (z : Z) → W' (e z) → W z) : Code I (Two RG W) α I (Two RG W') α :=
  ⟨Unit, fun i => pure (i, ()), fun
    | .inl y, _ => (·, ()) <$> call (R := Two RG W') (.inl y)
    | .inr z, _ => (fun v => (m z v, ())) <$> call (R := Two RG W') (.inr (e z)), fun a _ => pure a⟩
/-- Let the code of points be one to one, and let each map give the point's distribution exactly. Then a distinguisher for the mapped family is
one for the family below, with the same advantage and counts. The code and the maps run in superposition at each query. No map from bytes is exact
for a uniform field element, short secret or challenge, since their counts have odd factors: `Close` prices the rest. A block may be as long as a value needs. -/
def Blocks : Prop := ∀ (G Z Z' : Type) (RG : G → Type) (W : Z → Type) (W' : Z' → Type) (F : Family W') (e : Z → Z')
  (m : (z : Z) → W' (e z) → W z) (ν : (z : Z) → PMF (W z)) (ν' : (z : Z') → PMF (W' z)) (E : Env G RG)
  (D : Attacker Unit (G ⊕ Z) (Two RG W) Prop) (a : G → Bool) j q d n, Function.Injective e → (∀ z, (ν' (e z)).map (m z) = ν z) →
  D.Caps (Sum.elim a fun _ => true) j q d n → let D' := D.inside (reading e m)
  D'.Caps (Sum.elim a fun _ => true) j q d n ∧ (F.mapped e m).gap E ν (D.shadow ()) = F.gap E ν' (D'.shadow ())
/-- A sampler that is only close to its distribution, beside random oracles with finite values or with nothing below. Masses that differ by a
share `δ` either way cost `2 D δ`, and a share `ε` of foreign values costs `8 D² ε`, where `D = 2 j q + n`. -/
def Close : Prop := (∀ (G Z : Type) (RG : G → Type) (W : Z → Type) [∀ y, Fintype (RG y)] [∀ z, Fintype (W z)] (μ : (y : G) → PMF (RG y))
    (F : Family W) (ν ν' : (z : Z) → PMF (W z)) (A : Attacker Unit (G ⊕ Z) (Two RG W) Prop) j q d n, A.Caps (fun _ => true) j q d n →
    let D : ℝ := 2 * j * q + n; let moved := |F.gap (.random μ) ν' (A.shadow ()) - F.gap (.random μ) ν (A.shadow ())|
    (∀ δ, 0 ≤ δ → (∀ z v, |(ν' z v).toReal - (ν z v).toReal| ≤ δ * (ν z v).toReal) → moved ≤ 2 * D * δ) ∧
    ∀ ε, 0 ≤ ε → (∀ z v, (1 - ε) * (ν z v).toReal ≤ (ν' z v).toReal) → moved ≤ 8 * D ^ 2 * ε) ∧
  ∀ μ p, Env.closed.Pr p = (Env.random μ).Pr p
/-- The samplers, on the points of a layer that stands inside code. -/
def samplers {Y : Type} (m : (z : Z) → Y → W z) : (z : Z ⊕ Empty) → Y → Two W (fun _ => Unit) z | .inl z => m z | .inr z => z.elim
/-- The whole way to a PRF `f` with a uniform key in `K`, points in `X` and blocks in `Y`, beside random oracles or with nothing below (`Close`). Let `D₀` be
the distinguisher of `Beside` with all oracles below marked, so that `n` counts their calls too, or that of `Keyed` with nothing below. Its term is the
advantage in the game of `Common.prf`, with the sign turned, of the circuit that reads blocks, up to the samplers' share. The last clause serves a
sampler that cuts a tail and so misses values, where the two before it are void. That circuit queries in superposition, so the assumption is security against quantum queries. `K` is the reader's to name. -/
def FromPrf : Prop := ∀ (I J Q G H α β K X Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (R : Q → Type) (RG : G → Type)
  (RH : H → Type) [∀ y, Fintype (RH y)] (μ : (y : H) → PMF (RH y)) (E : Env H RH) (L : Layer I R α J RG β) [∀ z, Fintype (L.V z)]
  (f : K → X → Y) (e : L.Z → X) (m : (z : L.Z) → Y → L.V z) (c : Code J RG β Unit RH Prop)
  (D₀ : Attacker Unit (H ⊕ (L.comp c.layer).Z) (Two RH (L.comp c.layer).V) Prop) (a : H → Bool) (k q d n : ℕ),
  (∀ p, E.Pr p = (Env.random μ).Pr p) → (∀ y, a y) → Function.Injective e → D₀.Caps (Sum.elim a fun _ => true) k q d n →
  let F : Family fun _ : X => Y := ⟨K, unif K, f⟩
  let D := D₀.inside (reading (W' := fun _ : X => Y) (Sum.elim e Empty.elim) (samplers m))
  let off := |(F.mapped e m).inCode.gap E (L.comp c.layer).ν (D₀.shadow ()) + prf E (fun k x => pure (f k x)) (D.shadow ())|
  D.Caps (Sum.elim a fun _ => true) k q d n ∧
  (∀ δ : ℝ, 0 ≤ δ → (∀ z v, |((unif Y).map (m z) v).toReal - (L.ν z v).toReal| ≤ δ * (L.ν z v).toReal) → off ≤ 2 * (2 * k * q + n) * δ) ∧
  (∀ ε : ℝ, 0 ≤ ε → (∀ z v, (1 - ε) * (L.ν z v).toReal ≤ ((unif Y).map (m z) v).toReal) → off ≤ 8 * (2 * k * q + n) ^ 2 * ε) ∧
  ∀ ε : ℝ, 0 ≤ ε → (∀ z v, (1 - ε) * ((unif Y).map (m z) v).toReal ≤ (L.ν z v).toReal) → off ≤ 8 * (2 * k * q + n) ^ 2 * ε
/-- The distinguisher in the usual model: single queries, with the same advantage, if the values have one-to-one codes in a finite group. -/
def InSingles : Prop := ∀ (G Z V : Type) (RG : G → Type) (W : Z → Type) [Fintype V] [AddCommGroup V] (F : Family W) ν (E : Env G RG)
  (D : Attacker Unit (G ⊕ Z) (Two RG W) Prop) (a : G → Bool) (enc : (x : G ⊕ Z) → Two RG W x → V) j q d n,
  let mark : G ⊕ Z → Bool := Sum.elim a fun _ => true
  Tabled E a → (∀ x, mark x → Function.Injective (enc x)) → D.Caps mark j q d n → let D' := D.unrolled mark enc j
  D'.Meets mark (Once mark enc) (2 * j * q) (2 * j * d) n ∧ F.gap E ν (D.shadow ()) = F.gap E ν (D'.shadow ())
/-- At a uniform key and uniform values the term is that of `Common.prf`, so `InSingles` gives the published game with single queries. -/
def Tied : Prop := ∀ (G K X Y : Type) (RG : G → Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env G RG) (f : K → X → Y) D,
  (⟨K, unif K, f⟩ : Family fun _ : X => Y).gap E (fun _ => unif Y) D = - prf E (fun k x => pure (f k x)) D
end Quantum
