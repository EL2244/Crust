import GyreHelped.Engine.Witness.Relay.Program
/-! # What the relay's proofs speak of

When all parties follow the protocol and the coordinator relays, each helper's tape holds its points of fixed polynomials
(`tapePoly`), read from the streams of the game's table between honest parties and from the corrupt parties' table elsewhere
(`Own.mix`). So each helper's plan is one plan on polynomials, read at its point. `Flow` says that this plan passes on true inputs
with every value within its degree, and `Twin` that two plans on tapes that agree where the dealings filled them stand at the same
node, with enough covers for each round of shows. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open GyreHelped.Layer (KeyShare)

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {S α : Type}

/-! ## The coins of a run -/

namespace Own
variable (w : Own p L) (ω : Table p L)
/-- The stream from `a` to `b` in a run: the game's between honest parties, and the one that the adversary names otherwise. -/
def mix (r : Run p) (d : Dealing p) (k : ℕ) (a b : Role p) : ℕ → Fq :=
  if a.Bad ∨ b.Bad then w.stream r d k a b else ω.streams r d k a b
/-- The table from which a party takes its key and blind. -/
def tab (a : Role p) : Table p L := if a.Bad then w.ω else ω
/-- Holder `i`'s key `Kᵢ`. -/
def key (r : Run p) (i : Fin p.N) : Fin L.ℓ → L.F := (w.tab ω (.inr i)).key r i
/-- The streams among helpers of one take. -/
def among (r : Run p) (d : Dealing p) (k : ℕ) : Deal.Streams p.M := fun i j => w.mix ω r d k (.inl i) (.inl j)
end Own

/-- The random sharing at place `x` of a take: the extraction of the dealers' polynomials. -/
def tapePoly (g : Geometry) (st : Deal.Streams g.M) (x : ℕ) : Fq[X] :=
  ∑ i, C (helperPt i ^ (x % (g.M - g.h))) * Deal.randomPoly g st i (x / (g.M - g.h))
/-- The random sharings of take `k` of a dealing with `κ` lanes. -/
def Own.tape (w : Own p L) (ω : Table p L) (κ : ℕ) (r : Run p) (d : Dealing p) (k : ℕ) : ℕ → Fq[X] :=
  tapePoly ⟨p.M, p.h, κ⟩ (w.among ω r d k)
/-- Their lanes: the tape in the clear. -/
def Own.lanes (w : Own p L) (ω : Table p L) (κ : ℕ) (r : Run p) (d : Dealing p) (k : ℕ) : ℕ → Fin κ → Fq :=
  toLanes κ ∘ w.tape ω κ r d k

/-- Batch 1 of key generation, in the clear on the tape, is not void and gives the key and the seed of the draw. -/
def DrawsKey (τ : ℕ → Fin 1 → Fq) (k : KeyDraw) : Prop := ∃ o, (Key.circuit LinearMap.id τ).run.2 = some (Key.Out1.drawn k o)
/-- In the outputs of a group in the clear, lane `l` is live and holds the values of the draw under its `D`. -/
def DrawsLane (A : Mat) (o : Circuit.Out κ (Fin κ → Fq)) (l : Fin κ) (δ : Circuit.Draw) : Prop :=
  o.void l = false ∧ o.lane l = δ.lane A fun c => o.d c l

/-! ## Plans -/

/-- The coin is off the nodes of the folds. -/
def Off (r : Ext Fq) : Prop := ∀ j : ℕ, j ≤ 32 → r ≠ Ext.of (j : Fq)

/-- On polynomials, with each show answered by its lanes, each list by its polynomials and each coin by any value off the nodes, the
plan passes with a result that meets `Φ`; each show has degree below `M`, and each listed value fits its degree and lies below `M`. -/
def Flow (M : ℕ) (Φ : α → Prop) : Plan κ Fq[X] α → Prop
  | .deal _ _ k => Flow M Φ k
  | .take k => Flow M Φ k
  | .echo k => Flow M Φ k
  | .show v k => (∀ y ∈ v, y.value.natDegree < M) ∧ Flow M Φ (k (v.map fun y => toLanes κ y.value))
  | .list v k => (∀ y ∈ v, y.1.natDegree ≤ y.2 ∧ y.1.natDegree < M) ∧ Flow M Φ (k (v.map (·.1)))
  | .coin _ k => ∀ r, Off r → Flow M Φ (k r)
  | .sealed v k => (∀ y ∈ v, y.1.natDegree ≤ y.2 ∧ y.1.natDegree < M) ∧ Flow M Φ (k (v.map (·.1)))
  | .pass a => Φ a
  | .stop => False

/-- The second plan stands at the first plan's node, and goes on alike along any inputs, after `t` takes, with the dealing `pend` not
yet taken and `m` covers left. At take `t` of a dealing of `n` random sharings it may assume `ag t n`. A take from number `z` on gives
the covers that were dealt, and each round of shows has a cover for each show. -/
def Twin (ag : ℕ → ℕ → Prop) (z : ℕ) : Plan κ S α → Plan κ S α → ℕ → Option Deal.Count → ℕ → Prop
  | .deal r n k, c, t, pend, m => pend = none ∧ ∃ k', c = .deal r n k' ∧ Twin ag z k k' t (some ⟨r, n⟩) m
  | .take k, c, t, pend, _ => ∃ k' cnt, c = .take k' ∧ pend = some cnt ∧
      (ag t cnt.random → Twin ag z k k' (t + 1) none (if t < z then 0 else cnt.cover))
  | .echo k, c, t, pend, m => ∃ k', c = .echo k' ∧ Twin ag z k k' t pend m
  | .show v k, c, t, pend, m => ∃ k', c = .show v k' ∧ v.length ≤ m ∧
      ∀ o, o.length = v.length → Twin ag z (k o) (k' o) t pend (m - v.length)
  | .list v k, c, t, pend, m => ∃ k', c = .list v k' ∧ ∀ ps, Twin ag z (k ps) (k' ps) t pend m
  | .coin g k, c, t, pend, m => ∃ k', c = .coin g k' ∧ ∀ r, Twin ag z (k r) (k' r) t pend m
  | .sealed v k, c, t, pend, m => ∃ k', c = .sealed v k' ∧ ∀ ps, Twin ag z (k ps) (k' ps) t pend m
  | .pass a, c, _, _, _ => c = .pass a
  | .stop, c, _, _, _ => c = .stop

/-- Along any inputs the plan reads at most `n` coins. -/
def Coins : Plan κ S α → ℕ → Prop
  | .deal _ _ k, n => Coins k n
  | .take k, n => Coins k n
  | .echo k, n => Coins k n
  | .show _ k, n => ∀ o, Coins (k o) n
  | .list _ k, n => ∀ ps, Coins (k ps) n
  | .coin _ k, n => 1 ≤ n ∧ ∀ r, Coins (k r) (n - 1)
  | .sealed _ k, n => ∀ ps, Coins (k ps) n
  | .pass _, _ => True
  | .stop, _ => True

variable (sl : Key.Slots L) in
/-- The dealings of key generation, as polynomials, are well formed for the keys `K`: each share has degree at most `h`, each level
`l` degree at most `l + h - 1` with the share's value at its first `l` lanes, and the shares of `Kᵢ` hold its coordinates. -/
structure FormsFor {N M : ℕ} (h : ℕ) (levels : List ℕ) (K : Fin N → Fin L.ℓ → L.F) (F : Key.Forms Fq[X] N M L.ℓ sl.d) : Prop where
  key : ∀ i e c, (F.key i e c).natDegree ≤ h ∧ (F.key i e c).eval 0 = sl.coords (K i e) c
  keyAt : ∀ l ∈ levels, ∀ i e c, (F.keyAt l i e c).natDegree ≤ l + h - 1 ∧
    ∀ s < l, (F.keyAt l i e c).eval (-((s : ℕ) : Fq)) = sl.coords (K i e) c
  blind : ∀ a e, (F.blind a e).natDegree ≤ h
  blindAt : ∀ l ∈ levels, ∀ a e, (F.blindAt l a e).natDegree ≤ l + h - 1 ∧
    ∀ s < l, (F.blindAt l a e).eval (-((s : ℕ) : Fq)) = (F.blind a e).eval 0

variable (sl : Key.Slots L) in
/-- What key generation keeps, as polynomials: sharings of degree at most `h` of the draw's `s₁` and of each `σᵢ` of the key `Kᵢ`,
the dealt levels, the draw's seed and `t = A s₁ + s₂`. -/
structure KeptFor {N M : ℕ} (E : Rho → Mat) (h : ℕ) (k : KeyDraw) (K : Fin N → Fin L.ℓ → L.F) (F : Key.Forms Fq[X] N M L.ℓ sl.d)
    (o : Key.Held Fq[X] N L.ℓ sl.d) : Prop where
  s1 : ∀ i, (o.s1 i).natDegree ≤ h ∧ (o.s1 i).eval 0 = modq k.key.1 i
  sigma : ∀ i m c, (o.sigma i m c).natDegree ≤ h ∧ (o.sigma i m c).eval 0 = sl.coords (Layer.sigma L (E k.2.2) k.key (K i) m) c
  levels : o.levels = F.keyAt
  rho : o.rho = k.2.2
  t : o.t = image (E k.2.2) k.key

/-- The outputs of a batch, as polynomials: their lanes are the outputs `out` in the clear, `ξ`, `x` and `E` have degree at most `D`, and
the value of `m` at most `2 D`. -/
def OutsFor {B : ℕ} (D : ℕ) (out : Fin B → Circuit.Out κ (Fin κ → Fq)) (o : Fin B → Circuit.Out κ Fq[X]) : Prop :=
  (fun b => (o b).map (toLanes κ)) = out ∧ ∀ b, (∀ i, ((o b).xi i).natDegree ≤ D) ∧ (∀ c, ((o b).x c).natDegree ≤ D) ∧
    (∀ c, ((o b).e c).natDegree ≤ D) ∧ ∀ i, ((o b).m i).value.natDegree ≤ 2 * D

/-! ## The end of a key generation -/

variable (E : Rho → Mat) (sl : Key.Slots L) (w : Own p L) (ω : Table p L) in
/-- The relay of run `r`'s key generation has ended with the draw `k`, and nothing else has happened: the run alone counts and its key
is the draw's; each helper keeps its points of one family of polynomials: sharings of degree at most `h` of the draw's `s₁` and of
each `σᵢ`, and the levels of well-formed dealings of the holders' keys `Kᵢ` (`KeptFor`, `FormsFor`); and the holders' shares lie on
polynomials of degree below `T` through `s₁` and each `σᵢ`. -/
structure KeyDone (r : Run p) (k : KeyDraw) (K : KeyEnd p) (s : State p L) : Prop where
  rest : s = { (State.empty : State p L) with keys := s.keys, said := s.said, born := [r], accepted := s.accepted }
  pk : K.pk = (k.2.2, image (E k.2.2) k.key)
  key : keyOf E ω s r = ((k.2.2, E k.2.2), image (E k.2.2) k.key)
  kept : ∃ (F : Key.Forms Fq[X] p.N p.M L.ℓ sl.d) (o : Key.Held Fq[X] p.N L.ℓ sl.d),
    FormsFor sl p.h p.levels (w.key ω r) F ∧ KeptFor sl E p.h k (w.key ω r) F o ∧
    ∀ j, if j ∈ p.Ch then helperKey E sl w.ω (keyAlone (K.xs j)).2 j r = some (o.map (evalAt (helperPt j)))
      else helperKey E sl ω s j r = some (o.map (evalAt (helperPt j)))
  holder : ∃ f : Fq → KeyShare L p.N, Parts.Low (p.T - 1) f ∧
    f 0 = (modq k.key.1, fun i => Layer.sigma L (E k.2.2) k.key (w.key ω r i)) ∧
    ∀ i, if i ∈ p.Cs then ownKey E sl w r K i = f (helperPt i)
      else holderKey E sl ω s i r = some (f (helperPt i), k.2.2, image (E k.2.2) k.key)

theorem KeyDone.helper {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L} {ω : Table p L} {r : Run p} {k : KeyDraw} {K : KeyEnd p}
    {s : State p L} (h : KeyDone E sl w ω r k K s) : ∃ o : Key.Held Fq[X] p.N L.ℓ sl.d, o.rho = k.2.2 ∧
    o.t = image (E k.2.2) k.key ∧ (∀ l ∈ p.levels, ∀ i e c, (o.levels l i e c).natDegree ≤ l + p.h - 1 ∧
      ∀ s < l, (o.levels l i e c).eval (-((s : ℕ) : Fq)) = sl.coords (w.key ω r i e) c) ∧
    ∀ j, if j ∈ p.Ch then helperKey E sl w.ω (keyAlone (K.xs j)).2 j r = some (o.map (evalAt (helperPt j)))
      else helperKey E sl ω s j r = some (o.map (evalAt (helperPt j))) :=
  let ⟨_, o, hF, ho, hj⟩ := h.kept
  ⟨o, ho.rho, ho.t, by rw [ho.levels]; exact hF.keyAt, hj⟩
end GyreHelped.Engine.Witness
