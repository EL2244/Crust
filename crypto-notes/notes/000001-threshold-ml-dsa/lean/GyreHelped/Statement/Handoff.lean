import GyreHelped.Statement.Layer
/-! # The packed hand-off

`M` helpers, of which at most `h` are corrupt, hold each output of the circuit as a polynomial over `ℤ/q` (of degree
`D₀ = h + κ - 1` for `ξ`, `x` and `E`; the mask and the tags at higher degree, as sums of products), whose values at `κ` lane points are the values of `κ` attempts. A *hand-off* moves the values of the lanes to a
set of signers as additive shares, with one message from each sender and none to the signers. Each helper `a` shares a
stream `r a j` with each signer `j` (from a pair key). A sender sends the coordinator its point less its streams,
`v(a) - ∑ⱼ r a j`. The coordinator interpolates these messages at the lanes and keeps the result as its own share, and signer
`j` holds the interpolation of its streams, `∑_{a ∈ H'} Lₛₐ r a j` for lane `s`, where `Lₛₐ` are the Lagrange weights of the
senders `H'` at the lane point.

This file states five facts, for helper points that are distinct and apart from the lane points.
* **Packed.** A uniform polynomial of degree at most `D₀` through given lane values shows nothing of them at `D₀ + 1 - κ`
  helper points or fewer.
* **Correct.** If the polynomial has degree below `|H'|`, the coordinator's share and the signers' shares add up to the
  values of the lanes.
* **Private.** Let the senders hold at least `κ` honest helpers, and let some signer be honest. Then the messages of the
  senders, the streams that corrupt helpers and corrupt signers hold, and the honest signers' shares have the law that a
  simulator gives from the corrupt helpers' points alone: uniform messages from honest senders, the corrupt ones' true
  messages, uniform corrupt streams, and honest shares uniform but for their sum, which is the lanes' values less the
  coordinator's and the corrupt signers' shares. So the view shows nothing of the lanes beyond the corrupt helpers' own
  points (which Packed bounds for outputs of degree `D₀`), and the honest shares are those
  of the ideal hand-off in `GyreHelped.Layer`, with the coordinator's and corrupt signers' shares as the named ones.
* **Levels.** A *level* `κ'` is a sharing `Kᵢ + Z r` of a lasting key `Kᵢ`, where `Z` vanishes on the first `κ'` lanes and `r`
  is fresh and uniform of degree below `h`, so that it holds `Kᵢ` at those lanes. Any number of levels, each with its own `r`,
  show nothing of `Kᵢ` at `h` helper points or fewer (`LevelsAll`; `Levels` is one level).
* **Overlap.** Two sets of senders, both inside the batch's `M` helpers, that each have more than `(M + h)/2` members share
  an honest helper. Here the type says that the senders lie inside the batch's helpers; the design must test it, since
  otherwise two labels can have disjoint honest senders. So two hand-offs of
  one group share a sender that is never corrupt, which sends once, and honest signers take at most one label for a group;
  the labels and MACs themselves are in step 3 of the proof in `proofs/gyre-helped.md`.

Correct and Private hold for every polynomial of degree below `|H'|`. They cover the tags `τᵢ = ⟨Kᵢ, V₀⟩` too (no claim here makes this step, and Lemma 2 of
`proofs/gyre-helped-variants.md` gives the sum of the signers' shares for sums of products),
coordinate by coordinate since the tags lie in an extension of `ℤ/q`, and `LevelsAll` covers the sharing of degree `h` of `Kᵢ`
as the level with `Z = X`: their
points are products of points of a level of `Kᵢ` and of `V₀`, of degree at most `D₀ + h + κ' - 1`, which is why the design
asks for `|H'| > D₀ + h + κ' - 1`, and at the lanes the product is `⟨Kᵢ, V₀⟩` since `Z` vanishes there.

The streams are ideal (uniform and independent); the design draws them from a pseudorandom function under pair keys from
ML-KEM. A corrupt sender may send another message; that moves only the coordinator's share, by an amount it knows. -/
noncomputable section
namespace GyreHelped.Handoff
open Classical Finset Function Common
open scoped BigOperators

/-- The points of the helpers and of the lanes: all distinct. -/
structure Points (M κ : ℕ) where
  (helper : Fin M → Fq) (lane : Fin κ → Fq)
  (helper_inj : Injective helper) (lane_inj : Injective lane) (apart : ∀ a s, helper a ≠ lane s)
/-- The value at `x` of the polynomial with coefficients `c`. -/
def evalAt {n : ℕ} (c : Fin n → Fq) (x : Fq) : Fq := ∑ i, c i * x ^ (i : ℕ)
/-- A uniform polynomial of degree at most `d` whose value at each lane point is `ℓ s`, given by its points at the helpers. -/
def packed {m k : ℕ} (P : Points m k) (d : ℕ) (ℓ : Fin k → Fq) : PMF (Fin m → Fq) :=
  (given (unif (Fin (d + 1) → Fq)) fun c => ∀ s, evalAt c (P.lane s) = ℓ s).map fun c a => evalAt c (P.helper a)
/-- The Lagrange weight of sender `a` among `H'` at lane `s`. -/
def lagrange {m k : ℕ} (P : Points m k) (H' : Finset (Fin m)) (s : Fin k) (a : Fin m) : Fq :=
  ∏ b ∈ H'.erase a, (P.lane s - P.helper b) * (P.helper a - P.helper b)⁻¹
/-- The message of helper `a`: its point less its streams. -/
def message {m T : ℕ} (v : Fin m → Fq) (r : Fin m → Fin T → Fq) (a : Fin m) : Fq := v a - ∑ j, r a j
/-- The coordinator's share of lane `s`: the interpolation of the senders' messages. -/
def coordShare {m k : ℕ} (P : Points m k) (H' : Finset (Fin m)) (msgs : Fin m → Fq) (s : Fin k) : Fq :=
  ∑ a ∈ H', lagrange P H' s a * msgs a
/-- Signer `j`'s share of lane `s`: the interpolation of its streams. -/
def signerShare {m k T : ℕ} (P : Points m k) (H' : Finset (Fin m)) (r : Fin m → Fin T → Fq) (j : Fin T) (s : Fin k) : Fq :=
  ∑ a ∈ H', lagrange P H' s a * r a j
/-- What the adversary sees of a hand-off beside its own points: the messages of the senders, and the streams of which a
corrupt helper or a corrupt signer is one end (zero elsewhere). -/
abbrev View (m T : ℕ) := (Fin m → Fq) × (Fin m → Fin T → Fq)
/-- The hand-off of the polynomial whose points are `v`, with corrupt helpers `Hc` and corrupt signers `Sc`: the view, and the
honest signers' shares (zero for a corrupt signer). -/
def real {m k T : ℕ} (P : Points m k) (H' Hc : Finset (Fin m)) (Sc : Finset (Fin T)) (v : Fin m → Fq) :
    PMF (View m T × (Fin T → Fin k → Fq)) := do
  let r ← unif (Fin m → Fin T → Fq)
  pure ((fun a => if a ∈ H' then message v r a else 0, fun a j => if a ∈ Hc ∨ j ∈ Sc then r a j else 0),
    fun j s => if j ∈ Sc then 0 else signerShare P H' r j s)
/-- The simulator, from the corrupt helpers' points and the values of the lanes. The view is drawn with no lane value; then
the honest shares are uniform but for their sum. -/
def ideal {m k T : ℕ} (P : Points m k) (H' Hc : Finset (Fin m)) (Sc : Finset (Fin T)) (v : Fin m → Fq)
    (lanes : Fin k → Fq) : PMF (View m T × (Fin T → Fin k → Fq)) := do
  let msgs ← unif (Fin m → Fq); let rc ← unif (Fin m → Fin T → Fq)
  let view : View m T := (fun a => if a ∈ H' then (if a ∈ Hc then v a - ∑ j, rc a j else msgs a) else 0,
    fun a j => if a ∈ Hc ∨ j ∈ Sc then rc a j else 0)
  let target : Fin k → Fq := fun s => lanes s - coordShare P H' view.1 s - ∑ j ∈ Sc, signerShare P H' view.2 j s
  pure (view, ← Layer.fill (univ \ Sc) target)

/-- **Packed.** At `D₀ + 1 - κ` helper points or fewer, a packed sharing is uniform, whatever the values of the lanes. -/
def Packed : Prop := ∀ (M κ D₀ : ℕ) (P : Points M κ) (Hc : Finset (Fin M)) (ℓ : Fin κ → Fq), Hc.card + κ ≤ D₀ + 1 →
  (packed P D₀ ℓ).map (fun v (a : Hc) => v a) = unif (Hc → Fq)
/-- **Correct.** For a polynomial of degree below `|H'|`, the coordinator's share and all signers' shares add up to the value
of each lane. -/
def Correct : Prop := ∀ (m k T n : ℕ) (P : Points m k) (H' : Finset (Fin m)) (c : Fin n → Fq) (r : Fin m → Fin T → Fq),
  n ≤ H'.card → ∀ s, coordShare P H' (message (fun a => evalAt c (P.helper a)) r) s + ∑ j, signerShare P H' r j s =
    evalAt c (P.lane s)
/-- **Private.** For a polynomial of degree below `|H'|`, with at least `k` honest senders and an honest signer, the real
hand-off has the law of the simulator, which reads the polynomial only at the corrupt helpers and at the lanes. -/
def Private : Prop := ∀ (m k T n : ℕ) (P : Points m k) (H' Hc : Finset (Fin m)) (Sc : Finset (Fin T)) (c : Fin n → Fq),
  n ≤ H'.card → k ≤ (H' \ Hc).card → (univ \ Sc).Nonempty →
  real P H' Hc Sc (fun a => evalAt c (P.helper a)) =
    ideal P H' Hc Sc (fun a => evalAt c (P.helper a)) (fun s => evalAt c (P.lane s))
/-- **Levels**, for one level. A key `K` that the helpers hold as `K + Z r`, where `Z` is a fixed polynomial with no root at a
helper point and `r` is uniform of degree below `h`, shows nothing of `K` at `h` helper points or fewer. -/
def Levels : Prop := ∀ (m h n : ℕ) (helper : Fin m → Fq) (Z : Fin n → Fq) (K : Fq) (Hc : Finset (Fin m)),
  Injective helper → (∀ a, evalAt Z (helper a) ≠ 0) → Hc.card ≤ h →
  (unif (Fin h → Fq)).map (fun r (a : Hc) => K + evalAt Z (helper a) * evalAt r (helper a)) = unif (Hc → Fq)
/-- **Levels, all at once.** Levels `l` with polynomials `Z l` that have no root at a helper point, each with its own uniform
`r l` of degree below `h`, show nothing of `K` at `h` helper points or fewer. (One `r` for all levels would let a helper solve for
`K`.) -/
def LevelsAll : Prop := ∀ (M h n : ℕ) (ι : Type) [Fintype ι] (helper : Fin M → Fq) (Z : ι → Fin n → Fq) (K : Fq)
    (Hc : Finset (Fin M)), Injective helper → (∀ l a, evalAt (Z l) (helper a) ≠ 0) → Hc.card ≤ h →
  (unif (ι → Fin h → Fq)).map (fun r (p : ι × Hc) => K + evalAt (Z p.1) (helper p.2) * evalAt (r p.1) (helper p.2)) =
    unif (ι × Hc → Fq)
/-- **Overlap.** With at most `h` corrupt helpers among `M`, two sets of senders that each have more than `(M + h)/2` members
share an honest helper. -/
def Overlap : Prop := ∀ (M h : ℕ) (H₁ H₂ Hc : Finset (Fin M)), Hc.card ≤ h → M + h < 2 * H₁.card → M + h < 2 * H₂.card →
  ∃ a ∈ H₁ ∩ H₂, a ∉ Hc
end GyreHelped.Handoff
