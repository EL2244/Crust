import Pingo.Seeds.Statement.Lock
import Pingo.Seeds.Statement.Toss
import Common.Lattice

/-! # Robust Pingo: the owner's polynomial (Lemmas B, O and T (a))

A value known to its *owner* `p` is drawn over the sets of `d` places without `p`, among `n` places: `d = f` and `n = 2 f + 1` over a signer set, `d = 2 f` and
`n = 3 f + 1` over all parties. To show that a check value `Δ` is zero, the owner takes a blind `Γ` under the label `sm`, sends `g₀ = Γ(0)`, gets `χ` from `(sm, g₀)`,
and sends the coefficients of `Π = χ Δ + Γ - g₀` other than the constant one. Each other party tests its own point, alone or in a weighted sum over owners.

* `Blinds` is Lemma B. `Sound` and `SoundSum` are part (a) of Lemma O, and `Complete` is part (c).
* `Hides` is part (b), as two environments. In `real` honest owners show and honest parties test. The simulator reads the values of `Δ` at corrupt places alone (`ReadsCorrupt`).
* `Unshown`: a test that reads a label which its honest owner has not shown passes rarely. A toss is a showing with `χ = 0`, so this is Lemma T (a).

**Model of (b).** The program stands for the adversary and the rest of the game. A check value is `E + w (M - M(0))`, where `M` is the field value with weight `w ≠ 0` that
the proof singles out (the mask of the last value of a folding, or the cover in a tie). The program chooses `E` with `E(0) = 0`, so it holds all integer masks, rows and
other masks, and it may ask for `M(0)`, which the sent value fixes. It gives `χ` as a function of `g₀`, and it names any `g₀'`, `χ'` and weight in a test. Terms of corrupt owners
read known seeds, so the program takes them off. Pieces of sets with a corrupt holder are any fixed values, and the others are read from uniform strings.

**Premises and what is left out.** Corruption is static and calls are classical. In part (a) a summary stands for its input and fixes both polynomials, apart from the oracle, and honest points lie
on them (K1, Lemma 1 (a), no collision of digests, streams drawn ahead). One mask serves one shown label, and weights in a sum are not zero (the proof of Lemma
O (b) in proofs/pingo-robust.md pays
`2⁻²⁵⁴` for each call for this). `Hides` has uniform pieces, as over `𝔼`. Modulo `P` each blind and mask costs the distance of `BlindsNear`, and no claim joins the two. That
the folding hides (Lemma 4 (b)) is `Folding.hides'`, and no claim joins it to this file. The corrupt places are those of one signer set, for all labels, and `Statement/Many` has many
sets with no union. Steps of Lemma T (b) and (e) and of Lemma I are in `Statement/Tosses` and `Image`. -/
noncomputable section
namespace Pingo.Robust.Owner
open Finset Function Classical Common Seeds
open scoped Polynomial ENNReal
variable {W M F : Type} {n d : ℕ} [Field F]

/-- The value at place `j` of the polynomial with the coefficients `a` of degree 1 to `d`, and zero at 0. -/
def zeroed (π : Places n F) (a : Fin d → F) (j : Fin n) : F := ∑ k, a k * π.x j ^ (k.val + 1)
/-- The coefficients that travel if the constant one is read as zero. -/
def upper (d : ℕ) (g : F[X]) : Fin d → F := fun k => g.coeff (k + 1)
/-- Uniform coefficients of degree 0 to `d`, given the values `y` on `C`. -/
def through [Fintype F] (π : Places n F) (d : ℕ) (C : Finset (Fin n)) (y : Fin n → F) : PMF (Fin (d + 1) → F) :=
  given (unif _) fun a => ∀ j ∈ C, Passes π a j (y j)
/-- The same with the value 0 at 0. -/
def throughZero [Fintype F] (π : Places n F) (d : ℕ) (C : Finset (Fin n)) (y : Fin n → F) : PMF (Fin d → F) :=
  given (unif _) fun a => ∀ j ∈ C, zeroed π a j = y j

/-- **Lemma B.** Given the pieces of sets with a corrupt holder, a value known to an honest `p` is uniform among the polynomials of degree at most `d` with its values at the
corrupt places. -/
def Blinds : Prop := ∀ (n d : ℕ) (F : Type) [Field F] [Fintype F] (π : Places n F) (C : Finset (Fin n)) (p : Fin n) (known : Sets n d → F),
  p ∉ C → #C ≤ d → d + 2 ≤ n →
  (unif (Sets n d → F)).map (fun t => coeffs π (without p (mixSets C known t))) = through π d C (π.point (without p known))
/-- **The same for pieces within `δ` of uniform**, at `δ` for each free coefficient: `19 · 2⁻²⁵⁵` modulo `P` (`Seeds.FieldPiece`). -/
def BlindsNear : Prop := ∀ (n d : ℕ) (F B : Type) [Field F] [Fintype F] [Fintype B] [Nonempty B] (π : Places n F) (C : Finset (Fin n)) (p : Fin n)
  (known : Sets n d → F) (fe : B → F) (δ : ℝ), p ∉ C → #C ≤ d → d + 2 ≤ n → statDist (piece fe) (unif F) ≤ δ →
  statDist ((unif (Sets n d → B)).map fun t => coeffs π (without p (mixSets C known (fe ∘ t)))) (through π d C (π.point (without p known))) ≤
    (d + 1 - #C : ℕ) * δ

/-- **Lemma O (c).** If the points of `Δ` and `Γ` lie on polynomials of degree `d` and `Δ(0) = 0`, each point passes on what the owner sends. -/
def Complete : Prop := ∀ (n d : ℕ) (F : Type) [Field F] (π : Places n F) (Δ Γ : F[X]) (χ : F), Δ.degree ≤ d → Γ.degree ≤ d → Δ.eval 0 = 0 →
  ∀ j, zeroed π (upper d (Polynomial.C χ * Δ + Γ)) j = χ * Δ.eval (π.x j) + Γ.eval (π.x j) - Γ.eval 0

/-! ## Soundness -/
/-- What the streams of an owner fix for each summary. -/
structure Drawn (W F : Type) [Field F] (d : ℕ) where
  (Δ Γ : W → F[X]) (low : ∀ w, (Δ w).degree ≤ d ∧ (Γ w).degree ≤ d)
/-- The point that place `j` tests for the summary `w`, `g₀` and `χ`. -/
def Drawn.term (D : Drawn W F d) (π : Places n F) (w : W) (g χ : F) (j : Fin n) : F := χ * (D.Δ w).eval (π.x j) + (D.Γ w).eval (π.x j) - g
/-- **Lemma O (a).** Let answers of a random oracle have masses of at most `γ` (`2⁻²⁵⁴` modulo `P`). A program with `q` calls names a summary with `Δ(0) ≠ 0`, `g₀` and `Π` on which `d + 1` places
pass with chance at most `(q + 1) γ`. -/
def Sound : Prop := ∀ (n d : ℕ) (W F : Type) [Field F] (π : Places n F) (D : Drawn W F d) (ν : PMF F) (γ : ℝ)
  (A : Prog (W × F) (fun _ => F) (W × F × (Fin d → F))) (q : ℕ), (∀ x, (ν x).toReal ≤ γ) → Law.Calls (fun _ => true) A q →
  (Env.random fun _ => ν).Pr (do
    let (w, g, a) ← A; let χ ← call (w, g)
    pure ((D.Δ w).eval 0 ≠ 0 ∧ d + 1 ≤ #{j | zeroed π a j = D.term π w g χ j})) ≤ (q + 1) * γ
/-- The calls for a factor `χ`, and for the weights of a view, which lists a summary and `g₀` for each of `T` owners. -/
abbrev Hash (V W F : Type) (T : ℕ) := W × F ⊕ V × (Fin T → W × F)
abbrev Hash.Ans {V : Type} {T : ℕ} : Hash V W F T → Type := Two (fun _ => F) fun _ => Fin T → F
/-- **The same for all owners in a sum** with weights from the view. -/
def SoundSum : Prop := ∀ (n d T : ℕ) (V W F : Type) [Field F] (π : Places n F) (D : Drawn W F d) (ν : PMF F) (γ : ℝ)
  (A : Prog (Hash V W F T) Hash.Ans ((V × (Fin T → W × F)) × (Fin d → F))) (q : ℕ), (∀ x, (ν x).toReal ≤ γ) → Law.Calls (fun _ => true) A q →
  (Env.random (R := Hash.Ans) fun | .inl _ => ν | .inr _ => indep fun _ => ν).Pr (do
    let (v, a) ← A; let u ← call (R := Hash.Ans) (.inr v); let χ ← each T fun p => call (R := Hash.Ans) (.inl (v.2 p))
    pure ((∃ p, (D.Δ (v.2 p).1).eval 0 ≠ 0) ∧ d + 1 ≤ #{j | zeroed π a j = ∑ p, u p * D.term π (v.2 p).1 (v.2 p).2 (χ p) j})) ≤ (q + T + 1) * γ

/-! ## Hiding -/
/-- The corrupt places, the owner of each summary and mask, and the pieces of sets with a corrupt holder. -/
structure Setting (W M F : Type) (n d : ℕ) where
  (corrupt : Finset (Fin n)) (owner : W ⊕ M → Fin n) (known : W ⊕ M → Sets n d → F)
/-- A check value: the part `E`, the mask and its weight. -/
structure Scene (M F : Type) [Field F] where (rest : F[X]) (mask : M) (weight : F)
/-- One owner's term in a test. A summary that was shown fixes its check value. For another one the program names the point `rest + weight M(j)`. -/
structure Item (W M F : Type) where (sm : W) (g χ γ rest : F) (mask : M) (weight : F)
/-- The calls: ask for `M(0)`, have the owner show, or have place `j` test `y` against the weighted sum of its points. -/
inductive Call (W M F : Type) [Field F] (n : ℕ)
  | value (m : M) | «show» (w : W) (s : Scene M F) (χ : F → F) | test (j : Fin n) (x : Fin n → Option (Item W M F)) (y : F)
abbrev Call.Ans (d : ℕ) : Call W M F n → Type | value _ => F | «show» .. => Option (F × (Fin d → F)) | test .. => Prop
def Call.tests : Call W M F n → Bool | test .. => true | _ => false

namespace Setting
variable (S : Setting W M F n d) (π : Places n F)
/-- An honest owner shows once under a summary, on a mask of its own that no shown summary reads. -/
def Shows (shown : W → Option M) (w : W) (s : Scene M F) : Prop := S.owner (.inl w) ∉ S.corrupt ∧ shown w = none ∧
  S.owner (.inr s.mask) = S.owner (.inl w) ∧ (∀ w', shown w' ≠ some s.mask) ∧ s.weight ≠ 0 ∧ s.rest.degree ≤ d ∧ s.rest.eval 0 = 0
/-- An honest place tests terms of honest owners, each at its own place in the list and with a weight other than zero. -/
def Tests (j : Fin n) (x : Fin n → Option (Item W M F)) : Prop := j ∉ S.corrupt ∧
  ∀ p, ∀ i ∈ x p, p ∉ S.corrupt ∧ S.owner (.inl i.sm) = p ∧ S.owner (.inr i.mask) = p ∧ i.γ ≠ 0
/-- The polynomial of a blind or mask, when hidden sets read `t`. -/
def poly (t : W ⊕ M → Sets n d → F) (u : W ⊕ M) : F[X] := Seeds.poly π (without (S.owner u) (mixSets S.corrupt (S.known u) (t u)))
/-- The check value of a scene. -/
def check (t : W ⊕ M → Sets n d → F) (s : Scene M F) : F[X] :=
  s.rest + Polynomial.C s.weight * (S.poly π t (.inr s.mask) - Polynomial.C ((S.poly π t (.inr s.mask)).eval 0))
/-- The test of place `j` on its true points. -/
def Passed (t : W ⊕ M → Sets n d → F) (r : W → Option (Scene M F)) (j : Fin n) (x : Fin n → Option (Item W M F)) (y : F) : Prop :=
  y = ∑ p, (x p).elim 0 fun i => i.γ * (i.χ * (r i.sm).elim (i.rest + i.weight * (S.poly π t (.inr i.mask)).eval (π.x j))
    (fun s => (S.check π t s).eval (π.x j)) + (S.poly π t (.inl i.sm)).eval (π.x j) - i.g)
/-- The answer of the protocol, the shown scenes, and whether a test has passed that read a summary with no showing. -/
def step (t : W ⊕ M → Sets n d → F) : (x : Call W M F n) → (W → Option (Scene M F)) × Prop → x.Ans d × (W → Option (Scene M F)) × Prop
  | .value m, r => ((S.poly π t (.inr m)).eval 0, r)
  | .show w s χ, r => if S.Shows (fun w => (r.1 w).map (·.mask)) w s then
      let Γ := S.poly π t (.inl w); let g := Γ.eval 0
      (some (g, upper d (Polynomial.C (χ g) * S.check π t s + Γ)), update r.1 w (some s), r.2)
    else (none, r)
  | .test j x y, r => let ok := S.Tests j x ∧ S.Passed π t r.1 j x y
    (ok, r.1, r.2 ∨ ok ∧ ∃ p, ∃ i ∈ x p, r.1 i.sm = none)
/-- **The protocol.** Each hidden piece is read by `fe` from a uniform string of its own. -/
def real [Fintype W] [Fintype M] {B : Type} [Fintype B] [Nonempty B] (fe : B → F) : Env (Call W M F n) (Call.Ans d) where
  σ := (W ⊕ M → Sets n d → F) × (W → Option (Scene M F)) × Prop
  start := (unif (W ⊕ M → Sets n d → B)).map fun t => (fun u => fe ∘ t u, fun _ => none, False)
  answer x u := .pure ((S.step π u.1 x u.2).1, u.1, (S.step π u.1 x u.2).2)

/-- What the simulator keeps of a showing: the mask, `g₀`, `χ`, `Π` and `Δ'`. -/
structure Shown (M F : Type) (d : ℕ) where (mask : M) (g χ : F) (sent spare : Fin d → F)
/-- The point at a corrupt place, from known pieces. -/
def seen (u : W ⊕ M) : Fin n → F := π.point (without (S.owner u) (S.known u))
/-- `M(0)`: known for a corrupt owner, and else drawn uniformly when it is first read. -/
def drawn [Fintype F] (v : M → Option F) (m : M) : PMF F :=
  if S.owner (.inr m) ∈ S.corrupt then pure (value (without (S.owner (.inr m)) (S.known (.inr m)))) else (v m).elim (unif F) pure
/-- The answer of the simulator. It reads `E` at corrupt places alone. -/
def simulate [Fintype F] : (x : Call W M F n) → (M → Option F) × (W → Option (Shown M F d)) →
    PMF (x.Ans d × (M → Option F) × (W → Option (Shown M F d)))
  | .value m, b => (S.drawn b.1 m).map fun v => (v, update b.1 m (some v), b.2)
  | .show w s χ, b => if S.Shows (fun w => (b.2 w).map (·.mask)) w s then do
      let v ← S.drawn b.1 s.mask; let g ← unif F
      let Δ j := s.rest.eval (π.x j) + s.weight * (S.seen π (.inr s.mask) j - v)
      let a ← throughZero π d S.corrupt fun j => χ g * Δ j + S.seen π (.inl w) j - g
      let a' ← throughZero π d S.corrupt Δ
      pure (some (g, a), update b.1 s.mask (some v), update b.2 w (some ⟨s.mask, g, χ g, a, a'⟩))
    else pure (none, b)
  | .test j x y, b => pure (S.Tests j x ∧ (∀ p, ∀ i ∈ x p, b.2 i.sm ≠ none) ∧ y = ∑ p, (x p).elim 0 fun i => (b.2 i.sm).elim 0 fun s =>
      i.γ * (zeroed π s.sent j + (i.χ - s.χ) * zeroed π s.spare j + s.g - i.g), b)
/-- **The simulator.** -/
def simulated [Fintype F] : Env (Call W M F n) (Call.Ans d) := ⟨_, pure (fun _ => none, fun _ => none), S.simulate π⟩
end Setting

/-- **Lemma O (b).** With uniform pieces, a program with at most `m` tests gets results from the protocol and from the simulator within `m/|𝔽|`. -/
def Hides : Prop := ∀ (n d : ℕ) (W M F α : Type) [Fintype W] [Fintype M] [Field F] [Fintype F] (π : Places n F) (S : Setting W M F n d)
  (A : Prog (Call W M F n) (Call.Ans d) α) (m : ℕ), #S.corrupt ≤ d → d + 2 ≤ n → Law.Calls Call.tests A m →
  statDist ((S.real π id).law A) ((S.simulated π).law A) ≤ m / Fintype.card F

/-- **The simulator reads `E` at corrupt places alone**, beside the two tests on its degree and its value at 0. -/
def ReadsCorrupt : Prop := ∀ (n d : ℕ) (W M F : Type) [Field F] [Fintype F] (π : Places n F) (S : Setting W M F n d) w (s : Scene M F) (E : F[X]) χ b,
  (∀ j ∈ S.corrupt, E.eval (π.x j) = s.rest.eval (π.x j)) → (E.degree ≤ d ∧ E.eval 0 = 0 ↔ s.rest.degree ≤ d ∧ s.rest.eval 0 = 0) →
  S.simulate π (.show w { s with rest := E } χ) b = S.simulate π (.show w s χ) b

/-- **Lemma T (a).** Let no value of a piece have a mass above `γ` (`2⁻²⁵⁴` modulo `P`). Among `m` tests, one that reads a summary or label with no showing passes with chance at most `m γ`. -/
def Unshown : Prop := ∀ (n d : ℕ) (W M F B α : Type) [Fintype W] [Fintype M] [Field F] [Fintype B] [Nonempty B] (π : Places n F)
  (S : Setting W M F n d) (fe : B → F) (γ : ℝ≥0∞) (A : Prog (Call W M F n) (Call.Ans d) α) (m : ℕ), #S.corrupt ≤ d → d + 2 ≤ n →
  (∀ x, piece fe x ≤ γ) → Law.Calls Call.tests A m →
  ((S.real π fe).start.bind fun u => (lawWith (S.real π fe).answer A u).map (·.2.2.2)) True ≤ m * γ

end Pingo.Robust.Owner
