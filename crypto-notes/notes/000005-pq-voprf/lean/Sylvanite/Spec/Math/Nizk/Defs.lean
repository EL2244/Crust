import Sylvanite.Spec.Nizk.TailA
import Sylvanite.Spec.Nizk.TailB
/-!
What the compilation theorems need from an oracle proof, and what the tails need from their
parameters.
-/
open Polynomial ENNReal
namespace Sylvanite.Nizk

/-- The uniform distribution. -/
noncomputable abbrev U (X : Type) [Fintype X] [Nonempty X] : PMF X := PMF.uniformOfFintype X

section
variable {X : Type} [Fintype X] [Nonempty X]

/-- A capped sampler that gives no value more often than the uniform distribution does. -/
def SubUnif {C : Type} [Fintype C] (f : X → Option C) : Prop :=
  ∀ c, Pr (U X) (fun x => f x = some c) ≤ (Fintype.card C : ℝ≥0∞)⁻¹

/-- The query stream: `g` grinding bits, then `l` distinct uniform positions below `2^logN`. -/
structure PosOk (grind : X → Bool) (pos : X → Option (List ℕ)) (logN l g : ℕ) : Prop where
  shape : ∀ x S, pos x = some S →
    S.length = l ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ logN
  unif : ∀ S, Pr (U X) (fun x => grind x = true ∧ pos x = some S)
    ≤ ((2 ^ g * (2 ^ logN).choose l : ℕ) : ℝ≥0∞)⁻¹

/-- The projection round catches every table outside the relation, except with probability `ε`. -/
def Front.Sound {F St : Type} [Field F] {m k nz : ℕ} (fr : Front F St X m k nz)
    (Rel : St → (Fin m → Fin k → F) → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ st W, ¬ Rel st W → Pr (U X) (fun x => fr.zok st (fr.proj st x W) = true) ≤ ε
end

variable {St Wit Coins Msg Part Leaf X : Type}
namespace Iop
variable (P : Iop St Wit Coins Msg Part Leaf X)

/-- The honest messages for the challenges `xs`. -/
def transcript (st : St) (w : Wit) (c : Coins) (xs : List X) : List Msg :=
  (List.range xs.length).map fun i => P.msg st w c (xs.take (i + 1))

/-- If no round makes the honest prover restart, the verifier's last test passes and it
reconstructs every leaf. -/
def Complete (Rel : St → Wit → Prop) : Prop :=
  ∀ st w c xs, Rel st w → xs.length = P.n →
    (∀ i < P.n, P.ok st ((P.transcript st w c xs).take (i + 1)) (xs.take (i + 1)) = true) →
    P.final st (P.transcript st w c xs) xs = true ∧
    ∀ i < 2 ^ P.logN,
      P.derive st (P.transcript st w c xs) xs i (P.part (P.leaf st w c i)) = P.leaf st w c i

open Classical in
/-- The positions at which the committed leaf is one that the verifier would accept. -/
noncomputable def agree (st : St) (f : ℕ → Option Leaf) (ms : List Msg) (xs : List X) : Finset ℕ :=
  (Finset.range (2 ^ P.logN)).filter fun i => ∃ p, f i = some (P.derive st ms xs i p)

/-- What the verifier sees: all messages and the leaves at the positions `S`. -/
def view (st : St) (w : Wit) (xs : List X) (S : List ℕ) (c : Coins) : List Msg × List Leaf :=
  (P.transcript st w c xs, S.map (P.leaf st w c))

/-- At most `l` distinct positions. -/
def Opens (l : ℕ) (S : List ℕ) : Prop := S.Nodup ∧ S.length ≤ l ∧ ∀ i ∈ S, i < 2 ^ P.logN

end Iop

variable [Fintype X] [Nonempty X]

/-- Round-by-round knowledge soundness. `f` is the partial table of committed leaves. The
challenge of round `i` is bad with probability at most `ε i`, whatever came before; if none is
bad and the extracted witness is wrong, at most `a` positions can be opened. -/
structure Rbr (P : Iop St Wit Coins Msg Part Leaf X) (Rel : St → Wit → Prop)
    (ε : ℕ → ℝ≥0∞) (a : ℕ) where
  ext : St → (ℕ → Option Leaf) → List Msg → List X → Wit
  bad : St → (ℕ → Option Leaf) → List Msg → List X → X → Prop
  round : ∀ st f ms xs, ms.length = xs.length → xs.length < P.n →
    Pr (U X) (bad st f ms xs) ≤ ε xs.length
  last : ∀ st f ms xs, ms.length = P.n → xs.length = P.n → P.check st ms xs = true →
    (∀ i x, xs[i]? = some x → ¬ bad st f (ms.take i) (xs.take i) x) →
    ¬ Rel st (ext st f ms xs) → (P.agree st f ms xs).card ≤ a

/-- Zero knowledge of the oracle proof. Outside a set of challenges of probability `δ`, the view
has a law that depends on the witness only through `leak st w x₁`, where `x₁` is the challenge of
round 1. Given the view, an unopened leaf takes no value with probability above `p`; a priori
no leaf takes a value with probability above `p₀`. -/
structure Hvzk [Fintype Coins] [Nonempty Coins] [Inhabited X]
    (P : Iop St Wit Coins Msg Part Leaf X) (Rel : St → Wit → Prop) {Z : Type}
    (leak : St → Wit → X → Z) (l : ℕ) (δ p p₀ : ℝ≥0∞) where
  good : St → List X → Prop
  sim : St → Z → List X → List ℕ → PMF (List Msg × List Leaf)
  rare : ∀ st, Pr (U (Fin P.n → X)) (fun xs => ¬ good st (List.ofFn xs)) ≤ δ
  same : ∀ st w xs S, Rel st w → xs.length = P.n → good st xs → P.Opens l S →
    (U Coins).map (P.view st w xs S) = sim st (leak st w (xs.getD 1 default)) xs S
  hidden : ∀ st w xs S i v ℓ, Rel st w → xs.length = P.n → good st xs → P.Opens l S →
    i < 2 ^ P.logN → i ∉ S →
    Pr (U Coins) (fun c => P.view st w xs S c = v ∧ P.leaf st w c i = ℓ)
      ≤ p * Pr (U Coins) (fun c => P.view st w xs S c = v)
  fresh : ∀ st w i ℓ, Pr (U Coins) (fun c => P.leaf st w c i = ℓ) ≤ p₀

section Decs
variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] {η d : ℕ}

open Classical in
/-- The set `E`: positions whose committed leaf satisfies `C_j = M_j + ∑ Γ_ji f_i` for all `j`. -/
noncomputable def goodSet (N : ℕ) (pt : ℕ → F) (f : ℕ → Option (Nizk.Leaf F ι η))
    (Γ : Fin η → ι → F) (Cm : Polys F η d) : Finset ℕ :=
  (Finset.range N).filter fun i => ∃ v, f i = some (fillLeaf Γ Cm (pt i) v)

/-- The committed value of row `r` at position `i` (zero if there is none). -/
def rowVal (f : ℕ → Option (Nizk.Leaf F ι η)) (r : ι) (i : ℕ) : F :=
  match f i with | some v => v.1 r | none => 0

/-- The extracted rows: the interpolants on the `d + 1` least positions of `E`. -/
noncomputable def extRows (N : ℕ) (pt : ℕ → F) (f : ℕ → Option (Nizk.Leaf F ι η))
    (Γ : Fin η → ι → F) (Cm : Polys F η d) (r : ι) : F[X] :=
  Lagrange.interpolate (((goodSet N pt f Γ Cm).sort (· ≤ ·)).take (d + 1)).toFinset pt (rowVal f r)

/-- The degree test fails for `Γ`: some `C` gives more than `a` good positions, and at one of
them a committed row differs from the extracted one. -/
def DegBad (N : ℕ) (pt : ℕ → F) (d a : ℕ) (f : ℕ → Option (Nizk.Leaf F ι η))
    (Γ : Fin η → ι → F) : Prop :=
  ∃ Cm : Polys F η d, a < (goodSet N pt f Γ Cm).card ∧
    ∃ i ∈ goodSet N pt f Γ Cm, ∃ r, rowVal f r i ≠ (extRows N pt f Γ Cm r).eval (pt i)

/-- The error of the degree test, `C(N, d+2) / (C(a, d+1) q^η)`, with `C(a, d+1)` taken as at least 1. -/
noncomputable def epsDeg (N d a q η : ℕ) : ℝ≥0∞ :=
  (N.choose (d + 2) : ℝ≥0∞) / ((max 1 (a.choose (d + 1)) * q ^ η : ℕ) : ℝ≥0∞)

/-- The error of the query round, `2^-g C(a, l) / C(N, l)`. -/
noncomputable def epsQuery (N l a g : ℕ) : ℝ≥0∞ :=
  (a.choose l : ℝ≥0∞) / ((2 ^ g * N.choose l : ℕ) : ℝ≥0∞)

end Decs

namespace TailA
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {m k l η e nz : ℕ}

instance : Nonempty (TailA.Coins F K m k l η) := ⟨⟨0, 0, 0, 0⟩⟩
noncomputable instance : Fintype (TailA.Coins F K m k l η) :=
  Fintype.ofEquiv (Polys F m l × (Fin (k + l + 1) → K) × (Fin (k + l + 1) → K) × Polys F η (k + l))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, invFun := fun c => (c.ρ, c.u₁, c.u₀, c.M)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Conditions on the parameters of tail A. -/
structure Wf (T : TailA F K St X m k l η e nz) (g : ℕ) : Prop where
  mu_pos : 1 ≤ T.μ
  cube : m + 2 * T.μ ≤ 2 ^ T.μ
  cols : 2 * T.μ ≤ k
  pt_inj : Set.InjOn T.pt (Finset.range (2 ^ T.logN))
  pt_ne : ∀ i < 2 ^ T.logN, T.pt i ≠ 0
  uΓ : SubUnif T.decΓ
  uγ : SubUnif T.decγ
  ur : SubUnif T.decr
  pos : PosOk T.grind T.pos T.logN l g

/-- The round errors of tail A: degree test, projection, batching, sumcheck. -/
noncomputable def eps (T : TailA F K St X m k l η e nz) (a : ℕ) (εp : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => epsDeg (2 ^ T.logN) (k + l) a (Fintype.card F) η
  | 1 => εp
  | 2 => (Fintype.card K : ℝ≥0∞)⁻¹
  | _ => 2 / (Fintype.card K : ℝ≥0∞)
end TailA

namespace TailB
variable {F Con Grp : Type} [Field F] [Fintype F] [Fintype Con] [DecidableEq Con]
  {m k l η nz ρ nb dq : ℕ}

instance : Nonempty (TailB.Coins F m k l η ρ nb) := ⟨⟨0, 0, 0, 0⟩⟩
noncomputable instance : Fintype (TailB.Coins F m k l η ρ nb) :=
  Fintype.ofEquiv (Polys F m l × (Fin ρ → Polys F nb (k + l)) × Polys F ρ (k + l) ×
      Polys F η (k + l))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, invFun := fun c => (c.r, c.B, c.A, c.M)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Conditions on the parameters of tail B. The shifts start at most `k` above zero, grow by at
most `k`, and the last one ends at degree `dq`. -/
structure Wf (T : TailB F St X Con Grp m k l η nz ρ nb dq) (g : ℕ) : Prop where
  k_ne : (k : F) ≠ 0
  ω_inj : Function.Injective T.ω
  pt_inj : Set.InjOn T.pt (Finset.range (2 ^ T.logN))
  pt_ne : ∀ i < 2 ^ T.logN, T.pt i ≠ 0
  pt_off : ∀ i < 2 ^ T.logN, ∀ c, T.pt i ≠ T.ω c
  deg_lin : k + l + (k - 1) ≤ dq
  deg_quad : (∀ g, T.quad.pairs g = []) ∨ 2 * (k + l) + (k - 1) ≤ dq
  shift_le : ∀ s, T.shift s + (k + l) ≤ dq
  shift_prev : ∀ s, T.shift s ≤ k ∨ ∃ s', T.shift s' < T.shift s ∧ T.shift s ≤ T.shift s' + k
  shift_top : ∃ s, T.shift s + (k + l) = dq
  uΓ : SubUnif T.decΓ
  uβ : SubUnif T.decβ
  pos : PosOk T.grind T.pos T.logN l g

end TailB

end Sylvanite.Nizk
