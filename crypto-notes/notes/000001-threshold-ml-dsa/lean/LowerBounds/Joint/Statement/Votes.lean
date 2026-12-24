import LowerBounds.Joint.Statement.Shares

/-!
# Votes that are linear shares of one response

Statements only; `LowerBounds.Joint.Main` proves each claim.

In threshold BLS a vote is a share of the signature. The same shape for ML-DSA shares the nonce and the key on
polynomials of degree `d = T - 1`, and a vote is `yᵢ + c sᵢ`. By `ClaimShamirBlind` (for the pair of shares) voters cannot
reject, and by `ClaimInsider` any `T` votes give the response.
* `ClaimSlots`: how many messages a leader completes in one view of consensus by showing different proposals to disjoint groups.
* `ClaimPool`: `K` nonce vectors, combined linearly with public coefficients, give the key at the answer `K + 1`.
* `ClaimMaterial`: secret material of dimension `D`, used linearly in `r` answers, leaves about `D / r` dimensions of
  the key unknown.
* `ClaimNoBlame`, `ClaimBlame`: given all `N` votes and the true response, and no check on single shares (an image, a MAC or a
  proof), votes name their cheaters exactly when `N + 1 ≥ T + 2 f`. A missing vote counts as a missing party.

Answers in `ClaimPool` and `ClaimMaterial` are exact and all shown. The bound `ε` on the masses of challenges is a premise.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-- **Completions in one view.** A leader that holds the `g < T` shares of `C` can show a different proposal to each of
`⌊(N - g) / (T - g)⌋` disjoint groups of `T - g` others, each of which makes a signer set with `C`. This number is at most
`K` exactly when `g < T - (N - T) / K`. -/
def ClaimSlots : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (C : Finset ι) (T K : ℕ), #C < T → T ≤ Fintype.card ι → 0 < K →
    (∃ group : Fin ((Fintype.card ι - #C) / (T - #C)) → Finset ι, (∀ i, Disjoint C (group i) ∧ #(C ∪ group i) = T) ∧
      ∀ i j, i ≠ j → Disjoint (group i) (group j)) ∧
    ((Fintype.card ι - #C) / (T - #C) ≤ K ↔ (#C : ℝ) < T - (Fintype.card ι - T) / K)

/-- No value of `φ (c j)` has weight above `ε`, for any of the independent challenges `c j`. -/
def Spread {J C F : Type} [Fintype C] [DecidableEq F] (P : Inputs fun _ : J => C) (φ : C → F) (ε : ℝ) : Prop :=
  ∀ j v, ∑ x ∈ univ.filter (fun x => φ x = v), P.p j x ≤ ε

/-- The public data `a j` of answer `j` are fixed before its challenge: they read the earlier challenges alone. -/
def Before {n : ℕ} {C R : Type} (a : Fin n → (Fin n → C) → R) : Prop :=
  ∀ j c c', (∀ i < j, c i = c' i) → a j c = a j c'

open Classical in
/-- **A pool of nonces.** Read `R_q` at its `L` prime factors, each a copy of the field `F`, where the challenge `x` acts
as `φ p x`. Answer `j` is `∑ₖ aⱼₖ Yₖ + cⱼ s` with `K` nonce vectors `Y` and public coefficients `a`. After `K + 1` answers,
except with chance `L ε`, public weights cancel all nonces at every factor and leave the key. -/
def ClaimPool : Prop :=
  ∀ {F C M : Type} [Field F] [DecidableEq F] [Fintype C] [AddCommGroup M] [Module F M] (K L : ℕ)
    (P : Inputs fun _ : Fin (K + 1) => C) (φ : Fin L → C → F) (ε : ℝ)
    (a : Fin (K + 1) → (Fin (K + 1) → C) → Fin L → Fin K → F), (∀ p, Spread P (φ p) ε) → Before a →
    P.mean (fun c => if ∀ p, ∃ wt : Fin (K + 1) → F, ∀ (Y : Fin K → M) (s : M),
      ∑ j, wt j • (∑ k, a j c p k • Y k + φ p (c j) • s) = s then 0 else 1) ≤ L * ε

/-- The keys that `r` answers `Bⱼ u + cⱼ s` cannot tell from zero: those `s` for which some `u` makes all answers zero.
Two keys fit the same answers exactly when their difference lies here. The key has `l` entries at each of `L` factors. -/
def unknownKeys {F U : Type} [Field F] [AddCommGroup U] [Module F U] {L l r : ℕ}
    (B : Fin r → U →ₗ[F] (Fin L → Fin l → F)) (c : Fin r → Fin L → F) : Submodule F (Fin L → Fin l → F) where
  carrier := {s | ∃ u, ∀ j, B j u + (fun p i => c j p * s p i) = 0}
  zero_mem' := ⟨0, fun j => by ext; simp⟩
  add_mem' := fun ⟨u, hu⟩ ⟨u', hu'⟩ => ⟨u + u', fun j => by
    ext p i; have := congrFun₂ (hu j) p i; have := congrFun₂ (hu' j) p i; simp at *; grind⟩
  smul_mem' := fun t s ⟨u, hu⟩ => ⟨t • u, fun j => by
    ext p i; have := congrFun₂ (hu j) p i; simp at *; grind⟩

/-- **Secret material is spent.** Let `r` answers be `Bⱼ u + cⱼ s` for secret material `u` in a space of dimension `D` and
public linear maps `Bⱼ`. Then the unknown part of the key has expected dimension at most `D / r + L l ε`. -/
def ClaimMaterial : Prop :=
  ∀ {F U : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (L l r : ℕ) (P : Inputs fun _ : Fin r => Fin L → F) (ε : ℝ)
    (B : Fin r → (Fin r → Fin L → F) → U →ₗ[F] (Fin L → Fin l → F)),
    0 < r → (∀ p, Spread P (· p) ε) → Before B →
    P.mean (fun c => Module.finrank F (unknownKeys (fun j => B j c) c)) ≤ Module.finrank F U / r + L * l * ε

/-- The votes sent when party `i` holds the pair `sh i` of nonce and key shares and decides by the rule `R`. -/
def votes {F M ι : Type} [Field F] [AddCommGroup M] [Module F M] (c : M →ₗ[F] M) (R : ι → M × M → Bool)
    (sh : ι → M × M) (i : ι) : Option M := if R i (sh i) then some ((sh i).1 + c (sh i).2) else none

/-- **No blame.** Let `Y` and `Y'` be disjoint sets of parties that leave out exactly `d - 1 = T - 2` parties. There are
nonzero errors `δ` such that a run in which `Y` adds `δ` to its nonce shares and a run in which `Y'` subtracts `δ` show
the same votes, with the same nonce and key. So a judge who names a party of `Y` in the first run does so as often in
the second, where `Y` is honest. Sets of at most `f` parties each exist when `N + 2 ≤ T + 2 f`, as at `N = 3 f + 1`,
`T = 2 f + 1` and `f ≥ 2`. The judge reads the votes and nothing tied to single shares. -/
def ClaimNoBlame : Prop :=
  ∀ {F M ι : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype M] [Nontrivial M] [Fintype ι] [DecidableEq ι]
    (d : ℕ) (x : ι → F) (Y Y' : Finset ι), Function.Injective x → (∀ i, x i ≠ 0) → Disjoint Y Y' →
    #(Y ∪ Y')ᶜ + 1 = d → ∃ δ : ι → M, (∀ i ∈ Y ∪ Y', δ i ≠ 0) ∧
      ∀ (ys : M × M) (c : M →ₗ[F] M) (R : ι → M × M → Bool) (judge : (ι → Option M) → ℝ),
        ∑ b : Fin d → M × M, judge (votes c R fun i => share ys b (x i) + if i ∈ Y then (δ i, 0) else 0) =
        ∑ b : Fin d → M × M, judge (votes c R fun i => share ys b (x i) - if i ∈ Y' then (δ i, 0) else 0)

/-- **The bound is sharp.** If `N + 1 ≥ T + 2 f`, votes that fit one polynomial through the response `z` outside a set
of at most `f` parties fit no other in that way, so the wrong votes are known. This needs every vote and the true `z`. -/
def ClaimBlame : Prop :=
  ∀ {F M ι : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype M] [Fintype ι] [DecidableEq ι]
    (d f : ℕ) (x : ι → F), Function.Injective x → (∀ i, x i ≠ 0) → d + 2 * f ≤ Fintype.card ι →
    ∀ (z : M) (b b' : Fin d → M) (v : ι → M) (C C' : Finset ι), #C ≤ f → #C' ≤ f →
      (∀ i ∉ C, v i = share z b (x i)) → (∀ i ∉ C', v i = share z b' (x i)) → b = b'

end LowerBounds.Joint
