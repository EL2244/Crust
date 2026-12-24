import Rime.Counted.Kept.Claim
import Rime.Counted.Proof.Answers.Nums
import Rime.Counted.Proof.Library.Circuit.StateView
open Cost Cost.Circuit
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Kept
open Classical Finset Common Cost.Val Rime.Keygen Rime.Counted
open Rime
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (Hash Ans Signs marker forger lift)
open Cost.Kept (Table value Truly)
open Rime.Counted.Answers (Tier Gp Nd Num Reg)
open Cost.Data (code)
open scoped ENNReal

structure Bill where (q t₀ t₁ t₂ e₀ e₁ e₂ e₃ : ℕ) (base : Tier) (more : List (ℕ × ℕ × Tier))
def Bill.takes (P : Bill) (g m : ℕ) : ℕ := P.t₀ + P.t₁ * m.size + P.t₂ * (g + 1600)
def Bill.ends (P : Bill) (j a g m r p : ℕ) : ℕ :=
  P.e₀ * r + P.e₁ * m.size + P.e₂ * g * ((8 * r + P.e₃) / 1088) + P.base.at a g (p - 1) +
    (P.more.map fun e => if e.1 ≤ block j * m + r ∧ block j * m + r ≤ e.2.1 then e.2.2.at a g (p - 1) else 0).sum
def Bill.add (P : Bill) (n : ℕ) : Bill := { P with base := { P.base with u := P.base.u + n } }
def fields (T : Tier) : List ℕ := [T.u, T.r, T.rr, T.g, T.s, T.sa, T.sg]
def Bill.Under (P : Bill) (c : ℕ → ℕ) (j : ℕ) : Prop := let c (n : ℕ) := c (220 + 70 * j + n)
  (∀ n < 8, [P.t₀, P.t₁, P.t₂, P.q, P.e₀, P.e₁, P.e₂, P.e₃].getD n 0 ≤ c n) ∧ (∀ n < 7, (fields P.base).getD n 0 ≤ c (10 + n)) ∧
  P.more.length ≤ 5 ∧ ∀ t < P.more.length, let e := P.more.getD t (0, 0, .zero)
    c (17 + 9 * t) ≤ e.1 ∧ e.2.1 ≤ c (18 + 9 * t) ∧ ∀ n < 7, (fields e.2.2).getD n 0 ≤ c (19 + 9 * t + n)
instance {P : Bill} {c j} : Decidable (P.Under c j) := by unfold Bill.Under; infer_instance
variable (x : Caps)
def Priced (i j : ℕ) (C : Chain) (E : Library) (T : Table → Prop) (a : Code) (φ : Shape) (P : Bill) (v : Val) : Prop :=
  ∀ a' g, Chained x i j C E T a φ a' g P.q (P.takes g) (P.ends j a' g) v
def text (C : ℕ → Chain) : ℕ := ∑ j ∈ range 2, ((C j).step.size + (C j).fin.size)

def head (u m : ℕ) : ℕ := u % 2 ^ (1088 * min (m + 1) 7)
def Tests (want : Bytes → ℕ) (feed test : Code) (q u u' v v' : ℕ) : Prop := ∃ (K : ℕ → ℕ → Val) (P : Shape → Prop),
  (∀ z, K z 0 = num 0) ∧ P (.known (num 0)) ∧ (∀ t, P t → t.whole ≤ q) ∧
  (∀ E w z m, value E w feed (pair (pair (num m) (num (z / 2 ^ (1088 * m) % 2 ^ 1088))) (pair (num (head z m)) (K z m))) = some (K z (m + 1))) ∧
  (∀ E w (y : Bytes) m r, r < 136 → y.length = 136 * m + r → let z := (code y).nat
    value E w test (pair (pair (code (m, r)) (num (z / 2 ^ (1088 * m)))) (pair (num (head z m)) (K z m))) = some (num (want y))) ∧
  (∀ L a g m, Gp L a g feed (Nd (Nd (Answers.Is m) (Reg 1088 1088)) (Nd (Reg 1 7616) P)) P (u + u' * m.size)) ∧
  ∀ L a g m r, r < 136 → Gp L a g test (Nd (Nd (Nd (Answers.Is m) (Answers.Is r)) (Reg (8 * r + 1) (8 * r + 1))) (Nd (Reg 1 7616) P)) (Answers.Num 1 1) (v + v' * m.size)

section
variable {I' Q' α' : Type} [Cost.Data Q'] {R' : Q' → Type} [∀ z, Cost.Data (R' z)]
def AnsCert (i s s' : ℕ) (c : ℕ → ℕ) (P : ℕ → Bill) (X : Counted.Chain x I' R' α') [Merges x X.V] (lay : I' → PMF Wide.Patch) (at₀ : X.σ → Option Key)
    (view : X.σ × Wide.Patch → Val → Prop) (φ : Shape) : Prop := x.ρ ∈ Rime.rows → Bound.Fit (G := x.G) x.U x.dl → x.W.qRun < 2 ^ 256 →
  ∃ thin a C, a.size ≤ s ∧ text C ≤ s' ∧ Cost.Plain (fun _ => i = 4) a (c 3) ∧
    (∀ D z, Quantum.Same ((flat' x X lay (fat x X at₀)).run D z) ((flat' x X lay thin).run D z)) ∧
    (∀ t z, ¬ Shake.long z → Law.Calls (Sum.elim (fun _ => false) turns) (thin t z) 0) ∧ ∀ D y θ t v, view t v →
      Answers x (library x D y i) y i c θ (thin t) a φ v ∧ ∀ j < 2, ∀ t',
        Priced x i j (C j) (library x D y i) (Kept.Truly (library x D y i) R' (2 ^ 23)) (.comp a toView) (Circuit.beside φ) (P j) (pair t' v)
end
def KemAns (s s' : ℕ) (c : ℕ → ℕ) (P : ℕ → Bill) : Prop :=
  ∀ r j m, AnsCert x 1 s s' c P (kemChain x r j m) (fun _ => pure 0) (fun _ => none) (fun _ _ => True) nought
def PrfAns (s s' : ℕ) (c : ℕ → ℕ) (P : ℕ → Bill) : Prop := ∀ r j, AnsCert x 2 s s' c P (prfChain x r j) (fun _ => pure 0) (fun _ => none)
  (fun t v => ∃ n, dataAt n t.1.1.2.2.data v) dataForm
def KeyAns (s s' : ℕ) (c : ℕ → ℕ) (P : ℕ → Bill) : Prop := ∀ r, AnsCert x 3 s s' c P (keyChain x r) (fun i => patch i.1) (latRho x r)
  (fun t => LatView x t.1.1.1.1.2.2.1.data t.1.1.1.2.2 t.1.2.2 t.2) (latForm x)
def SisAns (s s' : ℕ) (c : ℕ → ℕ) (P : ℕ → Bill) : Prop := ∀ r, AnsCert x 4 s s' c P (sisChain x r) (fun i => patch i.1) (latRho x r)
  (fun t => LatView x t.1.1.1.1.2.2.1.data t.1.1.1.2.2 t.1.2.2 t.2) (latForm x)

section
variable (D : Val → PMF ℤ) (i : ℕ) (c : ℕ → ℕ) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)]
  [Cost.Data α'] [Nonempty α'] (below : Q' → Bool) (held : Adversary x → I' → Prog Q' R' α') (e : ℕ → ℝ≥0∞)
def Solved : Prop := ∃ M, ∀ y A, Brief x A → Fast x D y i c (ownSteps x y c) A M I' R' α' below ∧ ∀ z : I', (code z).size ≤ 2 ^ 18 →
  Close (2 ^ 23) (e (ownSteps x y c)) (held A z) ((layer x D y i Sum.isLeft M I' R' α').run A z)
end
def Parts (c : Row → ℕ → ℕ → ℕ) : Prop := ∀ (x : Caps) D, Hyps x D → let L (A : Adversary x) := (lift x.C x.S).run A
  (∀ use (j : HonestParty x.G), Solved x D 0 (c x.ρ 0) (B 2592) (Signs x.L Bytes) (Option (Signed × Bytes)) Sum.isLeft
    (fun A => (forger x.C x.S use j).run ((marker x.C x.S).run A)) fun _ => 0) ∧ ∀ r < x.W.qG,
  (∀ j < x.ρ.n ^ 2, ∀ m, Solved x D 1 (c x.ρ 1) (B 1568 × B 1568 × Key) Decaps Bool (fun _ => false) (fun A => heldKem x (L A) r j m)
    fun _ => 1 / 2 ^ 1001) ∧
  (∀ j, Solved x D 2 (c x.ρ 2) Unit Use.Ans Bool (fun _ => false) (fun A => heldPrf x (L A) r j) fun _ => 1 / 2 ^ 1001) ∧
  Solved x D 3 (c x.ρ 3) (Mat × Vec 6 Fq) Nothing Bool (fun _ => false) (fun A => heldKey x (L A) r) (fun T => 2 * x.ε * T) ∧
  Solved x D 4 (c x.ρ 4) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution (fun _ => true) (fun A => heldSis x (L A) r) fun T => 2 * x.ε * T
end Rime.Counted.Kept
