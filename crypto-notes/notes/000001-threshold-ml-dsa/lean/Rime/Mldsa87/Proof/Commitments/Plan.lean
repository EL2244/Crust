import Rime.Mldsa87.Proof.Commitments.Spec
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding (Ex ind Scheme)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)

def Interp : Prop := ∀ (n : ℕ) (η C : ℝ) (f a : (Fin n → Bool) → ℝ) (pR pG : (Fin n → Bool) → Fin n → ℝ),
  η ≤ 1 → 1 ≤ C → (∀ κ θ, 0 ≤ pR κ θ) →
  (∀ κ θ, f (update κ θ true) - f (update κ θ false) = (1 - η) * (pG κ θ - pR κ θ)) →
  (∀ κ θ, (1 - η) * pG κ θ ≤ f (update κ θ true)) → (∀ κ θ, (1 - η) * pR κ θ ≤ f (update κ θ false)) →
  (∀ κ, ∑ θ, pR κ θ ≤ C * (∑ θ, pG κ θ + a κ)) →
  ∃ Z : ℝ, 0 ≤ Z ∧ Z ≤ Real.exp ((C - 1) * n) * C ∧ f (fun _ => false) ≤
    Real.exp ((C - 1) * n) * f (fun _ => true) + (1 - η) * Z * ∑ κ, (kinds C n κ).toReal * a κ

variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)
local notation "T" => Tape M U Y X Hn Dm Dt

structure Fine : Prop where
  η₁_pos : 0 < H.η₁
  η₁_le : H.η₁ ≤ 1
  η₂_nonneg : 0 ≤ H.η₂
  η₂_le : H.η₂ ≤ 1
  sound : ∀ A, Sound (H.S A).ok H.pass (H.V A)
def first (A : 𝒜) (k : ℕ) (θ : Fin n) : PMF T := mix H.η₁
  (if θ.val < k then H.typeU A else (H.S A).PR.bind fun R => H.mute A ((H.S A).D false R)) (H.plain A false)
def one (A : 𝒜) (θ : Fin n) (asked : Bool) (κ : Fin n → Bool) (L : PMF T) : ℝ≥0∞ :=
  W (upon (H.V A) θ asked) (update (H.typed A κ) θ L)
def comp (A : 𝒜) (K : Rm → PMF T) (b : Bool) (θ : Fin n) (κ : Fin n → Bool) (k : ℕ) : ℝ≥0∞ :=
  Ex (H.PS A) fun R => Ex (H.PP A) fun R' =>
    W (upon (H.V A) θ true) (update (H.others A κ ((H.S A).D b R) k) θ (K (R + R')))
def singles (A : 𝒜) (J : Challenge n Rm U Dm Hn) (κ : Fin n → Bool) : ℝ≥0∞ :=
  ∑ x : Fin n × M, H.marked A J κ fun y => decide (y = x)

def Drop : Prop := H.Fine → ∀ b : ℝ≥0, 1 ≤ b → H.Smooth b → ∀ A, H.Good A →
  W (H.V A) (fun _ => (H.S A).PR.bind (H.realWith A (1 - (1 - H.η₁) * (1 - H.η₂)))) ≤ b ^ n * W (H.V A) (H.first A 0)
def Cols : Prop := H.Fine → (Ex H.ν fun A => W (H.V A) (H.first A 0)).toReal =
  (Ex H.ν fun A => W (H.V A) (H.typed A fun _ => false)).toReal +
    H.η₁ * ∑ θ, H.gap (fun A => (H.S A).PR) fun A => H.testU A θ
def Never : Prop := H.Fine → ∀ A θ κ,
  (∀ b : ℝ≥0, H.Smooth b → H.Good A →
    H.one A θ false κ (H.plain A false) ≤ b * Ex (H.S A).PR fun R => H.testN A false θ κ ((H.S A).D false R)) ∧
  H.one A θ false κ ((H.S A).PR.bind (H.gadget A (H.late A))) =
    (Ex (H.S A).PR fun R => H.testN A true θ κ ((H.S A).D false R)) ∧
  Ex (unif Dm) (H.testN A true θ κ) = Ex (unif Dm) (H.testN A false θ κ)
def Conv : Prop := ∀ cc : ℝ≥0, H.Splits cc → ∀ A K b θ κ,
  H.one A θ true κ ((H.S A).PR.bind K) ≤ cc * H.comp A K b θ κ 0 ∧
  H.comp A K b θ κ 0 ≤ cc * H.one A θ true κ ((H.S A).PR.bind K)
def Comp : Prop := H.Fine → ∀ b θ κ, (Ex H.ν fun A => H.comp A (H.kind A b) b θ κ n).toReal =
  (Ex H.ν fun A => H.comp A (H.kind A b) b θ κ 0).toReal +
    H.η₁ * ∑ θ', H.gap H.PP fun A => H.testS A b θ θ' κ
def Lazy : Prop := H.Fine → ∀ x e y : ℝ, 0 < y → 0 ≤ e → ∀ A, H.Good A → Entries (H.V A) H.far x e → ∀ μ θ asked R,
  W (upon (H.V A) θ asked) (update μ θ (H.gadget A (H.late A) R)) ≤
    ENNReal.ofReal (1 + y) * (W (upon (H.V A) θ asked) (update μ θ (H.gadget A (H.opened A) R)) + ENNReal.ofReal e) +
      ENNReal.ofReal ((1 + 1 / y) * x ^ 2) + Ex (H.S A).mu fun d => ind (¬ H.serves A d)
def SlopeReal : Prop := H.Fine → ∀ b ch : ℝ≥0, 1 ≤ b → H.Smooth b → ∀ J, H.Hinted J ch → ∀ A, H.Good A → ∀ κ,
  ENNReal.ofReal H.η₁ * ∑ θ, H.comp A (H.kind A false) false θ κ n ≤
    ch * b ^ n * (ENNReal.ofReal H.share * H.singles A (J false A) κ)
def SlopeGadget : Prop := H.Fine → ∀ b ch : ℝ≥0, 1 ≤ b → H.Smooth b → ∀ J, H.Hinted J ch → ∀ A, H.Good A → ∀ κ,
  ENNReal.ofReal H.share * H.singles A (J true A) κ ≤
    ch * b ^ n * (ENNReal.ofReal H.η₁ * ∑ θ, H.comp A (H.gadget A (H.late A)) true θ κ n)
def Rates : Prop := H.Fine → ∀ c, (∀ A, H.Good A → Marks (H.V A) c) → ∀ (J : 𝒜 → Challenge n Rm U Dm Hn) κ,
  let v := fun b => (Ex H.ν fun A => ind (H.Good A) * H.marked A (J A) κ b).toReal
  Mark.Grows v c ∧ v (fun _ => false) = 0 ∧
  Mark.slope v = (Ex H.ν fun A => ind (H.Good A) * H.singles A (J A) κ).toReal ∧
  (∀ z, 0 ≤ z → z ≤ 1 → Mark.rate v z = (Ex H.ν fun A => ind (H.Good A) * H.testA A z κ (J A)).toReal) ∧
  (∀ A z, H.testA A z κ (J A) ≤ 1) ∧ ∀ A, H.singles A (J A) κ ≠ ⊤ ∧ H.singles A (J A) κ ≤ Fintype.card (Fin n × M)
end Hop
end Rime.Lemmas.OneRound.Tok
