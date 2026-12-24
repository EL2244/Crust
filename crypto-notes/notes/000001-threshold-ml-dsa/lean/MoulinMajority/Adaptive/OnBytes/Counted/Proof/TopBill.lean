import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
/-! # What a table of numbers pays, and the lengths of keys and replies -/
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code
open Common Cost Cost.Val
open MoulinMajority.Counted (Caps Prices bits Forgery.steps)
open MoulinMajority.Counted.Programs (Lin.at)
open MoulinMajority.Counted.Forgery (far)
open MoulinMajority.Adaptive.OnBytes.Counted (Call)
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup} {x : Caps} {y : Prices} {η : ℕ} {c c' : ℕ → ℕ}

/-- The five places from i on pay the form l. -/
def Under (c : ℕ → ℕ) (i : ℕ) (l : MoulinMajority.Counted.Programs.Lin) : Prop :=
  l.a + l.b * (2 ^ 20 + 2) ≤ c i ∧ l.b ≤ c (i + 1) ∧ l.t * 2 ^ 18 + l.z ≤ c (i + 2) ∧ l.t * 8 ≤ c (i + 3) ∧ l.b * 49155 ≤ c (i + 4)
theorem Under.le {i l} (h : Under c i l) : l.at (price x y η) (far (bits x) y.g) y.g ≤ Counted.bill x y η c i := by
  have := Nat.mul_le_mul_left l.t (MoulinMajority.Counted.Programs.far_le x y.g)
  have := Nat.mul_le_mul_right (x.B + y.σ + y.γ) h.2.1; have := Nat.mul_le_mul_left y.g h.2.2.1
  have := Nat.mul_le_mul_left (y.g * (x.B / 1088 + 1)) h.2.2.2.1; have := Nat.mul_le_mul_right η h.2.2.2.2; have := h.1
  unfold Lin.at price Adaptive.Code.price MoulinMajority.Counted.bits Counted.bill Adaptive.Counted.bill at *; nlinarith
/-- The table c pays six steps more than c' for each query. -/
def More (c' c : ℕ → ℕ) : Prop := ∀ j < 5, c' (48 + 16 * j) + 6 ≤ c (48 + 16 * j) ∧ c' (49 + 16 * j) = c (49 + 16 * j) ∧ c' (50 + 16 * j) = c (50 + 16 * j)
theorem More.steps (h : More c' c) {j : ℕ} (hj : j < 5) (ℓ : ℕ) : Forgery.steps y c' j ℓ + 6 ≤ Forgery.steps y c j ℓ := by
  have := h j hj; simp only [Forgery.steps, this.2]; omega
instance : ∀ z : Call G, Inj z.Reply := fun z => by
  cases z <;> first | infer_instance | exact ⟨fun _ _ h => h⟩
theorem keys_sized {z : Party G → Bytes} {w : Val} (h : hostKeys z w) : sized (2 ^ 18 * G.n + 1) z w := by
  have e := listed_sized h
  obtain ⟨g, -, hg⟩ := h
  exact ⟨e, e ▸ (size_fun' (b := 2 ^ 17) fun i => (hg i).1 ▸ (hg i).2).trans (by omega)⟩
theorem reply_sized {β b f b'} {z : Call G} {r w} (u : (topPort β b f).reply z r w) (h : 2 ^ 38 ≤ b')
    (h' : z matches .fall _ → 2 ^ 17 * (b + 300) + 8 ≤ b') : sized b' r w := by
  cases z
  case h | a | hash | g | prf => exact u.elim
  case fall => exact ⟨u.1, u.2.trans (h' rfl)⟩
  all_goals exact ⟨u.1, u.2.trans h⟩
end MoulinMajority.Adaptive.OnBytes.Code
