import Faest.QProof.RecDefs
import Faest.QProof.Tri
/-! The Efron–Stein split of a purified state. -/
namespace Faest
namespace Rc
open Prog
variable {m d : Nat}

noncomputable def PA (x : Query) (g : PState m d) : PState m d := fun H w => avg fun a => g (upd H x a) w
def psub (g h : PState m d) : PState m d := fun H => qsub (g H) (h H)
noncomputable def PB (x : Query) (g : PState m d) : PState m d := psub g (PA x g)

abbrev Form (m d : Nat) := List Query → PState m d → Rat

noncomputable def tr (x : Query) (G : Form m d) : Form m d := fun S g => G S (PA x g) + G (x :: S) (PB x g)
noncomputable def sp : List Query → Form m d → PState m d → Rat
  | [], G, g => G [] g
  | x :: ws, G, g => sp ws (tr x G) g

theorem avg_sub {α : Type} [Enum α] (f g : α → Rat) : avg (fun a => f a - g a) = avg f - avg g := by
  have h := avg_add f (fun a => -1 * g a)
  rw [avg_mul_left] at h
  rw [avg_congr (g := fun a => f a + -1 * g a) fun _ => by grind, h]; grind

theorem PA_sub (x) (g h : PState m d) : PA x (psub g h) = psub (PA x g) (PA x h) := by
  funext H w; exact avg_sub _ _
theorem PA_upd (x) (g : PState m d) (H a) : PA x g (upd H x a) = PA x g H := by
  funext w; simp only [PA, upd_upd]
theorem PA_PA (x) (g : PState m d) : PA x (PA x g) = PA x g := by
  funext H w; show avg (fun a => PA x g (upd H x a) w) = _; simp only [PA_upd, avg_const]
theorem PA_comm (x y) (g : PState m d) : PA x (PA y g) = PA y (PA x g) := by
  by_cases e : x = y
  · rw [e]
  · funext H w; simp only [PA]; rw [avg_comm]; simp only [upd_comm H e]
theorem PA_PB (x y) (g : PState m d) : PA x (PB y g) = PB y (PA x g) := by
  simp only [PB, PA_sub, PA_comm x y]
theorem PB_sub (x) (g h : PState m d) : PB x (psub g h) = psub (PB x g) (PB x h) := by
  simp only [PB, PA_sub]; funext H w; simp only [psub, qsub]; grind
theorem PB_comm (x y) (g : PState m d) : PB x (PB y g) = PB y (PB x g) := by
  simp only [PB, PA_sub, PA_comm x y]; funext H w; simp only [psub, qsub]; grind
theorem PB_PB (x) (g : PState m d) : PB x (PB x g) = PB x g := by
  simp only [PB, PA_sub, PA_PA]; funext H w; simp only [psub, qsub]; grind

theorem sp_mono {ws} {G G' : Form m d} (h : ∀ S, S.Sublist ws → ∀ g, G S g ≤ G' S g) (g) :
    sp ws G g ≤ sp ws G' g := by
  induction ws generalizing G G' with
  | nil => exact h [] (.refl _) g
  | cons x ws ih =>
    refine ih fun S hs g => ?_
    have := h S (hs.cons x) (PA x g)
    have := h (x :: S) (hs.cons_cons x) (PB x g)
    simp only [tr]; grind
theorem sp_add (ws) (G G' : Form m d) (g) :
    sp ws (fun S g => G S g + G' S g) g = sp ws G g + sp ws G' g := by
  induction ws generalizing G G' with
  | nil => rfl
  | cons x ws ih =>
    simp only [sp, ← ih]; congr 1; funext S g; simp only [tr]; grind
theorem sp_mul (ws) (c : Rat) (G : Form m d) (g) : sp ws (fun S g => c * G S g) g = c * sp ws G g := by
  induction ws generalizing G with
  | nil => rfl
  | cons x ws ih =>
    simp only [sp, ← ih]; congr 1; funext S g; simp only [tr]; grind
theorem sp_zero (ws) (g : PState m d) : sp ws (fun _ _ => 0) g = 0 := by
  have := sp_mul ws 0 (fun _ _ => 0) g; simpa using this
theorem sp_lsum {J : Type} (ws) (l : List J) (G : J → Form m d) (g) :
    sp ws (fun S g => lsum l fun j => G j S g) g = lsum l fun j => sp ws (G j) g := by
  induction l with
  | nil => exact sp_zero ws g
  | cons j l ih => simp only [lsum_cons, sp_add, ih]
theorem sp_nonneg {ws} {G : Form m d} (h : ∀ S g, 0 ≤ G S g) (g) : 0 ≤ sp ws G g := by
  have := sp_mono (ws := ws) (G := fun _ _ => 0) (fun S _ g => h S g) g
  rwa [sp_zero] at this

/-- `U` is additive and commutes with averaging over the points `ws`. -/
structure Comm (ws : List Query) (U : PState m d → PState m d) : Prop where
  sub : ∀ g h, U (psub g h) = psub (U g) (U h)
  pa : ∀ y ∈ ws, ∀ g, PA y (U g) = U (PA y g)

theorem sp_op {ws U} (h : Comm ws U) (G : Form m d) (g) :
    sp ws G (U g) = sp ws (fun S g => G S (U g)) g := by
  induction ws generalizing G with
  | nil => rfl
  | cons x ws ih =>
    simp only [sp]
    rw [ih ⟨h.sub, fun y hy => h.pa y (List.mem_cons_of_mem _ hy)⟩]
    congr 1; funext S g
    simp only [tr, PB, h.pa x List.mem_cons_self, h.sub]

def PermInv (G : Form m d) : Prop := ∀ S S', S.Perm S' → ∀ g, G S g = G S' g
theorem PermInv.tr {G : Form m d} (h : PermInv G) (x) : PermInv (tr x G) := fun S S' p g => by
  simp only [Rc.tr, h S S' p, h _ _ (p.cons x)]
theorem sp_perm {ws ws' : List Query} (p : ws.Perm ws') {G : Form m d} (h : PermInv G) (g) :
    sp ws G g = sp ws' G g := by
  induction p generalizing G with
  | nil => rfl
  | cons x _ ih => exact ih (h.tr x)
  | swap x y l =>
    simp only [sp]; congr 1; funext S g
    simp only [tr, PA_comm x y, PA_PB, PB_comm x y, h _ _ (List.Perm.swap x y S)]; grind
  | trans _ _ ih1 ih2 => rw [ih1 h, ih2 h]

/-- A form that splits along every point is its own split. -/
theorem sp_const {ws} {F : PState m d → Rat} (h : ∀ y ∈ ws, ∀ g, F (PA y g) + F (PB y g) = F g) (g) :
    sp ws (fun _ => F) g = F g := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    have : tr x (fun _ => F) = fun _ => F := by funext S g; exact h x List.mem_cons_self g
    rw [sp, this]; exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem qnorm_eq (ψ : QState d) : qnorm ψ = lsum (List.finRange d) fun w => ψ w * ψ w := sumFin_eq _ _
theorem qn_nonneg (ψ : QState d) : 0 ≤ qnorm ψ := by rw [qnorm_eq]; exact lsum_nonneg fun _ _ => sq_pos _

theorem avg_pyth {Y : Type} [Enum Y] [Nonempty Y] (f : Y → Rat) :
    avg f * avg f + avg (fun a => (f a - avg f) * (f a - avg f)) = avg fun a => f a * f a := by
  have : avg (fun a => (f a - avg f) * (f a - avg f)) =
      avg fun a => f a * f a + ((-2 * avg f) * f a + avg f * avg f) := avg_congr fun a => by grind
  rw [this, avg_add, avg_add, avg_mul_left, avg_const]; grind

/-- Pythagoras for vectors indexed by the value at one point. -/
theorem vec_pyth {Y : Type} [Enum Y] [Nonempty Y] (g : Y → QState d) :
    qnorm (fun w => avg fun a => g a w) + avg (fun a => qnorm (qsub (g a) fun w => avg fun b => g b w))
      = avg fun a => qnorm (g a) := by
  simp only [qnorm_eq, avg_lsum, qsub, ← lsum_add]
  exact lsum_congr fun w _ => avg_pyth fun a => g a w

/-- The weighted norm. -/
noncomputable def Wt (L : List Query) (ω : Fn m → Rat) (g : PState m d) : Rat :=
  E0 L fun H => ω H * qnorm (g H)

theorem Wt_nonneg {L} {ω : Fn m → Rat} (h : ∀ H, 0 ≤ ω H) (g : PState m d) : 0 ≤ Wt L ω g :=
  Es_nonneg fun H => Rat.mul_nonneg (h H) (qn_nonneg _)
theorem Wt_mono {L} {ω ω' : Fn m → Rat} (h : ∀ H, ω H ≤ ω' H) (g : PState m d) : Wt L ω g ≤ Wt L ω' g :=
  Es_mono fun H => Rat.mul_le_mul_of_nonneg_right (h H) (qn_nonneg _)

theorem Wt_pyth {L x} (hx : x ∈ L) {ω : Fn m → Rat} (h : ∀ H a, ω (upd H x a) = ω H) (g : PState m d) :
    Wt L ω (PA x g) + Wt L ω (PB x g) = Wt L ω g := by
  unfold Wt E0
  rw [← Es_add, Es_resample hx, Es_resample hx (fun H => ω H * qnorm (g H))]
  refine Es_congr fun H => ?_
  simp only [h, PB, psub, PA_upd, avg_add, avg_mul_left, avg_const]
  rw [← vec_pyth fun a => g (upd H x a)]
  simp only [Rat.mul_add]; rfl

end Rc
end Faest
