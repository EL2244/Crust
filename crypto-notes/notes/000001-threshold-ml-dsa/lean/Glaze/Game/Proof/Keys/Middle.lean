import Glaze.Game.Proof.Keys.Plan
/-! # From random streams to ideal tags and tosses, and the two ways to win -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Channels Function Classical
open Moulin.Engine (Setup Face After Crs Piece Rules)
open OnWire (limits desk)
open MoulinUnaided.EngineWire hiding openGame chance cost compile wired ActAlike Move midGame whole open_whole mid_whole
open scoped ENNReal
variable {G : Setup} {α : Type} {F : Face G} {Φ : Suite G} (ρ : Moulin.Engine.Rules G)

theorem random_from (K : After F α) (W : F.I × Crs G → MoulinUnaided.EngineWire.Code F Φ α) {n q : ℕ}
    (hW : ∀ {o : Prim Φ → Bool} {a b c}, Weighs o a b c → ∀ x, (W x).Calls (onPrim o) ((256 * a + 4 * c) * n + b * q)) :
    (Env.random K.ν).Pr (aside (fun _ => Common.unif _) (From.openGame ρ K W)) ≤ (Env.random K.ν).Pr (From.midGame ρ K W) + MoulinUnaided.EngineWire.guesses Φ n q := by
  have calls {o : Prim Φ → Bool} {a b c} (w : Weighs o a b c) : (From.whole ρ K W).Calls o ((256 * a + 4 * c) * n + b * q) :=
    fun s y => calls_inside _ _ (hW w _) _
  have c := prims_le MoulinUnaided.committed_tosses (calls (o := isTest) (a := 1) (b := 0) (c := 0) fun x => by simp)
    (calls (o := isHash) (a := 0) (b := 1) (c := 0) fun x => by simp) (calls (o := isStep) (a := 0) (b := 0) (c := 1) fun x => by simp)
  rw [← From.open_whole, ← From.mid_whole] at c
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) : x / Fintype.card Piece ≠ ⊤ := ENNReal.div_ne_top hx (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have f1 := fin (2 * (((256 * 0 + 4 * 0) * n + 1 * q + ((256 * 0 + 4 * 1) * n + 0 * q) * 130 : ℕ) : ℝ≥0∞) ^ 2) (by finiteness)
  have f2 : (((256 * 1 + 4 * 0) * n + 0 * q : ℕ) : ℝ≥0∞) * (Fintype.card Φ.Tag : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have r := toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) (ENNReal.add_ne_top.2 ⟨f2, by
    unfold Tosses.guesses; exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩⟩) c
  unfold Tosses.guesses at r
  rw [ENNReal.toReal_add f2 (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f1⟩) f1, ENNReal.toReal_add f1 f1] at r
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, card_cast card_piece] at r
  have p (x : Prog K.Z K.V Prop) : (Env.random K.ν).Pr x = (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
  rw [← p, ← p] at r
  have g : MoulinUnaided.EngineWire.guesses Φ n q = 256 * n * (Fintype.card Φ.Tag : ℝ)⁻¹ + 3 * (2 * (q + 520 * n : ℝ) ^ 2 / 2 ^ 512) := by
    rw [MoulinUnaided.EngineWire.guesses]; generalize (2 : ℝ) ^ 512 = y; ring
  rw [g]
  push_cast at r
  rw [show (0 * n + 1 * q + (4 * n + 0 * q) * 130 : ℝ) = q + 520 * n by ring, zero_mul, add_zero] at r
  linarith
/-- With random streams on unhashed inputs, tags and tosses may be taken as ideal. -/
theorem random_le_mid (K : After F α) {B : Asker F Φ α} {m q : ℕ} (hB : Asks B m q) :
    (Env.random K.ν).Pr (aside (fun _ => Common.unif _) (OnParts.openGame ρ K B)) ≤
      (Env.random K.ν).Pr (From.midGame ρ K (OnWire.wired (unparted B))) + MoulinUnaided.EngineWire.guesses Φ m q := by
  have h1 : Prog.Same _ _ := (OnParts.actAlike G α F K ρ Φ B).1
  refine le_of_eq_of_le (((h1.serve _ _).map _).pr _) ?_
  exact random_from ρ K (OnWire.wired (unparted B)) fun w x => From.calls_from limits w hB.bounded x _
/-- The game up to its verdict. -/
def midRun {β : Type} (K : After F α) (W : F.I × Crs G → MoulinUnaided.EngineWire.Code F Φ β) : Prog K.Z K.V (β × K.σ) := do
  let s ← constants
  let (i, k) ← K.init
  (fun r => (r.1, r.2.1.2)) <$> (W (i, s)).serve (mid ρ s K) ((⟨[], [], 0⟩, k), ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
theorem around_last {β : Type} (K : After F α) (l : β → K.σ → Prog K.Z K.V Bool) : ({ K with last := l } : After F β).around = K.around := by
  funext x w; cases x <;> rfl
theorem mid_eq {β : Type} (K : After F α) (l : β → K.σ → Prog K.Z K.V Bool) (s : Crs G) :
    mid (Γ := Φ) ρ s ({ K with last := l } : After F β) = mid ρ s K := by
  funext x z
  rcases x with x | x
  · rw [mid, mid, around_last]
  · rfl
attribute [local irreducible] constants in
theorem mid_last {β : Type} (K : After F α) (l : β → K.σ → Prog K.Z K.V Bool) (W : F.I × Crs G → MoulinUnaided.EngineWire.Code F Φ β) :
    From.midGame ρ ({ K with last := l } : After F β) W = midRun ρ K W >>= fun r => (· = true) <$> l r.1 r.2 := by
  rw [From.midGame, midRun, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun s => ?_)
  rw [LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun ⟨i, k⟩ => ?_)
  dsimp only
  rw [bind_map_left, mid_eq]
theorem midRun_map {β γ : Type} (K : After F α) (f : β → γ) (W : F.I × Crs G → MoulinUnaided.EngineWire.Code F Φ β) :
    midRun ρ K (fun x => f <$> W x) = (fun r => (f r.1, r.2)) <$> midRun ρ K W := by
  simp only [midRun, _root_.map_bind, serve_map, Functor.map_map]
/-- A win by a forgery or by a name that comes twice. -/
theorem mid_split (K : After F α) (B : Asker F Φ (α × Prop)) :
    (Env.random K.ν).Pr (From.midGame ρ (flagged K) (OnWire.wired (unparted B))) ≤
      (Env.random K.ν).Pr (From.midGame ρ K (OnWire.wired (unparted fun x => Prod.fst <$> B x))) +
      (Env.random K.ν).Pr (From.midGame ρ (twiceOnly K) (OnWire.wired (unparted B))) := by
  have e : OnWire.wired (unparted fun x => Prod.fst <$> B x) = fun x => Prod.fst <$> OnWire.wired (unparted B) x := funext fun x => by
    simp only [OnWire.wired, unparted, via_map, serve_map, Functor.map_map]
  have e₁ := mid_last ρ K (fun (a : α × Prop) k => (· || decide a.2) <$> K.last a.1 k) (OnWire.wired (unparted B))
  have e₂ := mid_last ρ K K.last (fun x => Prod.fst <$> OnWire.wired (unparted B) x)
  have e₃ := mid_last ρ K (fun (a : α × Prop) _ => pure (decide a.2)) (OnWire.wired (unparted B))
  rw [midRun_map, bind_map_left] at e₂
  refine le_of_eq_of_le (congrArg (Env.random K.ν).Pr e₁) (le_of_le_of_eq ?_ (congrArg₂ (· + ·)
    (congrArg (Env.random K.ν).Pr (e ▸ e₂)) (congrArg (Env.random K.ν).Pr e₃)).symm)
  generalize midRun ρ K (OnWire.wired (unparted B)) = p
  rw [Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun T _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_seq, ← mean_add]
  refine mean_mono _ fun z _ => ?_
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_map, mean_lawWith_map, mean_lawWith_pure]
  refine le_trans (mean_mono _ fun a _ => ?_) (mean_add_const ..).le
  refine le_trans (ind_mono fun h => ?_) (ind_or_le _ _)
  simpa using h

end Glaze.Game.OnKeys
