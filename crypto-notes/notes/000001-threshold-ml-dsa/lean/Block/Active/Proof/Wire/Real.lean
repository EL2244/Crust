import Block.Active.Proof.Wire.RealStreams
import Block.Active.Proof.Wire.RealCalls
import Block.Active.Proof.Wire.RealHash
import Common.Channels.Proof.Digests
/-! # From the real game to ideal tags, ciphertexts and tosses -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open scoped ENNReal

section
variable {A B α σ₁ σ₂ σ : Type} {RA : A → Type} {RB : B → Type} (h₁ : (x : A) → σ₁ → PMF (RA x × σ₁)) (fin : α → σ₁ → PMF Prop)
/-- The program with the calls of the first kind answered inside, and a verdict at its end. -/
def inside : Prog (A ⊕ B) (Two RA RB) α → σ₁ → Prog B RB Prop
  | .ret a, e => sample (fin a e)
  | .draw p k, e => .draw p fun b => inside (k b) e
  | .ask (.inl x) k, e => .draw (h₁ x e) fun r => inside (k r.1) r.2
  | .ask (.inr y) k, e => .ask y fun r => inside (k r) e
theorem win_inside (h₂ : (y : B) → σ₂ → PMF (RB y × σ₂)) (H : (x : A ⊕ B) → σ → PMF (Two RA RB x × σ)) (put : σ₁ → σ₂ → σ)
    (e₁ : ∀ x a b, H (.inl x) (put a b) = (h₁ x a).map fun r => (r.1, put r.2 b))
    (e₂ : ∀ y a b, H (.inr y) (put a b) = (h₂ y b).map fun r => (r.1, put a r.2))
    (φ : α × σ → ℝ≥0∞) (hφ : ∀ x a b, φ (x, put a b) = mean (fin x a) ind) (p : Prog (A ⊕ B) (Two RA RB) α) (a b) :
    mean (lawWith H p (put a b)) φ = win h₂ (inside h₁ fin p a) b := by
  induction p generalizing a b with
  | ret x => rw [mean_lawWith_ret, hφ, inside, win, mean_lawWith_sample]
  | draw l k ih => rw [mean_lawWith_draw, inside, win_draw]; exact mean_congr _ fun _ _ => ih ..
  | ask x k ih =>
    rw [mean_lawWith_ask]
    rcases x with x | y
    · rw [e₁, mean_map, inside, win_draw]; exact mean_congr _ fun _ _ => ih ..
    · rw [e₂, mean_map, inside, win_ask]; exact mean_congr _ fun _ _ => ih ..
theorem calls_inside {o : B → Bool} {p : Prog (A ⊕ B) (Two RA RB) α} {n : ℕ} (h : p.Calls (Sum.elim (fun _ => false) o) n) (e : σ₁) :
    (inside h₁ fin p e).Calls o n := by
  induction p generalizing e n with
  | ret a => exact fun _ => trivial
  | draw p k ih => exact fun b => ih b (h b) e
  | ask x k ih =>
    rcases x with x | y
    · exact fun r => ih r.1 (h.2 r.1) r.2
    · exact ⟨h.1, fun r => ih r (h.2 r) e⟩
end
theorem lawWith_draws {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : M β) (t : σ) :
    lawWith h (draws p) t = (distM 0 p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | coin n k ih => rw [distM, PMF.map_bind]; exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih =>
    rcases x with x | ⟨s, c⟩ | μ
    · exact ih _
    all_goals rw [distM, PMF.map_bind]; exact congrArg (PMF.bind _) (funext ih)

variable {G : Setup} {Γ : Suite G} {F : Face G} {α β : Type} (ρ : Rules G) (L : Limits) (K : After F α)
/-- The parties' code over the later game and its oracles. -/
def ops (s : Crs G) (x : Op F) (u : (Parties G × K.σ) × Tab K.V) : PMF (x.Ans × (Parties G × K.σ) × Tab K.V) :=
  (lawWith (ro K.ν) ((ofCoins (parties ρ s x u.1.1)).serve K.around u.1.2) u.2).map fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)
def verdict (a : α) (u : (Parties G × K.σ) × Tab K.V) : PMF Prop := (lawWith (ro K.ν) ((· = true) <$> K.last a u.1.2) u.2).map (·.1)
def strings : PMF (Crs G) := (distM 0 crs).bind fun s : Crs G => (each 128 fun _ => matrix).map fun c : Matrices =>
  { s with W := fun j => nth c (G.point j - 1) }
theorem lawWith_constants {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (t : σ) :
    lawWith h (constants (G := G)) t = strings.map (·, t) := by
  rw [constants, lawWith_seq, lawWith_draws, PMF.bind_map, strings, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [Function.comp, lawWith_sample_seq, PMF.map_comp]; rfl
/-- The whole game as a program over the primitives. -/
def whole (A : Attacker F Γ α) : Prog (Prim Γ) (Prim.Ans Γ) Prop :=
  .draw strings fun s => .draw (lawWith (ro K.ν) K.init fun _ => none) fun y =>
    inside (ops ρ K s) (verdict K) (wired L A (y.1.1, s)) ((⟨[], [], 0⟩, y.1.2), y.2)
variable (A : Attacker F Γ α)
theorem mid_whole : mean (lawWith (ro K.ν) (midGame ρ L K A) fun _ => none) (fun r => ind r.1) =
    win gadgets (whole ρ L K A) (.init Γ) := by
  rw [midGame, mean_lawWith_seq, lawWith_constants, mean_map, whole, win_draw]
  refine mean_congr _ fun s _ => ?_
  rw [mean_lawWith_seq, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (ops ρ K s) (verdict K) gadgets (under (ro K.ν) (mid ρ s K)) (fun a b => ((a.1, b), a.2)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) _
    ((⟨[], [], 0⟩, y.1.2), y.2) (.init Γ)
  · simp only [under, mid, ops, lawWith_map, PMF.map_comp]; rfl
  · simp only [under, mid, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [verdict, mean_map]
abbrev both (Γ : Suite G) := under (ro K.ν) (keeps (V := K.V) fun _ : Handle G × In G => unif (Γ.Tag × Dealt))
theorem both_left (p : Prog K.Z K.V β) (T : Table Γ) (e : Tab K.V) :
    lawWith (both K Γ) (p.via fun y => .ask (.inl y) .ret) (T, e) = (lawWith (ro K.ν) p e).map fun r => (r.1, T, r.2) := by
  rw [lawWith_via, ← lawWith_abs (h := ro K.ν) (fun e => (T, e)) fun x e => ?_]
  exact ((lawWith_call _ (Sum.inl x) _).trans (under_keeps_inl (.random K.ν) ..)).symm
theorem both_right (p : Streams Γ β) (T : Table Γ) (e : Tab K.V) :
    lawWith (both K Γ) (p.via fun y => .ask (.inr y) .ret) (T, e) = (lawWith (streamHost Γ) p T).map fun r => (r.1, r.2, e) := by
  rw [lawWith_via, ← lawWith_abs (h := streamHost Γ) (fun T => (T, e)) fun x T => ?_]
  refine .symm ((lawWith_call _ (Sum.inr x) _).trans ?_)
  cases h : T x with
  | some v => rw [streamHost, ro_some _ h, PMF.pure_map]; exact under_keeps_some (.random K.ν) h e
  | none => rw [streamHost, ro_none _ h, PMF.map_comp]; exact under_keeps_none (.random K.ν) h e
theorem open_whole : mean (lawWith (ro K.ν) (aside (fun _ => unif _) (openGame ρ L K A)) fun _ => none) (fun r => ind r.1) =
    win (under (streamHost Γ) primitives) (whole ρ L K A) ((fun _ _ _ => default, .init _), fun _ => none) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, openGame, mean_lawWith_seq, lawWith_constants, mean_map, whole, win_draw]
  refine mean_congr _ fun s _ => ?_
  erw [mean_lawWith_seq, both_left, mean_map, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (ops ρ K s) (verdict K) (under (streamHost Γ) primitives) (under (both K Γ) (below ρ s K))
    (fun a b => ((a.1, b.1), b.2, a.2)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) _
    ((⟨[], [], 0⟩, y.1.2), y.2) ((fun _ _ _ => default, .init _), fun _ => none)
  · rw [under, below, lawWith_map]; erw [both_left]; simp only [ops, PMF.map_comp]; rfl
  · rw [under, below, lawWith_map]; erw [both_right]; simp only [under, PMF.map_comp]; rfl
  · dsimp only; rw [mean_lawWith_map]; erw [both_left]; rw [verdict, mean_map, mean_map, mean_lawWith_map]
theorem hashed_le (D : Open K Γ Prop) : (Env.random K.ν).Pr (aside (fun _ => unif _) (toPrf K D)) ≤
    (Env.random K.ν).Pr (aside (fun _ => unif _) D) + collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) := by
  let f (y : Handle G × In G) := (y.1, Γ.hashed y.2)
  have e : toPrf K D = D.via (through f) := congrArg D.via (funext fun | .inl _ => rfl | .inr _ => rfl)
  rw [e, collision, Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun s _ => (through_le _ f D s).trans ((mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_))
  · rw [aside, mean_lawWith_map]
  · simp only [toHash, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun r _ => ind_mono ?_
    rintro ⟨⟨h, x⟩, ⟨h', x'⟩, hx, hx', ne, c⟩
    obtain ⟨e, c⟩ : h = h' ∧ Γ.hashed x = Γ.hashed x' := Prod.mk.inj c
    obtain ⟨y, y', m, m', ne', c'⟩ := clash Γ (fun e' => ne (by rw [e, e'])) c
    rw [dif_pos ⟨(y, y'), ⟨_, hx, m⟩, ⟨_, hx', m'⟩, ne', c'⟩]
    generalize_proofs ex
    exact ex.choose_spec.2.2
theorem card_piece : Fintype.card Piece = 2 ^ 512 := (ZMod.card _).trans (by unfold pieces; rfl)
theorem reals (h : Tosses.Claim) : Reals := fun G α F K ρ Γ L A n q hA => by
  have calls {o : Prim Γ → Bool} {a b c} (w : Weighs o a b c) : (whole ρ L K A).Calls o ((256 * a + 4 * c) * n + b * q) :=
    fun s y => calls_inside _ _ (calls_wired w L hA _) _
  have c := prims_le h (calls (o := isTest) (a := 1) (b := 0) (c := 0) fun x => by simp)
    (calls (o := isHash) (a := 0) (b := 1) (c := 0) fun x => by simp) (calls (o := isStep) (a := 0) (b := 0) (c := 1) fun x => by simp)
  rw [← open_whole, ← mid_whole] at c
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) : x / Fintype.card Piece ≠ ⊤ := ENNReal.div_ne_top hx (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have f1 := fin (2 * (((256 * 0 + 4 * 0) * n + 1 * q + ((256 * 0 + 4 * 1) * n + 0 * q) * 130 : ℕ) : ℝ≥0∞) ^ 2) (by finiteness)
  have f2 : (((256 * 1 + 4 * 0) * n + 0 * q : ℕ) : ℝ≥0∞) * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have r := toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) (ENNReal.add_ne_top.2 ⟨f2, by
    unfold Tosses.guesses; exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩⟩) c
  unfold Tosses.guesses at r
  rw [ENNReal.toReal_add f2 (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f1⟩) f1, ENNReal.toReal_add f1 f1] at r
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, card_cast card_piece] at r
  have d := hashed_le K (openGame ρ L K A)
  have p (x : Prog K.Z K.V Prop) : (Env.random K.ν).Pr x = (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
  rw [← p, ← p] at r
  have g : guesses Γ n q = 256 * n * (Fintype.card Γ.Tag : ℝ)⁻¹ + 3 * (2 * (q + 520 * n : ℝ) ^ 2 / 2 ^ 512) := by
    rw [guesses]; generalize (2 : ℝ) ^ 512 = y; ring
  rw [chance, cost, prfMany, g]
  push_cast at r
  rw [show (0 * n + 1 * q + (4 * n + 0 * q) * 130 : ℝ) = q + 520 * n by ring, zero_mul, add_zero] at r
  linarith
theorem figure : Figure := fun G Γ n q hT hn hq => by
  have hn' : (n : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hn
  have hq' : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have t : (q : ℝ) + 520 * n ≤ 2 ^ 180 * (1 + 1 / 16) := (add_le_add hq' (mul_le_mul_of_nonneg_left hn' (by norm_num))).trans (by norm_num)
  have e1 : 256 * (n : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 152 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by norm_num)) (by positivity)).trans (by norm_num)
  have e2 : 6 * ((q : ℝ) + 520 * n) ^ 2 / 2 ^ 512 ≤ 7 / 2 ^ 152 := by
    have h0 : (0 : ℝ) ≤ q + 520 * n := by positivity
    rw [show (2 : ℝ) ^ 512 = 2 ^ 180 * 2 ^ 180 * 2 ^ 152 by rw [← pow_add, ← pow_add], ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ?_) (by positivity)
    generalize (q : ℝ) + 520 * n = x at t h0
    generalize (2 : ℝ) ^ 180 = y at t
    nlinarith
  rw [guesses, card_cast hT]
  exact (add_le_add e1 e2).trans (by norm_num)
end MoulinBlock.EngineWire
