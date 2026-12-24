import Fips204.Statement.UniformMatrix
import Fips204.Proof.Typical
import Fips204.Proof.Sizes
import Fips204.Proof.Derived.Top
import Common.Ladder.Proof.Published
import Common.LowBits.Main
import Fips204.Proof.External
/-! # The mean over G of the game on ExpandA's matrices -/
noncomputable section
namespace Fips204
open Common Common.Ladder Finset Classical
open scoped ENNReal

theorem Fair.le_mean {α : Type} [Fintype α] [Nonempty α] {law : PMF (Option α)} (h : Fair law univ) (φ : Option α → ℝ≥0∞)
    (hφ : ∀ a, φ a ≤ 1) : (mean (unif α) fun a => φ (some a)) ≤ mean law φ + law none := by
  have e : (1 - law none) * (mean (unif α) fun a => φ (some a)) ≤ mean law φ := by
    rw [mean_unif, mean, tsum_fintype, Fintype.sum_option, div_eq_mul_inv, sum_mul, mul_sum]
    refine le_add_left (sum_le_sum fun a _ => le_of_eq ?_)
    rw [(h a).1 (mem_univ a), card_univ, div_eq_mul_inv]; ring
  calc _ = (1 - law none + law none) * mean (unif α) fun a => φ (some a) := by
        rw [tsub_add_cancel_of_le (law.coe_le_one _), one_mul]
    _ ≤ _ := by rw [add_mul]; exact add_le_add e (mul_le_of_le_one_right' (mean_le_one _ fun _ => hφ _))
section
variable {Q : Type} {A : Q → Type} (hash : Bytes → Prog Q A Out)
/-- The hash and the signer, with the log. -/
def hostOn (L : ℕ) (a : Rho × Mat) (s : Common.Pair) : (c : Bytes ⊕ Bytes) → List (Bytes × Option Sig) →
    Prog Q A (Two (fun _ => Out) (fun _ => Option Sig) c × List (Bytes × Option Sig))
  | .inl y, log => (·, log) <$> hash y
  | .inr m, log => (fun σ => (σ, (m, σ) :: log)) <$> Stock.sign hash 55 L a s m
/-- The game after the draw of the seed and the matrix. -/
def rest (strong full : Bool) (L : ℕ) (B : RomForger) (a : Rho × Mat) : Prog Q A Prop := do
  let s ← sample Stock.key
  let r ← (B (a, shown full (image a.2 s))).serve (hostOn hash L a s) []
  pure ((← Common.accepts hash 55 (.of a (shown full (image a.2 s))) r.1.1 r.1.2) ∧
    if strong then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ r.2.map Prod.fst)
theorem via_rest (strong full L B a) : (rest call strong full L B a).via hash = rest hash strong full L B a := by
  have e (s) : (fun x log => (hostOn call L a s x log).via hash) = hostOn hash L a s := by
    funext x log; rcases x with y | m <;> simp only [hostOn, via_map, via_call, via_sign']
  simp only [rest, via_bind, via_sample, via_pure, via_serve, via_accepts', e, via_call]
end
/-- Its chance. -/
def after (strong full : Bool) (L : ℕ) (B : RomForger) (a : Rho × Mat) : ℝ≥0∞ :=
  win (randomHost fun _ : Bytes => unif Out) (rest call strong full L B a) fun _ => none
theorem pr_rest (strong full L B) (μ : PMF (Rho × Mat)) :
    World.rom.Pr (sample μ >>= rest call strong full L B) = (mean μ (after strong full L B)).toReal :=
  (pr_random _ _).trans (congrArg _ (win_sample_bind ..))
/-- The hash beside the second oracle. -/
abbrev left (y : Bytes) : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Tail) Out := call (Sum.inl y)
theorem aside_hash {α : Type} (p : P α) (T) : Prod.fst <$> (p.via left).serve (keeps tails) T = p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem pr_matrix (W : World) (m p) : ({ W with matrix := m } : World).env.Pr p = W.Pr p := rfl
theorem world_eq (strong full : Bool) (G b L) (B : RomForger) :
    (if strong then (world G b).suf65 full L (beside B) else (world G b).euf65 full L (beside B)) =
      (mean (matrixLaw G b) (after strong full L B)).toReal := by
  have e (a s k) : (beside B k).serve (((world G b).mldsa full Stock.key L 55).oracle (a, s)) [] =
      (B k).serve (hostOn left L a s) [] := by
    refine (serve_via ..).trans (congrArg (fun h => Prog.serve h (B k) []) (funext fun x => funext fun log => ?_))
    rcases x with y | m <;> exact serve_call ..
  have g : (World.romWith tails).Pr (sample (matrixLaw G b) >>= rest left strong full L B) =
      (mean (matrixLaw G b) (after strong full L B)).toReal := by
    refine (pr_aside tails _).trans (Eq.trans (congrArg World.rom.Pr ?_) (pr_rest ..))
    exact congrArg (Prog.draw _) (funext fun a => (congrArg (aside tails) (via_rest left ..).symm).trans (aside_hash ..))
  refine Eq.trans ?_ ((pr_matrix _ (sample (matrixLaw G b)) _).trans g)
  cases strong <;> exact congrArg (world G b).env.Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _)
    (funext fun s => congrArg (Prog.bind · _) (e a s _))))
theorem rom_eq (strong full : Bool) (L) (B : RomForger) :
    (if strong then World.rom.suf65 full L B else World.rom.euf65 full L B) = (mean (unif _) (after strong full L B)).toReal := by
  have e (a s) : (World.rom.mldsa full Stock.key L 55).oracle (a, s) = hostOn call L a s := by
    funext x log; cases x <;> rfl
  refine Eq.trans ?_ (pr_rest ..)
  cases strong <;> exact congrArg World.rom.Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _)
    (funext fun s => congrArg (fun h => Prog.bind (Prog.serve h _ []) _) (e a s))))
theorem matrix_near {b : Bound} {D n} (h1 : 298 ≤ b.ntt) (h2 : 3 * b.ntt ≤ n)
    (hD : ∀ rho : Rho, ∀ r < 6, ∀ s < 5, List.ofFn rho ++ integerToBytes s 1 ++ integerToBytes r 1 ∈ D)
    (φ : Rho × Mat → ℝ≥0∞) (hφ : ∀ a, φ a ≤ 1) :
    mean (unif _) φ ≤ mean (onTable D n (·.G)) (fun G => mean (matrixLaw G b) φ) + 30 / 2 ^ 256 := by
  simp only [matrixLaw, mean_map']
  rw [mean_comm, mean_unif_prod, ← mean_add_const]
  refine mean_mono _ fun rho _ => ?_
  obtain ⟨fair, miss⟩ := (Count.expands ml65 (.inr (.inl rfl)) b D n (List.ofFn rho)).1 h2 (hD rho)
  have one : nttOn b n [] none ≤ 1 / 2 ^ 256 := (Count.nttExact b n [] h2).1.trans_le (Count.rare.2.2.1 _ h1)
  have key := Fair.le_mean (α := Mat) fair (fun o => φ (rho, (o.map outOf).getD 0)) fun _ => hφ _
  refine (mean_unif_equiv outOfEquiv fun A => φ (rho, A)).ge.trans (key.trans (add_le_add (le_of_eq ?_)
    ((miss.trans (mul_le_mul_right one _)).trans_eq ?_)))
  · rw [onTable, onTable, mean_map', mean_map']
    refine mean_congr _ fun T _ => congrArg (fun A => φ (rho, A)) ?_
    rw [matrixOf, Option.map_map]
    exact congrArg (Option.getD · 0) (congrArg (Option.map · _) (funext fun A => (toMat_eq A).symm))
  · rw [div_eq_mul_inv (30 : ℝ≥0∞), one_div (2 ^ 256 : ℝ≥0∞)]
    congr 1
    show ((6 : ℕ) : ℝ≥0∞) * (5 : ℕ) = _
    push_cast; norm_num
theorem uniformMatrix : UniformMatrix := fun b qH qS hb => by
  have split (G) : loss G b qH qS b.tries = matrixFails G b + lossOnH b qH qS := by unfold loss lossOnH; simp only [add_assoc]
  refine ⟨fun strong full D n B h2 hD hB => ?_, fun h h' => ?_⟩
  · have h1 : 298 ≤ b.ntt := hb.1.2.2.1
    have c (k) : (beside B k).Calls (·.isLeft) qH ∧ (beside B k).Calls (·.isRight) qS :=
      ⟨one_mul qH ▸ Prog.Calls.via (k := 1) (by rintro (y | m) <;> exact ⟨le_rfl, fun _ => trivial⟩) (hB k).1,
        one_mul qS ▸ Prog.Calls.via (k := 1) (by rintro (y | m) <;> exact ⟨le_rfl, fun _ => trivial⟩) (hB k).2⟩
    refine ⟨?_, fun G => (derived strong full G b qH qS (beside B) hb.2.1 hb.2.2.1 hb.2.2.2 c).2⟩
    have l0 : 0 ≤ lossOnH b qH qS := by unfold lossOnH keyFails ballFails; positivity
    have le1 (a) : after strong full b.tries B a ≤ 1 := win_le_one ..
    have each (G) : mean (matrixLaw G b) (after strong full b.tries B) ≤
        .ofReal (realChance strong full G b (toReal full b.tries G b (beside B))) + .ofReal (irregular G b + matrixFails G b) +
          .ofReal (lossOnH b qH qS) := by
      have d := (derived strong full G b qH qS (beside B) hb.2.1 hb.2.2.1 hb.2.2.2 c).1
      rw [world_eq, split] at d
      have i : 0 ≤ irregular G b := ENNReal.toReal_nonneg
      have f : 0 ≤ matrixFails G b := ENNReal.toReal_nonneg
      have z : 0 ≤ realChance strong full G b (toReal full b.tries G b (beside B)) := ENNReal.toReal_nonneg
      generalize realChance strong full G b _ = x at d z ⊢
      rw [← ENNReal.ofReal_add z (add_nonneg i f), ← ENNReal.ofReal_add (add_nonneg z (add_nonneg i f)) l0,
        ← ENNReal.ofReal_toReal (mean_ne_top _ le1)]
      exact ENNReal.ofReal_le_ofReal (d.trans (by linarith))
    have top : (mean (onTable D n (·.G)) fun G =>
        ENNReal.ofReal (realChance strong full G b (toReal full b.tries G b (beside B)))) ≠ ⊤ := by
      refine mean_ne_top _ fun G => ENNReal.ofReal_le_one.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one ?_)
      refine (MeasureTheory.lintegral_mono fun T => (?_ : _ ≤ (1 : ℝ≥0∞))).trans (by simp [tables])
      cases strong <;> exact ENNReal.ofReal_le_one.2 (pr_le_one ..)
    rw [rom_eq, add_assoc]
    refine toReal_le_add_ofReal top (by positivity) ((matrix_near h1 h2 hD _ le1).trans ?_)
    refine (add_le_add_left (mean_mono _ fun G _ => each G) _).trans ?_
    rw [mean_add_const, mean_add, ENNReal.ofReal_add l0 (by positivity), add_assoc, add_assoc]
    refine add_le_add_right ?_ _
    rw [add_left_comm]
    refine add_le_add_right ((add_le_add_left (typicalExpand b D n h1 h2 hD) _).trans ?_) _
    rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    have : (1 / 2 ^ 395 : ℝ) ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
    refine (add_le_add_left (add_le_add_left this _) _).trans (by norm_num)
  · have := (Sizes.lossSizeAbove (fun _ _ => 0) b qH qS hb h h').1
    rw [split] at this; linarith
section
variable {Q Q' α β : Type} {A : Q → Type} {A' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem spends_bind {p : Prog Q A α} {f : α → Prog Q A β} {P : β → ℕ → Prop} (h : Law.Calls o p 0)
    (h' : ∀ a, Law.Spends o (f a) 0 P) : Law.Spends o (p >>= f) 0 P := by
  induction p with
  | ret a => exact h' a
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => by rw [Nat.zero_sub]; exact ih r (by simpa using h.2 r)⟩
theorem spends_via {p : Prog Q A α} {g : (x : Q) → Prog Q' A' (A x)} {P : α → ℕ → Prop} (h : Law.Spends o p 0 P)
    (hg : ∀ x, o x = false → Law.Calls o' (g x) 0) : Law.Spends o' (p.via g) 0 P := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact spends_bind (hg x (by simpa using h.1)) fun r => ih r (by simpa using h.2 r)
theorem spends_map {p : Prog Q A α} {f : α → β} {P : β → Prop} {n : ℕ} (h : Law.Spends o p n fun a _ => P (f a)) :
    Law.Spends o (f <$> p) n fun b _ => P b := by
  induction p generalizing n with
  | ret a => exact h
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end
theorem formed_empty (m : Bytes) : Formed ([0, 0] ++ m) := ⟨[], m, by simp, rfl⟩
theorem probing_keeps (S G b) {B : RomForger} (h : ∀ k, KeepsForm (B k)) (k) : KeepsForm (probing [0, 0] S G b B k) := by
  have r (k) : KeepsForm (LowBits.reduce .rom [0, 0] S (2 ^ 38) B k) := by
    refine spends_bind (LowBits.law_each fun m hm => ⟨?_, fun answer => ?_⟩) fun _ => h _
    · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
      simpa using formed_empty _
    · rw [Nat.zero_sub]
      cases answer with
      | none => trivial
      | some s => exact ⟨le_rfl, fun _ => trivial⟩
  refine spends_map (P := fun r : Bytes × Bytes => Formed r.1) (spends_via
    (o := Sum.elim (fun _ : Bytes ⊕ Bytes => false) fun m => decide ¬ Formed m) (spends_via (r _) ?_) ?_)
  · rintro (y | m) e
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨(congrArg Bool.toNat e).le, fun _ => trivial⟩]
  · rintro ((y | y) | m) e
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨(congrArg Bool.toNat e).le, fun _ => trivial⟩]
theorem bothBridges : BothBridges := fun b qH qS strong D n S B hb h2 hD hB => by
  intro ideal loss
  have one (pre) : ideal ≤ (mean (onTable D n (·.G)) fun G => .ofReal (realChance strong false G b (probing pre S G b B))).toReal +
      loss ∧ ∀ G k, (probing pre S G b B k).Calls (·.isLeft) (qH + 2 ^ 38) ∧
        (probing pre S G b B k).Calls (·.isRight) (qS + 2 ^ 38) := by
    obtain ⟨u, c⟩ := (uniformMatrix b (qH + 2 ^ 38) (qS + 2 ^ 38) hb).1 strong false D n (LowBits.reduce .rom pre S (2 ^ 38) B) h2 hD
      fun k => ⟨LowBits.Main.hashes .rom pre S _ B qH (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun k => (hB k).1) k,
        LowBits.Main.asks .rom pre S _ B qS (fun k => (hB k).2) k⟩
    obtain ⟨e, s⟩ := (LowBits.Main.forStockKeys b.tries hb.1.2.2.2 (hb.2.2.2.trans (by norm_num))).1 pre S (2 ^ 38) B
    have t := LowBits.Main.total
    refine ⟨?_, c⟩
    cases strong
    · exact (e.trans (add_le_add u t)).trans_eq (by simp only [loss, add_assoc]; rfl)
    · exact (s.trans (add_le_add u t)).trans_eq (by simp only [loss, add_assoc]; rfl)
  refine ⟨one, fun h => (one [0, 0]).1.trans_eq ?_⟩
  simp only [fun G => external.2.2.2.1 strong false G b _ (probing_keeps S G b h)]
theorem formIsKept : FormIsKept := fun _ =>
  ⟨by simpa using formed_empty [], fun _ => formed_empty [1]⟩
theorem inputsFinite : InputsFinite := by
  let f (x : Rho × Fin 6 × Fin 5) : Bytes := List.ofFn x.1 ++ integerToBytes x.2.2 1 ++ integerToBytes x.2.1 1
  obtain ⟨D, hD⟩ := (Set.finite_range f).exists_finset
  exact ⟨D, fun rho r hr s hs => (hD _).2 ⟨(rho, ⟨r, hr⟩, ⟨s, hs⟩), rfl⟩⟩
end Fips204
