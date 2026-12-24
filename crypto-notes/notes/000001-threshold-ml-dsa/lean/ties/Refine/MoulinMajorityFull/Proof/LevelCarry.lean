import Refine.MoulinMajorityFull.Proof.CoordinatorDistCarry
open Refine.MoulinMajorityFull.Coordinator.Lifted MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
namespace Lifted
variable {G : Setup} {α β γ δ ε σ : Type} {X : Tables} {Halts : List Point → Prop} {F : α → Prop} {F' : β → Prop} {R : α → β → Prop}
  {ans : (x : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) → σ → PMF (Two ByteMove.Reply (Asks G) x × σ)}

theorem mean_pure (a : γ) (f : γ → ℝ≥0∞) : ∑' e, (PMF.pure a) e * f e = f a := by
  rw [tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b hb; simp [PMF.pure_apply, hb]
theorem mean_bind (p : PMF γ) (q : γ → PMF δ) (f : δ → ℝ≥0∞) :
    ∑' e, (p.bind q) e * f e = ∑' a, p a * ∑' e, q a e * f e := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem mean_bind_le (p : PMF γ) {q : γ → PMF δ} {q' : γ → PMF ε} {f : δ → ℝ≥0∞} {f' : ε → ℝ≥0∞}
    (h : ∀ a, ∑' e, q a e * f e ≤ ∑' e, q' a e * f' e) : ∑' e, (p.bind q) e * f e ≤ ∑' e, (p.bind q') e * f' e := by
  rw [mean_bind, mean_bind]
  exact ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
theorem mean_le_one (p : PMF γ) {f : γ → ℝ≥0∞} (h : ∀ e, f e ≤ 1) : ∑' e, p e * f e ≤ 1 :=
  (ENNReal.tsum_le_tsum fun e => mul_le_of_le_one_right' (h e)).trans_eq (PMF.tsum_coe p)
theorem mean_one (p : PMF γ) {f : γ → ℝ≥0∞} (h : ∀ e ∈ p.support, f e = 1) : ∑' e, p e * f e = 1 := by
  refine (tsum_congr fun e => ?_).trans (PMF.tsum_coe p)
  by_cases he : e ∈ p.support
  · rw [h e he, mul_one]
  · rw [(PMF.apply_eq_zero_iff p e).2 he, zero_mul]
theorem mean_zero (p : PMF γ) {f : γ → ℝ≥0∞} (h : ∀ e ∈ p.support, f e = 0) : ∑' e, p e * f e = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun e => ?_
  by_cases he : e ∈ p.support
  · rw [h e he, mul_zero]
  · rw [(PMF.apply_eq_zero_iff p e).2 he, zero_mul]

variable (hX : AtTables X ans) (mono : ∀ l l', l ⊆ l' → Halts l → Halts l')
include hX mono
theorem tracks_right_mean {E : α → σ → ℝ≥0∞} {E' : β → σ → ℝ≥0∞} (hE' : ∀ b s, E' b s ≤ 1) (hR : ∀ a b s, R a b → E' b s ≤ E a s)
    (hF : ∀ a s, F a → E a s = 1) (hF' : ∀ b s, F' b → E' b s = 0) {log} {p : Play G α} {q : Play G β}
    (h : Tracks X Halts F F' R log p q) : ∀ s,
    ∑' e, distOn ans q s e * E' e.1 e.2 ≤ ∑' e, distOn ans (logged p log) s e * (if Halts e.1.2 then 1 else E e.1.1 e.2) := by
  induction h with
  | halts h =>
    intro s
    rw [mean_one _ fun e u => if_pos (mono _ _ (logged_grows _ _ _ e u) h)]
    exact mean_le_one _ fun e => hE' _ _
  | free h =>
    intro s
    rw [logged, distOn, mean_pure]
    refine (mean_le_one _ fun e => hE' _ _).trans ?_
    split_ifs <;> simp [hF _ s h]
  | free' h => intro s; rw [distOn, mean_pure, hF' _ s h]; exact zero_le
  | ret h =>
    intro s
    rw [logged, distOn, distOn, mean_pure, mean_pure]
    split_ifs
    · exact hE' _ _
    · exact hR _ _ s h
  | ora _ ih => intro s; rw [logged, distOn, hX.1, PMF.pure_bind]; exact ih s
  | fn _ ih => intro s; rw [logged, distOn, hX.2, PMF.pure_bind]; exact ih s
  | ora' _ ih => intro s; rw [distOn, hX.1, PMF.pure_bind]; exact ih s
  | fn' _ ih => intro s; rw [distOn, hX.2, PMF.pure_bind]; exact ih s
  | ask h _ ih => intro s; rw [logged_ask h, distOn, distOn]; exact mean_bind_le _ fun r => ih r.1 r.2
  | draw _ ih => intro s; rw [logged, distOn, distOn]; exact mean_bind_le _ fun r => ih r s
theorem tracks_left_mean {E : α → σ → ℝ≥0∞} {E' : β → σ → ℝ≥0∞} (hR : ∀ a b s, R a b → E a s ≤ E' b s)
    (hF : ∀ a s, F a → E a s = 0) {log} {p : Play G α} {q : Play G β} (h : Tracks X Halts F (fun _ => False) R log p q) : ∀ s,
    ∑' e, distOn ans (logged p log) s e * (if Halts e.1.2 then 0 else E e.1.1 e.2) ≤ ∑' e, distOn ans q s e * E' e.1 e.2 := by
  induction h with
  | halts h =>
    intro s
    rw [mean_zero _ fun e u => if_pos (mono _ _ (logged_grows _ _ _ e u) h)]
    exact zero_le
  | free h =>
    intro s
    rw [logged, distOn, mean_pure]
    split_ifs <;> simp [hF _ s h]
  | free' h => exact h.elim
  | ret h =>
    intro s
    rw [logged, distOn, distOn, mean_pure, mean_pure]
    split_ifs
    · exact zero_le
    · exact hR _ _ s h
  | ora _ ih => intro s; rw [logged, distOn, hX.1, PMF.pure_bind]; exact ih s
  | fn _ ih => intro s; rw [logged, distOn, hX.2, PMF.pure_bind]; exact ih s
  | ora' _ ih => intro s; rw [distOn, hX.1, PMF.pure_bind]; exact ih s
  | fn' _ ih => intro s; rw [distOn, hX.2, PMF.pure_bind]; exact ih s
  | ask h _ ih => intro s; rw [logged_ask h, distOn, distOn]; exact mean_bind_le _ fun r => ih r.1 r.2
  | draw _ ih => intro s; rw [logged, distOn, distOn]; exact mean_bind_le _ fun r => ih r s
end Lifted

theorem carried_mean (modelled' : Modelled) (ahead' : Ahead) {G : Setup} {k : Kit G} {X : Tables} {Halts : List Point → Prop}
    {C : Code G Aeneas.Std.Result} (ok : k.Ok) (mono : ∀ l l', l ⊆ l' → Halts l → Halts l') (hC : Coded k X Halts C) (n : ℕ)
    {σ : Type} (ans : (x : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) → σ → PMF (Two ByteMove.Reply (Asks G) x × σ))
    (hX : AtTables X ans) (s : σ) (f : Played G × ByteBlame.CoordRuns G → σ → ℝ≥0∞)
    (g : Except Quit (Driven G) × ByteBlame.CoordRuns G → σ → ℝ≥0∞) (hg1 : ∀ x t, g x t ≤ 1) (hOff : ∀ x t, Off x → g x t = 0)
    (hR : ∀ x y t, Reads x y → g x t ≤ f y t) :
    ∑' e, distOn ans (coded k C n) s e * g e.1 e.2 ≤ ∑' e, distOn ans ((Road.top n).run ([], ∅)) s e * f e.1 e.2 +
      (distOn ans (logged (modelled k n) []) s).toOuterMeasure {e | Halts e.1.2 ∨ Clash X e.1.2} := by
  let Gm : Except Quit (Driven G) × ByteBlame.CoordRuns G → σ → ℝ≥0∞ := fun x t => if x.1 = .error .broke then 1 else g x t
  have hG1 : ∀ x t, Gm x t ≤ 1 := fun x t => by dsimp only [Gm]; split_ifs; exacts [le_rfl, hg1 x t]
  have hGg : ∀ x t, g x t ≤ Gm x t := fun x t => by dsimp only [Gm]; split_ifs; exacts [hg1 x t, le_rfl]
  have hnb : ∀ x : Except Quit (Driven G) × ByteBlame.CoordRuns G, Off x → x.1 ≠ .error .broke := by
    rintro x (h | h) e <;> rw [h] at e <;> cases e
  have a := tracks_right_mean hX mono (E := Gm) (E' := g) (R := Eq) (F := fun x => x.1 = .error .broke)
    (F' := fun x => x.1 = .error .other) hg1 (fun a b t (e : a = b) => e ▸ hGg a t)
    (fun a t e => by dsimp only [Gm]; rw [if_pos e]) (fun b t o => hOff b t (.inr o)) (hC n) s
  have b := tracks_left_mean hX (fun _ _ u h => h.mono u) (E := Gm) (E' := f)
    (fun a y t r => by
      have hb : a.1 ≠ .error .broke := by obtain ⟨-, r', e, -⟩ := r; rw [e]; exact fun h => by cases h
      dsimp only [Gm]; rw [if_neg hb]; exact hR a y t r)
    (fun a t o => by dsimp only [Gm]; rw [if_neg (hnb a o)]; exact hOff a t o) (modelled' G k X n ok) s
  rw [← ahead'] at b
  refine a.trans ?_
  have hI : ∑' e, distOn ans (logged (modelled k n) []) s e * (if Halts e.1.2 ∨ Clash X e.1.2 then 1 else 0) =
      (distOn ans (logged (modelled k n) []) s).toOuterMeasure {e | Halts e.1.2 ∨ Clash X e.1.2} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun e => ?_
    by_cases h : Halts e.1.2 ∨ Clash X e.1.2
    · rw [if_pos h, mul_one, Set.indicator_of_mem (show e ∈ {e : _ × σ | Halts e.1.2 ∨ Clash X e.1.2} from h)]
    · rw [if_neg h, mul_zero, Set.indicator_of_notMem (show e ∉ {e : _ × σ | Halts e.1.2 ∨ Clash X e.1.2} from h)]
  rw [← hI]
  have hp : ∀ e : ((Except Quit (Driven G) × ByteBlame.CoordRuns G) × List Point) × σ,
      (if Halts e.1.2 then 1 else Gm e.1.1 e.2) ≤
        (if Clash X e.1.2 then 0 else Gm e.1.1 e.2) + (if Halts e.1.2 ∨ Clash X e.1.2 then 1 else 0) := by
    intro e
    by_cases h1 : Halts e.1.2
    · rw [if_pos h1, if_pos (Or.inl h1 : Halts e.1.2 ∨ Clash X e.1.2)]; exact le_add_self
    · rw [if_neg h1]
      by_cases h2 : Clash X e.1.2
      · rw [if_pos h2, if_pos (Or.inr h2 : Halts e.1.2 ∨ Clash X e.1.2), zero_add]; exact hG1 _ _
      · rw [if_neg h2, if_neg (not_or.2 ⟨h1, h2⟩), add_zero]
  refine le_trans (ENNReal.tsum_le_tsum fun e => mul_le_mul_of_nonneg_left (hp e) zero_le) ?_
  · simp_rw [mul_add]
    rw [ENNReal.tsum_add]
    exact add_le_add b le_rfl
end Refine.MoulinMajorityFull.Coordinator
