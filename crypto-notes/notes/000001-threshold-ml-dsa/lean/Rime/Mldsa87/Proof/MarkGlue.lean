import Quantum.Proof.BaseFormTop
import Quantum.Proof.BridgeTop
import Rime.Mldsa87.Proof.MarkMix
import Rime.Mldsa87.Proof.MarkPlan
open Quantum Quantum.Tagged
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset Common Quantum Quantum.Tagged MeasureTheory
open scoped ENNReal
namespace Gluing
variable {Q E G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs}

theorem calls_fixSide (v : (z : Z) → V z) {f : Prog (G ⊕ Z) (Two RG V) β} {n : ℕ} (h : Law.Calls Sum.isLeft f n) :
    Law.Calls (fun _ => true) (fixSide v f) n := by
  induction f generalizing n with
  | ret b => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact ih _ (h.2 _)
theorem calls_tag {f : Prog G RG β} {n : ℕ} (h : Law.Calls (fun _ => true) f n) :
    Law.Calls (fun y : G × Bool => !y.2) (tag false f) n := by
  induction f generalizing n with
  | ret b => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem plain_of_calls {f : Prog G RG β} {k n : ℕ} (h : Law.Plain (fun _ => true) f k)
    (c : Law.Calls (fun _ => true) f n) : Law.Plain (fun _ => true) f n := by
  induction f generalizing k n with
  | ret b => trivial
  | draw p f ih => exact h.elim
  | ask x f ih => exact ⟨rfl, c.1, fun r => ih r (h.2.2 r) (c.2 r)⟩

variable {W : Relay R fun _ : E => Bool} {o : Q → Bool} {k : ℕ} (v : (z : W.Z) → W.V z)
theorem plain_one (hW : Law.Pointwise o (Sum.elim (fun _ => true) fun _ => true) k W.answer) (one : One W o)
    {f : Prog Q R β} (h : Law.Plain o f 1) (s : W.σ) : Law.Plain (fun _ => true) (Tagged.served W v f s) 1 := by
  refine plain_of_calls (Tagged.plain_served v hW h s) (calls_fixSide v (Law.calls_map.2 ?_))
  cases f with
  | ret b => trivial
  | draw p f => exact h.elim
  | ask x f =>
    refine Law.calls_bind.2 (Law.spends_of_calls (one x s h.1) le_rfl fun r m _ => ?_)
    have last := h.2.2 r.1
    cases e : f r.1 with
    | ret b => trivial
    | draw p g => rw [e] at last; exact last.elim
    | ask y g => rw [e] at last; exact absurd last.2.1 (by simp)
theorem caps_one (one : One W o) {ok : Prog Q R S.V → Prop} {t : Quantum.Tree S Q R α} {q d h : ℕ} (ht : t.Caps o ok q d h)
    (s : W.σ) :
    (closed W o v t s).Caps (fun y => !y.2) (fun f' => ∃ f s, ok f ∧ f' = tag false (Tagged.served W v f s)) q d h := by
  induction t generalizing q d h s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (ht b hb) s
  | ask x f ih =>
    refine caps_after.2 ?_
    cases hx : o x with
    | false =>
      refine Law.spends_of_calls (calls_tag_true _) (Nat.zero_le _) fun r m hm => ?_
      exact (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl ((Nat.sub_le ..).trans (by simpa using hm))
    | true =>
      have h1 : 1 ≤ h := by simpa [hx] using ht.1
      refine Law.spends_of_calls (calls_tag (calls_fixSide v (one x s hx))) h1 fun r m hm => ?_
      exact (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl (by simpa [hx] using hm)
  | act m op f ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f t ih => exact ⟨fun x => ⟨f x, s, ht.1 x, rfl⟩, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩

theorem bridge_one (A : Attacker Unit Q R Bool) {q d h n : ℕ} (hA : A.Caps o 1 q d h)
    (fit : W.Fits o (fun _ => true) (fun _ => true) (A.shadow ()) k n) (one : One W o) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (T : Ω → Quantum.Tree A.S E (fun _ => Bool) Bool),
      (∀ g, (T g).Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) q d (n + h)) ∧
      ∀ (σ : Type) (host : (x : E) → σ → PMF (Bool × σ)) s φ,
        (Measurable fun g => mean host ((T g).shadow A.start) s φ) ∧
        mean host (W.run (A.shadow ())) s φ = ∫⁻ g, mean host ((T g).shadow A.start) s φ ∂μ := by
  have hW := fit.1
  have hok : ∀ f : Prog Q R A.S.V, Law.Plain o f 1 → ∃ j, Law.Plain o f j := fun f hf => ⟨1, hf⟩
  obtain ⟨Ω, mΩ, μ, prob, tab, hval, hmean⟩ := sideMean W.Z W.V W.ν
  have caps (g : Ω) := caps_one (tab g) one (hA.2 ()) W.start
  have cut (g : Ω) := prune _ _ _ A.S (closed W o (tab g) (A.tree ()) W.start) A.start (fun y => true && !y.2)
    ⟨_, _, _, _, _, caps g, by
      rintro _ ⟨f, s, hf, rfl⟩
      exact ⟨_, plain_tag (a := fun _ => true) (plain_one (tab g) hW one hf s)⟩⟩
  choose T keeps paths alike using cut
  have follow (g : Ω) : Paths (fun y : E × Bool => true && !y.2) (T g).skel ((W.marked o).run (A.shadow ())) := by
    intro l e w
    obtain ⟨l', w', e'⟩ := paths g l e w
    have w₁ := (walk_alike (shadow_closed (tab g) hW hok (hA.2 ()) A.start W.start)).1 w'
    rw [marks_eq] at w₁
    exact ⟨l', sideWalk.1 _ _ _ _ _ W.ν _ _ _ _ (hval g) w₁, e'⟩
  refine ⟨Ω, mΩ, μ, prob, fun g => untagTree (T g), fun g => ?_, fun σ host s φ => ?_⟩
  · refine caps_of_skel (caps_untagTree (keeps g _ _ _ _ _ (caps g)) ?_) ?_
    · rintro _ ⟨f, s, hf, rfl⟩
      rw [untag_tag]
      exact plain_one (tab g) hW one hf s
    · rw [skel_untagTree]
      refine calls_untag (c := fun _ => true) (calls_add (c₁ := fun y => true && y.2) (c₂ := fun y => !y.2) (fun y _ => ?_)
        (calls_of_paths (follow g) (fun y hy => ?_) fit.2) (keeps g _ _ _ _ _ (caps g)).skel)
      · cases y.2 <;> simp
      · revert hy; cases y.2 <;> simp
  · have e (g : Ω) : mean host ((untagTree (T g)).shadow A.start) s φ =
        mean host (fixSide (tab g) (Prod.fst <$> (A.shadow ()).serve W.answer W.start)) s φ := by
      unfold Quantum.mean
      rw [shadow_untagTree, lawWith_untag, ((alike g).trans
        (shadow_closed (tab g) hW hok (hA.2 ()) A.start W.start)).lawWith_eq, ← lawWith_untag, untag_marks]
      rfl
    simp only [e]
    exact hmean _ _ _ _ _ host s φ

theorem grows_integral [Fintype E] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → (E → Bool) → ℝ≥0∞) (hm : ∀ b, Measurable fun g => F g b) (h1 : ∀ g b, F g b ≤ 1) {c : ℝ}
    (hc : ∀ g, Grows (fun b => (F g b).toReal) c) : Grows (fun b => (∫⁻ g, F g b ∂μ).toReal) c := by
  intro z
  have fin (b : E → Bool) : ∫⁻ g, F g b ∂μ ≠ ⊤ :=
    ((lintegral_mono fun g => h1 g b).trans_lt (by simp)).ne
  have int (b : E → Bool) : Integrable (fun g => ((F g b).toReal : ℂ)) μ :=
    (integrable_toReal_of_lintegral_ne_top (hm b).aemeasurable (fin b)).ofReal
  have e : (poly fun b => (∫⁻ g, F g b ∂μ).toReal).eval z = ∫ g, (poly fun b => (F g b).toReal).eval z ∂μ := by
    simp only [Mixing.eval_poly]
    rw [integral_finsetSum _ fun b _ => (int b).mul_const _]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_mul_const, integral_complex_ofReal, integral_toReal (hm b).aemeasurable
      (.of_forall fun g => (h1 g b).trans_lt ENNReal.one_lt_top)]
  rw [e]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun g => hc g z)
def yes (r : Bool × Unit) : ℝ≥0∞ := @ite _ (r.1 = true) (propDecidable _) 1 0
theorem val_eq (D : Prog E (fun _ => Bool) Bool) : val D = fun b => (mean (fixedHost b) D () yes).toReal := by
  funext b; rw [val, fixed_eq_law, map_fst_apply]; rfl
theorem yes_le (b : E → Bool) (D : Prog E (fun _ => Bool) Bool) : mean (fixedHost b) D () yes ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right' (by unfold yes; split <;> simp)).trans
    (lawWith (fixedHost b) D ()).tsum_coe.le
abbrev point : Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
end Gluing
open Rime.Lemmas.OneRound.Mark.Gluing in
theorem markRule_of (h : TreeGrows) : MarkRule := by
  intro Q R A o q d m k n hA E _ W fit one
  obtain ⟨Ω, _, μ, _, T, caps, hm⟩ := bridge_one A hA fit one
  rw [val_eq]
  simp only [fun b => (hm Unit (fixedHost b) () yes).2]
  refine grows_integral μ _ (fun b => (hm Unit (fixedHost b) () yes).1) (fun g b => yes_le b _) fun g => ?_
  have := h E A.S (T g) q d (n + m) A.start (caps g) hA.1
  rwa [val_eq, Nat.cast_add] at this
open Rime.Lemmas.OneRound.Mark.Gluing in
theorem counted_of (h : MarkRule) : Counted := by
  intro Q R o p q k n hp
  let A : Attacker Unit Q R Bool := ⟨point, fun _ => 1, fun _ => after p .ret⟩
  have caps : A.Caps o 1 0 0 q := ⟨by simp [mass, A], fun _ => caps_after.2 ((Law.calls_iff.1 hp).imp fun _ _ _ => trivial)⟩
  have same : A.shadow () = p := (shadow_after p .ret _).trans (bind_ret p)
  have := h Q R A o 0 0 q k n caps
  rw [same] at this
  convert this using 1
  rw [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_add, div_pow, Real.sq_sqrt (by positivity)]
  ring
end Rime.Lemmas.OneRound.Mark
