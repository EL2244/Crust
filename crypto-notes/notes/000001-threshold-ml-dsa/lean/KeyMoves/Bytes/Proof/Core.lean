import KeyMoves.Bytes.Proof.CoreScene
import KeyMoves.Bytes.Proof.Join
import KeyMoves.Proof.SizesNames

/-! # The step between strings and symbols -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (eachOf)
variable {T : Sorts} {F : Frame T} {α : Type} {γ : ℝ} {calls made held : ℕ}

theorem real_mid (P : Public) (C : Picks (On T)) (A : Prog (@Move T) (fun _ => @Answer T) α) : A.serve (world (step (F := F) P C)) ({}, 0) =
    (fun r => (r.1, r.2.1.1, r.2.2)) <$> A.serve (world (midB C false P)) (first T) := by
  refine (serve_abs (fun z : Held T => (z.1.1, z.2)) (fun m z => ?_) A (first T)).symm
  rcases m with ⟨x, ev⟩ | o | _ | _ | _
  · simp only [world]; split
    · simp only [midB, Bool.false_eq_true, if_false, OptionT.run_map, Functor.map_map]
      exact congrArg (· <$> _) (funext fun | none => rfl | some _ => rfl)
    · rfl
  · cases o <;> rfl
  · rfl
  · rfl
  · simp only [world, Functor.map_map]
theorem realCode_eq (C) (A : @Network T α) (P) : realCode (F := F) C A P = Prod.fst <$> (A P).serve (world (midB (C P) false P)) (first T) :=
  (congrArg (Prod.fst <$> ·) (real_mid ..)).trans (Functor.map_map ..)
theorem idealCode_eq (C) (A : @Network T α) (P) : idealCode (F := F) C A P = Prod.fst <$> (A P).serve (world (midB (C P) true P)) (first T) := rfl
theorem lostCode_eq (C) (A : @Network T Unit) (P) :
    lostCode (F := F) C A P = (fun r => Lost F P r.2.1.1) <$> (A P).serve (world (midB (C P) false P)) (first T) :=
  (congrArg ((fun r : Unit × State (On T) × (ℕ → T.V) => Lost F P r.2.1) <$> ·) (real_mid ..)).trans (Functor.map_map ..)
theorem eager_map {β : Type} (keys links) (f : α → β) (p : Prog (Call F) Call.Ans α) (φ) : eager keys links (f <$> p) φ = eager keys links p fun a => φ (f a) := by
  simp only [eager, mean_lawWith_map]
/-- A bound for all distinct keys holds in the mean but for equal keys. -/
theorem over_scenes [Countable T.Prof] {f g : Keys F → Links F → ℝ≥0∞} {ε : ℝ≥0∞} (hf : ∀ a b, f a b ≤ 1) (h : ∀ G : Scene F, f G.keys G.links ≤ g G.keys G.links + ε) :
    mean (eachOf fun _ => F.suite.keygen) (fun keys => mean (eachOf fun _ => F.suite.linkgen) (f keys)) ≤
      mean (eachOf fun _ => F.suite.keygen) (fun keys => mean (eachOf fun _ => F.suite.linkgen) (g keys)) +
        ((F.n : ℝ≥0∞) ^ 2 * (.ofReal (twice F.suite.keygen) + .ofReal (twice F.suite.linkgen)) + ε) := by
  obtain ⟨num, inj⟩ := exists_injective_nat (Word (On T))
  calc _ ≤ mean (eachOf fun _ => F.suite.keygen) fun keys => mean (eachOf fun _ => F.suite.linkgen) fun links =>
        g keys links + (ind (¬ Injective fun p => (keys p).1) + ind (¬ Injective fun p => (links p).1) + ε) := by
        refine mean_mono _ fun keys _ => mean_mono _ fun links _ => ?_
        by_cases a : Injective fun p => (keys p).1
        · by_cases b : Injective fun p => (links p).1
          · exact (h ⟨keys, links, num, inj, a, b⟩).trans (add_le_add_right le_add_self _)
          · exact (hf ..).trans ((ind_pos b).ge.trans ((le_add_self.trans le_self_add).trans le_add_self))
        · exact (hf ..).trans ((ind_pos a).ge.trans ((le_self_add.trans le_self_add).trans le_add_self))
    _ ≤ _ := by
        simp only [mean_add, mean_const, mul_add]
        gcongr <;> exact twice_le ..
theorem terms_le (hγ : F.suite.Spread γ) : (F.n : ℝ≥0∞) ^ 2 * (.ofReal (twice F.suite.keygen) + .ofReal (twice F.suite.linkgen)) +
    (2 * late F γ calls held + 2 * mishap F γ calls made held) ≤ .ofReal (coreTerms F γ calls made held) := by
  have g : 0 ≤ γ := (zero_le_share _).trans (hγ 0 0)
  have t₁ : 0 ≤ twice F.suite.keygen := ENNReal.toReal_nonneg
  have t₂ : 0 ≤ twice F.suite.linkgen := ENNReal.toReal_nonneg
  unfold late mishap coreTerms
  rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_ofReal g, ENNReal.toReal_ofReal t₁, ENNReal.toReal_ofReal t₂]
  generalize Fintype.card F.Slot = S
  have a : 2 * ((calls + held) * (2 * (calls + held) + held + 2)) ≤ 15 * (calls + held) ^ 2 := by
    rcases Nat.eq_zero_or_pos (calls + held) with e | e
    · simp [e]
    · nlinarith [Nat.le_add_left held calls]
  have b : 2 * (S * (calls + held)) + 2 * (min made calls * (calls + held + held + 1)) ≤ 4 * (made + S) * (calls + held + S) := by
    have : min made calls * (calls + held + held + 1) ≤ made * (2 * (calls + held)) := by
      rcases Nat.eq_zero_or_pos calls with e | e
      · simp [e]
      · exact Nat.mul_le_mul (min_le_left ..) (by omega)
    nlinarith
  have a' := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 a) (show (0 : ℝ) ≤ 2 ^ F.bits by positivity)
  have b' := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 b) g
  have c' : (2 * held : ℝ) / 2 ^ 256 ≤ 4 * (calls + held) / 2 ^ 256 := by gcongr ?_ / _; linarith [Nat.cast_nonneg (α := ℝ) calls, Nat.cast_nonneg (α := ℝ) held]
  generalize min made calls = M at *
  push_cast at a' b' ⊢
  rw [mul_div_assoc 2] at a' c'
  linarith
theorem eager_le_one (keys links) (p : Prog (Call F) Call.Ans Prop) : eager keys links p ind ≤ 1 := mean_le_one _ fun _ => mean_ind_le_one ..

theorem coreRealizes : CoreRealizes := fun T F C A e₁ e₂ e₃ γ calls made held q₁ q₂ q₃ _ hγ hR hC h h' hA => by
  have core : 0 ≤ coreTerms F γ calls made held := by
    have g : 0 ≤ γ := (zero_le_share _).trans (hγ 0 0)
    have t₁ : 0 ≤ twice F.suite.keygen := ENNReal.toReal_nonneg
    have t₂ : 0 ≤ twice F.suite.linkgen := ENNReal.toReal_nonneg
    unfold coreTerms; positivity
  have q : 0 ≤ q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃ := by obtain ⟨a, b, c⟩ := (hR (F.home 0).1.profile).errors; positivity
  rw [ideal_eq, ideal_eq, add_assoc]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => eager_le_one ..) (add_nonneg core q) ((over_scenes (fun _ _ => eager_le_one ..)
    fun G => ?_).trans (add_le_add_right ((add_assoc ..).ge.trans ((add_le_add_left (terms_le hγ) _).trans_eq (ENNReal.ofReal_add core q).symm)) _))
  have a := h G.P; have b := h' G.P
  simp only [realCode_eq, idealCode_eq, eager_map] at a b ⊢
  exact scene_realizes hγ hR (hC _) ⟨a.1.of_map, a.2.of_map, (hA _).1⟩ ⟨b.1.of_map, b.2.of_map, (hA _).1⟩ (hA _).2.1 (hA _).2.2.1 (hA _).2.2.2
theorem coreNotLost : CoreNotLost := fun T F C A γ calls made held _ hγ h hA => by
  rw [ideal_eq]
  refine ENNReal.toReal_le_of_le_ofReal ?_ ((over_scenes (g := fun _ _ => 0) (ε := 2 * late F γ calls held + 2 * mishap F γ calls made held)
    (fun _ _ => eager_le_one ..) fun G => ?_).trans (by simpa only [mean_const, zero_add] using terms_le hγ))
  · have g : 0 ≤ γ := (zero_le_share _).trans (hγ 0 0)
    have t₁ : 0 ≤ twice F.suite.keygen := ENNReal.toReal_nonneg
    have t₂ : 0 ≤ twice F.suite.linkgen := ENNReal.toReal_nonneg
    unfold coreTerms; positivity
  have a := h G.P
  simp only [lostCode_eq, eager_map, zero_add, two_mul] at a ⊢
  exact (scene_notLost hγ ⟨a.1.of_map, a.2.of_map, hA _⟩).trans (add_le_add le_self_add le_self_add)

end KeyMoves.Bytes
