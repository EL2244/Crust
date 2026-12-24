import Stateless.Steps.Proof.Realizes.Claims
/-! # The steps of the proof, joined on fixed values

The real run passes from `std` to `ahead` and to `ideal`, crosses to the simulator's run, and comes back to `std`. The shared
events are paid once, under the simulator's ideal run. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open scoped ENNReal

/-- A coupling with no factor and no error holds in both directions. -/
theorem coupled_symm {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') :
    Coupled (fun b a => Rel a b) 1 0 p' p := by
  intro G G' h1 h
  have e := c (fun a => 1 - min (G' a) 1) (fun b => 1 - G b) (fun _ => tsub_le_self)
    fun a b r => tsub_le_tsub_left (le_min (h b a r) (h1 b)) _
  have s1 : mean p (fun a => 1 - min (G' a) 1) + mean p (fun a => min (G' a) 1) = 1 := by
    rw [← mean_add]; exact (mean_congr _ fun a _ => tsub_add_cancel_of_le (min_le_right _ _)).trans (mean_const _ _)
  have s2 : mean p' (fun b => 1 - G b) + mean p' G = 1 := by
    rw [← mean_add]; exact (mean_congr _ fun b _ => tsub_add_cancel_of_le (h1 b)).trans (mean_const _ _)
  rw [one_mul, add_zero] at e ⊢
  refine le_trans ?_ (mean_mono p (g := fun a => min (G' a) 1) fun a _ => min_le_left _ _)
  refine (ENNReal.add_le_add_iff_left (a := mean p' fun b => 1 - G b) (mean_ne_top _ fun _ => tsub_le_self)).1 ?_
  exact (s2.trans s1.symm).le.trans (add_le_add e le_rfl)

/-- The field has more elements than nodes. -/
theorem card_gt (F : Nunatak.Engine.Field₂) : 2 ^ 16 < Fintype.card F.E := by
  obtain ⟨x, hx⟩ := F.spare
  simpa using Fintype.card_lt_of_injective_of_notMem F.nd F.nd_inj (b := x) fun ⟨i, e⟩ => hx i e.symm

/-- The three bounds add up to at most `loss`. -/
theorem sum_le_loss (P : Setup) (c n : ℕ) :
    ((c + 128 * n : ℕ) * (1 / Fintype.card P.F.E + 64 / (Fintype.card P.F.E - 2 ^ 16 : ℕ)) + 8 * (c + 128 * n : ℕ) ^ 2 / 2 ^ 512 +
      ((c + 128 * n : ℕ) / 2 ^ 256 + (n / 2 ^ 256 + n * P.blocks / Fintype.card P.F.E)) : ℝ≥0∞) ≤ ENNReal.ofReal (loss P c n) := by
  have hE := card_gt P.F
  unfold loss
  generalize Fintype.card P.F.E = E at *
  have h0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have h1 : (0 : ℝ) < (E : ℝ) - 2 ^ 16 := by
    have : ((2 ^ 16 : ℕ) : ℝ) < E := by exact_mod_cast hE
    push_cast at this; linarith
  have hQ : ((c : ℝ) + 128 * n) = (c + 128 * n : ℕ) := by push_cast; rfl
  have hD : (E : ℝ) - 2 ^ 16 = (E - 2 ^ 16 : ℕ) := by rw [Nat.cast_sub hE.le]; norm_num
  simp only [hQ, hD] at h1 ⊢
  generalize c + 128 * n = Q
  generalize E - 2 ^ 16 = D at *
  have e : ((Q : ℝ≥0∞) * (1 / E + 64 / D) + 8 * Q ^ 2 / 2 ^ 512 + (Q / 2 ^ 256 + (n / 2 ^ 256 + n * P.blocks / E))) =
      ENNReal.ofReal (Q * (1 / E + 64 / D) + 8 * Q ^ 2 / 2 ^ 512 + (Q / 2 ^ 256 + (n / 2 ^ 256 + n * P.blocks / E))) := by
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have a1 : (0 : ℝ) ≤ Q / 2 ^ 256 := by positivity
  have a2 : (0 : ℝ) ≤ n / E := by positivity
  have : (Q : ℝ) * (1 / E + 64 / D + 2 / 2 ^ 256) + n * ((P.blocks + 1) / E + 1 / 2 ^ 256) + 8 * Q ^ 2 / 2 ^ 512 =
      Q * (1 / E + 64 / D) + 8 * Q ^ 2 / 2 ^ 512 + (Q / 2 ^ 256 + (n / 2 ^ 256 + n * P.blocks / E)) + (Q / 2 ^ 256 + n / E) := by
    generalize (2 : ℝ) ^ 256 = x; generalize (2 : ℝ) ^ 512 = y; ring
  rw [this]
  exact le_add_of_nonneg_right (add_nonneg a1 a2)

/-- The chance of the shared events under the simulator's ideal run. -/
theorem lost_le (hR : Reads) (hC : Counted) (hT : FewTests) (hB : BadBound) (hH : HitBound) (hP : PassedBound) {P : Setup}
    (X : Fix P) {α : Type} (p : Prog (Asks P) (Asks.Reply P) α) {c n : ℕ} (hc : p.Calls Sum.isLeft c)
    (hn : p.Calls Sum.isRight n) :
    mean (X.simRun (ideal X.J X.held X.stated) St.init p) (fun r => ind r.2.1.Lost) ≤ ENNReal.ofReal (loss P c n) := by
  have sp := hC P (blank X.J X.n) (fun (m : Shown) _ => m.1) X.A X.H X.pk X.J p c n hc hn
  have b1 := hB P X.J X.held X.stated (hR P X) X.simHost (X.simCode p) ⟨∅, ∅, ∅⟩ _ sp
  have b2 := hH P X.J X.held X.stated X.simHost (X.simCode p) ⟨∅, ∅, ∅⟩ _ sp
  have b3 := hP P X.J X.held X.stated X.simHost (X.simCode p) ⟨∅, ∅, ∅⟩ n
  have few := hT P (blank X.J X.n) (fun (m : Shown) _ => m.1) X.A X.H X.pk X.J X.held X.stated X.simHost ⟨∅, ∅, ∅⟩ p n hn
  refine le_trans ?_ ((add_le_add b1 (add_le_add b2 b3)).trans (sum_le_loss P c n))
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun r hr => le_trans (ind_mono fun h => ?_) ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _)))
  by_cases b : r.2.1.2.bad
  · exact .inl b
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨b, h⟩)
  · exact .inr (.inr ⟨(few r hr).1, (few r hr).2, h⟩)

/-- **The steps give the claim on fixed values.** -/
theorem onFixed_of : Ahead → Idealizes → Reads → Lockstep → Counted → FewTests → BadBound → HitBound → PassedBound →
    OnFixed := by
  intro hA hI hR hL hC hT hB hH hP P X ok α p c n hc hn F F' h1 hF
  -- the tests, read on the results, the notes and the book alone
  let φ : (α × Notes) × Unit → ℝ≥0∞ := fun a => ⨆ T, F (a.1, T, a.2)
  let φ' : (α × Notes) × Sessions.Book → ℝ≥0∞ := fun b => min 1 (⨅ T, F' (b.1, T, b.2))
  have φ1 : ∀ a, φ a ≤ 1 := fun a => iSup_le fun T => h1 _
  have φφ' : ∀ a b, X.End a.2 b → φ (a, ()) ≤ φ' (a, b) := fun a b e =>
    le_min (φ1 _) (iSup_le fun T => le_iInf fun T' => hF _ _ ⟨rfl, e⟩)
  have c1 := hI P X.J X.held X.stated X.realHost (X.realCode p) ()
  have c2 := hL P X ok p
  have c3 := coupled_symm (hI P X.J X.held X.stated X.simHost (X.simCode p) ⟨∅, ∅, ∅⟩)
  -- the real side
  have s1 : mean (X.realRun (std X.J X.held) (fun _ => none) p) F ≤
      mean (X.realRun (ahead X.J X.held) (fun _ => none) p) fun r => φ (r.1, r.2.2) :=
    (mean_mono _ fun r _ => le_iSup (fun T => F (r.1, T, r.2.2)) r.2.1).trans
      (hA P X.J X.held X.realHost (X.realCode p) () φ).le
  have s2 := c1 (fun r => φ (r.1, r.2.2)) (fun r => min 1 (φ (r.1, r.2.2) + ind r.2.1.Dead)) (fun _ => φ1 _) fun r r' e => by
    refine le_min (φ1 _) (e.elim (fun d => ?_) fun e => ?_)
    · rw [ind_pos d]; exact (φ1 _).trans le_add_self
    · rw [e.1, e.2]; exact le_self_add
  -- across
  have s3 := c2 (fun r => min 1 (φ (r.1, r.2.2) + ind r.2.1.Dead))
    (fun r => ind (¬ r.2.1.Dead) * φ' (r.1, r.2.2) + ind r.2.1.Lost) (fun _ => min_le_left _ _) fun r r' e => by
      by_cases l : r'.2.1.Lost
      · rw [ind_pos l]; exact (min_le_left _ _).trans le_add_self
      rcases e with b | ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
      · exact absurd (.inl b) l
      have d : ¬ r.2.1.Dead := fun d => d.elim e3 fun d => d.elim e8 fun d => l (.inr (by rwa [← e5, ← e6, ← e7]))
      rw [ind_neg d, ind_pos (show ¬ r'.2.1.Dead from fun d => d.elim e4 l), one_mul, add_zero, ← e1]
      exact (min_le_right _ _).trans ((φφ' _ _ e2).trans le_self_add)
  -- the simulator's side
  have s4 := c3 (fun r => ind (¬ r.2.1.Dead) * φ' (r.1, r.2.2)) (fun r => φ' (r.1, r.2.2))
    (fun _ => mul_le_one' (ind_le_one _) (min_le_left _ _)) fun r' r e => by
      rcases e with d | e
      · rw [ind_neg (not_not.2 d), zero_mul]; exact zero_le
      · rw [e.1, e.2]; exact mul_le_of_le_one_left' (ind_le_one _)
  have s5 : mean (X.simRun (ahead X.J X.held) (fun _ => none) p) (fun r => φ' (r.1, r.2.2)) ≤
      mean (X.simRun (std X.J X.held) (fun _ => none) p) F' :=
    (hA P X.J X.held X.simHost (X.simCode p) ⟨∅, ∅, ∅⟩ φ').ge.trans
      (mean_mono _ fun r _ => (min_le_right _ _).trans (iInf_le (fun T => F' (r.1, T, r.2.2)) r.2.1))
  rw [one_mul, add_zero] at s2 s3 s4
  rw [mean_add] at s3
  rw [one_mul]
  exact s1.trans (s2.trans (s3.trans (add_le_add (s4.trans s5) (lost_le hR hC hT hB hH hP X p hc hn))))
end Stateless.Steps.Ops
