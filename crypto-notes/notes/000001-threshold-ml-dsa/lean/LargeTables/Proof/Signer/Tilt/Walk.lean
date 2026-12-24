import LargeTables.Proof.Signer.Plan
import MoulinTables.Proof.Shifts
import MoulinCores.Proof.Tests.Many

/-! # The tilt: the potential, and the walk along one list -/
noncomputable section
namespace LargeTables.Signer.Tilt
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)
open MoulinCores.Tests (mean_marked unmarked_le_one weight_holder)
open scoped ENNReal

/-- The bound for `n` tests still to pay and the moment `W`. -/
def Φ (δ : ℝ) (n : ℕ) (W y : ℝ≥0∞) : ℝ≥0∞ := n * .ofReal (bits δ) + W ^ (256 : ℝ)⁻¹ * y ^ (1 - (256 : ℝ)⁻¹)
variable {δ : ℝ}
theorem Φ_mono {n n' : ℕ} {W W' : ℝ≥0∞} (hn : n ≤ n') (hW : W ≤ W') (y : ℝ≥0∞) : Φ δ n W y ≤ Φ δ n' W' y := by
  unfold Φ; gcongr
theorem le_Φ {n : ℕ} {W y : ℝ≥0∞} (hW : 1 ≤ W) (hy : y ≤ 1) : y ≤ Φ δ n W y := by
  refine le_trans ?_ le_add_self
  calc y = y ^ (1 : ℝ) := (ENNReal.rpow_one y).symm
    _ ≤ y ^ (1 - (256 : ℝ)⁻¹) := ENNReal.rpow_le_rpow_of_exponent_ge hy (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left' (ENNReal.one_le_rpow hW (by norm_num))
theorem jensen {β : Type} (n : ℕ) (W : ℝ≥0∞) (P : PMF β) (g : β → ℝ≥0∞) : mean P (fun b => Φ δ n W (g b)) ≤ Φ δ n W (mean P g) := by
  simp only [Φ, mean_add, mean_const, mean_mul]
  exact add_le_add_right (mul_le_mul_right (mean_rpow_le P g (by norm_num) (by norm_num)) _) _
theorem same {β : Type} {n : ℕ} {W : ℝ≥0∞} (P : PMF β) {f g : β → ℝ≥0∞} (h : ∀ b ∈ P.support, f b ≤ Φ δ n W (g b)) :
    mean P f ≤ Φ δ n W (mean P g) := (mean_mono P h).trans (jensen n W P g)
/-- A draw that enters the moment costs its mean. -/
theorem drawn {β : Type} {n : ℕ} {W M : ℝ≥0∞} (P : PMF β) {f g w : β → ℝ≥0∞} (hw : mean P w ≤ M) (h : ∀ b, f b ≤ Φ δ n (W * w b) (g b)) :
    mean P f ≤ Φ δ n (W * M) (mean P g) := by
  refine (mean_mono P fun b _ => h b).trans ?_
  simp only [Φ, mean_add, mean_const]
  refine add_le_add_right ((holder_mean P (fun b => W * w b) g (by norm_num) (by norm_num)).trans ?_) _
  rw [mean_mul]; gcongr
/-- One test. -/
theorem tested {β : Type} {n : ℕ} {W M : ℝ≥0∞} (T : PMF (Prop × β)) (T' : PMF β) (hM : M ≠ ⊤)
    (far : T.toOuterMeasure {y | y.1} ≤ .ofReal (bits δ)) (moment : ∑' y, T (False, y) ^ (256 : ℝ) / T' y ^ (255 : ℝ) ≤ M)
    {f g : β → ℝ≥0∞} (f1 : ∀ y, f y ≤ 1) (h : ∀ y, f y ≤ Φ δ n W (g y)) : mean (T.map Prod.snd) f ≤ Φ δ (n + 1) (W * M) (mean T' g) := by
  rw [mean_map]
  refine (mean_marked T f1).trans ?_
  have hold := weight_holder (a := 256) (by norm_num) (fun y => T (False, y)) T' hM (by rwa [show (256 : ℝ) - 1 = 255 by norm_num]) g
  have step (y) : T (False, y) * f y ≤ n * .ofReal (bits δ) * T (False, y) + W ^ (256 : ℝ)⁻¹ * (T (False, y) * g y ^ (1 - (256 : ℝ)⁻¹)) :=
    (mul_le_mul_right (h y) _).trans (by simp only [Φ]; ring_nf; rfl)
  calc _ ≤ .ofReal (bits δ) + (n * .ofReal (bits δ) * ∑' y, T (False, y) +
        W ^ (256 : ℝ)⁻¹ * ∑' y, T (False, y) * g y ^ (1 - (256 : ℝ)⁻¹)) := by
        refine add_le_add far ((ENNReal.tsum_le_tsum step).trans_eq ?_)
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ .ofReal (bits δ) + (n * .ofReal (bits δ) * 1 + W ^ (256 : ℝ)⁻¹ * (M ^ (256 : ℝ)⁻¹ * mean T' g ^ (1 - (256 : ℝ)⁻¹))) := by
        gcongr; exact unmarked_le_one T
    _ = _ := by simp only [Φ]; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; push_cast; ring

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : PMF α) (f : α → PMF β) :
    (if c then a.bind f else b.bind f) = (if c then a else b).bind f := by split_ifs <;> rfl
theorem fit_pickOf {ball o c} (h : pickOf ball o = some c) : Fit c := by
  have m := List.mem_of_find?_eq_some h
  have a : Admitted c := of_decide_eq_true (List.find?_some (p := fun c => decide (Admitted c)) h)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
  exact fit_sampleInBall _ a

variable {F : Form} {p : Profile} (ball : Seed → Out) (key : Key)
/-- The moment that an attempt with these values may cost. -/
def wt (F : Form) (o : Fin 16 → Out) : ℝ≥0∞ := max 1 (.ofReal ((pickOf ball o).elim 1 fun c => weightOf F.row (excess (shift c key.2))))
abbrev Plans (F : Form) := Name → Option (Name × Chal × F.M × Option Pair)
/-- The attempt stands in the list, and no earlier position has a pass. -/
def Behind (l : List Position) (plans : Plans F) (a : Name) : Prop :=
  ∃ (i : ℕ) (y : Position), l[i]? = some y ∧ y.attempt = a ∧ ∀ i' < i, ∀ x : Position, l[i']? = some x → (plans x.kit).bind (·.2.2.2) = none

variable {ball key}
theorem walk_bound (one : OneTest) (shifts : Shifts) (ok : (Fine F)) (good : GoodKey key) (s : Early F p) (l : Listing p) {n : ℕ} {W : ℝ≥0∞}
    (hW : 1 ≤ W) : ∀ (rest : List Position) (live : Bool) (plans : Plans F) (P : Finset Name), (∀ x ∈ rest, x.attempt ∈ P) →
    (rest.map (·.attempt)).Nodup → (rest.map (·.kit)).Nodup → ∀ f g : Option (Writes × Drawn × Plans F) → ℝ≥0∞, (∀ r, f r ≤ 1) →
    f none ≤ Φ 166 0 1 (g none) →
    (∀ w P', P' ⊆ P → (∀ a ∈ P, a ∉ P' → live = true ∧ Behind rest w.2.2 a) → (∀ k ∉ rest.map (·.kit), w.2.2 k = plans k) →
      f (some w) ≤ Φ 166 (n + #P') (W * ∏ a ∈ P', wt ball key F (s.values a)) (g (some w))) →
    mean (earlyWalk ball key.pub (keyed F key.2) True s l rest live plans) f ≤
      Φ 166 (n + #P) (W * ∏ a ∈ P, wt ball key F (s.values a)) (mean (earlyWalk ball key.pub (coinTest F) True s l rest live plans) g)
  | [], live, plans, P, _, _, _, f, g, _, _, h => by
    simp only [earlyWalk, pure, mean_pure]
    exact h _ P Subset.rfl (fun a m n => (n m).elim) fun _ _ => rfl
  | x :: rest, live, plans, P, hP, na, nk, f, g, f1, h0, h => by
    have one_le (P : Finset Name) : 1 ≤ W * ∏ a ∈ P, wt ball key F (s.values a) :=
      one_le_mul hW (one_le_prod' fun _ _ => le_max_left ..)
    simp only [List.map_cons, List.nodup_cons] at na nk
    simp only [earlyWalk, bind, mean_bind]
    refine same (unif Plus) fun y _ => ?_
    simp only [bind_ite, mean_bind]
    refine same (if live = true then pure (s.values x.attempt) else unif (Fin 16 → Out)) fun o ho => ?_
    cases e : (if live = true then pickOf ball o else none) with
    | none =>
      simp only [Option.elim, PMF.monad_map_eq_map, mean_map]
      refine walk_bound one shifts ok good s l hW rest false plans P (fun z hz => hP z (.tail _ hz)) na.2 nk.2 _ _ (fun _ => f1 _) h0
        fun w P' sub rem keep => h _ P' sub (fun a m m' => absurd (rem a m m').1 (by simp)) fun k hk => keep k fun m => hk (.tail _ m)
    | some c =>
      obtain ⟨rfl, ep⟩ : live = true ∧ pickOf ball o = some c := by split_ifs at e with hl; exact ⟨hl, e⟩
      obtain rfl : o = s.values x.attempt := by simpa [pure] using ho
      simp only [Option.elim, true_and]
      split_ifs with sm
      · have fit := fit_pickOf ep
        have xa := hP x (.head _)
        simp only [mean_bind]
        refine same _ fun D _ => ?_
        obtain ⟨far, moment⟩ := one F key.2 (s.seen.cover x.attempt) (s.seen.face x.kit) c D (s.seen.commit x.attempt).1 ok fit
          (shifts _ _ good.2.2.1 good.2.2.2.1 good.2.2.2.2 fit)
        rw [keyed, PMF.monad_map_eq_map]
        refine (tested (n := n + #(P.erase x.attempt)) (W := W * ∏ a ∈ P.erase x.attempt, wt ball key F (s.values a)) _ _ ENNReal.ofReal_ne_top
          far moment (fun _ => mean_le_one _ f1) fun z => ?_).trans (Φ_mono ?_ ?_ _)
        · simp only [PMF.monad_map_eq_map, mean_map]
          refine walk_bound one shifts ok good s l hW rest z.isNone _ (P.erase x.attempt)
            (fun u hu => mem_erase.2 ⟨fun e => na.1 (e ▸ List.mem_map_of_mem hu), hP u (.tail _ hu)⟩) na.2 nk.2 _ _ (fun _ => f1 _) h0
            fun w P' sub rem keep => h _ P' (sub.trans (erase_subset ..)) (fun a m m' => ⟨rfl, ?_⟩) fun k hk => ?_
          · by_cases ea : a = x.attempt
            · exact ⟨0, x, rfl, ea.symm, fun _ h => absurd h (Nat.not_lt_zero _)⟩
            · obtain ⟨zn, i, u, hu, ua, lt⟩ := rem a (mem_erase.2 ⟨ea, m⟩) m'
              refine ⟨i + 1, u, hu, ua, fun i' hi v hv => ?_⟩
              cases i' with
              | zero =>
                obtain rfl : x = v := Option.some.inj hv
                show (w.2.2 x.kit).bind _ = none
                rw [keep _ nk.1, update_self]; exact Option.isNone_iff_eq_none.1 zn
              | succ j => exact lt j (by omega) v hv
          · show w.2.2 k = plans k
            rw [keep k fun m => hk (.tail _ m), update_of_ne fun (e : k = x.kit) => hk (by simp [e])]
        · have := card_erase_add_one xa; omega
        · rw [mul_assoc, ← prod_erase_mul P _ xa]
          gcongr
          rw [wt, ep]; exact le_max_right ..
      · simp only [pure, mean_pure]
        exact h0.trans (Φ_mono (Nat.zero_le _) (one_le P) _)

end LargeTables.Signer.Tilt
