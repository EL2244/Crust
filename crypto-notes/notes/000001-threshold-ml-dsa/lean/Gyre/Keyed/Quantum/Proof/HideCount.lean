import Gyre.Keyed.Quantum.Proof.HideRun
import Gyre.Keyed.Quantum.Proof.ShiftMeasure
/-! # The hidden set is hidden

A point of the set names one hidden value. The shift of that value by an offset keeps the law of the tables and the replies
of the run, so a player names the value at most as often as the value plus the offset. A point names one value with one offset,
and there are 2 ^ 256 offsets. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Gyre.Engine Classical Finset Prog MeasureTheory
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-! ## Counting -/
theorem mean_tsum_swap {ι : Type} (q : PMF α) (f : ι → α → ℝ≥0∞) : mean q (fun a => ∑' i, f i a) = ∑' i, mean q (f i) := by
  unfold mean
  simp_rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm
theorem tsum_ind_le_one {ι : Type} {P : ι → Prop} (h : ∀ i j, P i → P j → i = j) : ∑' i, Common.ind (P i) ≤ 1 := by
  by_cases e : ∃ i, P i
  · obtain ⟨i, hi⟩ := e
    rw [tsum_eq_single i fun j hj => ind_neg fun pj => hj (h j i pj hi)]
    exact ind_le_one _
  · simp [fun i => ind_neg fun pi => e ⟨i, pi⟩]
theorem count_bound {Ω ι K : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable ι] [Fintype K] (k₀ : K)
    (A : ι → K → Ω → ℝ≥0∞) (hm : ∀ t d, Measurable (A t d)) (G : Ω → ℝ≥0∞) (hG : ∀ w, G w ≤ ∑' t, A t k₀ w)
    (hs : ∀ t d, ∫⁻ w, A t k₀ w ∂μ ≤ ∫⁻ w, A t d w ∂μ) (h1 : ∀ w, ∑' j : ι × K, A j.1 j.2 w ≤ 1) :
    Fintype.card K * ∫⁻ w, G w ∂μ ≤ 1 :=
  calc Fintype.card K * ∫⁻ w, G w ∂μ ≤ Fintype.card K * ∫⁻ w, ∑' t, A t k₀ w ∂μ := by gcongr with w; exact hG w
    _ = ∑' t, ∑' _ : K, ∫⁻ w, A t k₀ w ∂μ := by
      rw [lintegral_tsum fun t => (hm t k₀).aemeasurable, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun t => by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑' t, ∑' d : K, ∫⁻ w, A t d w ∂μ := ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum (hs t)
    _ = ∫⁻ w, ∑' j : ι × K, A j.1 j.2 w ∂μ := by
      rw [lintegral_tsum fun j : ι × K => (hm j.1 j.2).aemeasurable, ENNReal.tsum_prod']
    _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono h1
    _ = 1 := by simp

/-! ## Targets in the two runs -/
theorem tgt_mem (δ : Shift p) (z : Seeds p.N π) (m : Mem p π) (x : In p π) : tgt z (δ.mem m) x = tgt z m x := by
  cases x <;> simp only [tgt, Shift.mem_shown]
theorem unshown_mem (δ : Shift p) (m : Mem p π) (t : Target p) : Unshown (δ.mem m) t ↔ Unshown m t := by
  rcases t with ⟨a, l⟩ | ⟨a, l⟩ | ⟨a, l⟩ | ⟨i, l⟩ <;> simp only [Unshown, Shift.mem_shown]
/-- The shift of a value that is not shown moves nothing shown. -/
theorem live_of_unshown {m : Mem p π} (ho : ∀ a ∈ m.opened, ∃ x, Dealer m.state a.1 a.2 x) {t : Target p} (ht : Unshown m t) (d : Key) :
    (single t d).Live m := by
  have key {a : Address p} {l : Party p} (hs : ¬ m.Shown a.1 a.2 l) :
      a ∉ m.opened ∧ (l ∈ p.C → ∀ x ∈ m.state.procs, x.party = a.2 → x.batch.map (·.sid) ≠ some a.1) :=
    ⟨fun h => let ⟨x, hx⟩ := ho a h; hs ⟨⟨x, hx⟩, .inr h⟩, fun hl x hx e b => hs ⟨⟨x, hx, e, b⟩, .inl hl⟩⟩
  rcases t with ⟨a, l⟩ | ⟨a, l⟩ | ⟨a, l⟩ | ⟨i, l⟩
  · refine ⟨fun a' l' h => ?_, fun _ _ h => (h rfl).elim⟩
    obtain ⟨rfl, rfl⟩ := single_apply_ne (h.resolve_right fun h => h.elim (· rfl) (· rfl))
    exact ⟨ht.1, (key ht.2).1, fun hl => ⟨rfl, (key ht.2).2 hl⟩⟩
  · refine ⟨fun a' l' h => ?_, fun _ _ h => (h rfl).elim⟩
    obtain ⟨rfl, rfl⟩ := single_apply_ne ((h.resolve_left (· rfl)).resolve_right (· rfl))
    exact ⟨ht.1, (key ht.2).1, fun hl => ⟨rfl, (key ht.2).2 hl⟩⟩
  · refine ⟨fun a' l' h => ?_, fun _ _ h => (h rfl).elim⟩
    obtain ⟨rfl, rfl⟩ := single_apply_ne ((h.resolve_left (· rfl)).resolve_left (· rfl))
    exact ⟨ht.2.1, (key ht.2.2.2).1, fun hl => (ht.2.2.1 hl).elim⟩
  · refine ⟨fun a' l' h => (h.elim (· rfl) fun h => h.elim (· rfl) (· rfl)).elim, fun i' l' h => ?_⟩
    obtain ⟨rfl, rfl⟩ := single_apply_ne h
    exact ht
/-- The end of a run names the key `k` for the target, which is not shown, and no clash has come. -/
def Names (z : Seeds p.N π) (t : Target p) (k : Key) (r : Option (In p π) × HState p π) : Prop :=
  ∃ x, r.1 = some x ∧ tgt z r.2.2.1 x = some t ∧ named x = k ∧ Unshown r.2.2.1 t ∧ ¬ Clash r.2.2.2
/-- The hidden value, read from the tables. -/
def secretP (u : Party p → Party p → Key) : Target p → Tabs p π Key
  | .inl (a, l) => (·.1 l) <$> drawn a
  | .inr (.inl (a, l)) => do priv (.tagKey ((← drawn a).1 l) a.1 a.2 l)
  | .inr (.inr (.inl (a, l))) => do
    let h : Key ← priv (.half ((← drawn (a.1, a.2)).1 l) a.1 a.2 l)
    let h' : Key ← priv (.half ((← drawn (a.1, l)).1 a.2) a.1 l a.2)
    pure (h + h')
  | .inr (.inr (.inr (i, l))) => pure (u i l)
theorem fixed_secretP (T : Table p π) (u : Party p → Party p → Key) (t : Target p) : fixed T (secretP u t) = PMF.pure (secret T u t) := by
  rcases t with ⟨a, l⟩ | ⟨a, l⟩ | ⟨a, l⟩ | ⟨i, l⟩ <;> rfl
theorem hread_clash (z : Seeds p.N π) {s : HState p π} (hc : Clash s.2.2) (x : In p π) : hread z true s x = hread z false s x := by
  have e : (true = true ∧ ¬ Clash s.2.2) = (false = true ∧ ¬ Clash s.2.2) := propext ⟨fun h => (h.2 hc).elim, fun h => (h.2 hc).elim⟩
  have g (b : Bool) (y : In p π) (hy : ∀ n i t k, y ≠ .nonce n i t k) :
      hread z b s y = look (withU z s.1) 0 (b = true ∧ ¬ Clash s.2.2) False s.2.1 y := by
    cases y <;> first | rfl | exact (hy _ _ _ _ rfl).elim
  by_cases hy : ∀ n i t k, x ≠ .nonce n i t k
  · rw [g true x hy, g false x hy, e]
  · simp only [not_forall, not_not] at hy
    obtain ⟨n, i, t, k, rfl⟩ := hy
    rfl

variable (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (P : Hide.Player (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π)) (Option (In p π)))
/-- The run of world false from the uniform link keys `u`. -/
def hrun (u : Party p → Party p → Key) : Tabs p π (Option (In p π) × HState p π) :=
  P.serve ((hostH z ω enc mat Γ H E).answer false) (u, .empty, [])
/-- The chance on the tables that the run names the hidden value plus the offset. -/
def nameChance (t : Target p) (d : Key) (T : Table p π) : ℝ≥0∞ :=
  mean (unif (Party p → Party p → Key)) fun u => mean (fixed T (hrun z ω enc mat Γ H E P u)) fun r =>
    Common.ind (Names z t (secret T r.2.1 t + d) r)
theorem measurable_nameChance (t : Target p) (d : Key) : Measurable (nameChance z ω enc mat Γ H E P t d) := by
  have e : nameChance z ω enc mat Γ H E P t d = fun T => avg (fixed T (sample (unif (Party p → Party p → Key)) >>= fun u =>
      hrun z ω enc mat Γ H E P u >>= fun r => (r, ·) <$> secretP r.2.1 t)) fun y => Common.ind (Names z t (y.2 + d) y.1) := by
    funext T
    change _ = mean _ _
    simp only [nameChance, fixed_bind_of, fixed_sample', Threshold.Witness.fixed_map, fixed_secretP, mean_bind, mean_map, mean_pure]
  rw [e]
  exact measurable_fixed _ _
theorem nameChance_sum (T : Table p π) : ∑' j : Target p × Key, nameChance z ω enc mat Γ H E P j.1 j.2 T ≤ 1 := by
  unfold nameChance
  rw [← mean_tsum_swap]
  refine mean_le _ fun u _ => ?_
  rw [← mean_tsum_swap]
  refine mean_le _ fun r _ => tsum_ind_le_one ?_
  rintro ⟨t, d⟩ ⟨t', d'⟩ ⟨x, hx, a, b, -⟩ ⟨x', hx', a', b', -⟩
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain rfl : t = t' := Option.some.inj (a.symm.trans a')
  exact Prod.ext rfl (add_left_cancel (b.symm.trans b'))
variable {ω enc}
theorem nameChance_shift (hd : DriveSim) (hl : DealSim) (he : Function.Injective enc) (hω : Function.Injective ω.2) (t : Target p) (d : Key) :
    ∫⁻ T, nameChance z ω enc mat Γ H E P t 0 T ∂whole law₂ ≤ ∫⁻ T, nameChance z ω enc mat Γ H E P t d T ∂whole law₂ := by
  rw [← shift_lintegral (single t d) z]
  refine lintegral_mono fun T => ?_
  unfold nameChance
  rw [← shift_mean_uni (single t d)]
  refine mean_mono _ fun u _ => ?_
  refine (run_coupled z mat Γ H E he hω (single t d) hd hl T u P _ _ (fun _ => ind_le_one _) fun r' r h => ind_mono ?_).trans_eq (by
    rw [one_mul, add_zero]; rfl)
  rintro ⟨x, hx, a, b, c, n⟩
  rcases h with ⟨e, e', nc, -⟩ | h
  · rw [e'] at a b c
    replace c : Unshown r.2.2.1 t := (unshown_mem _ _ t).1 c
    exact ⟨x, e ▸ hx, (tgt_mem _ z _ x).symm.trans a, b.trans ((add_zero _).trans (secret_single z T r.2.1 _ c d)), c, nc⟩
  · obtain ⟨S, hL⟩ := h.resolve_left n
    exact (hL (live_of_unshown S.opened c d)).elim
variable (ω enc)
/-- The chance of a hit on the tables. -/
def hitChance (T : Table p π) : ℝ≥0∞ :=
  mean (unif (Party p → Party p → Key)) fun u => mean (fixed T (hrun z ω enc mat Γ H E P u)) fun r =>
    mean (fixed T (r.1.elim (pure false) (hhit z r.2))) fun b => Common.ind (b = true)
theorem hitChance_le (T : Table p π) : hitChance z ω enc mat Γ H E P T ≤ ∑' t, nameChance z ω enc mat Γ H E P t 0 T := by
  unfold hitChance nameChance
  rw [← mean_tsum_swap]
  refine mean_mono _ fun u _ => ?_
  rw [← mean_tsum_swap]
  refine mean_mono _ fun ⟨o, s⟩ _ => ?_
  cases o with
  | none => exact (mean_pure false _).trans_le (by simp)
  | some x =>
    show mean (fixed T (hhit z s x)) _ ≤ _
    rw [fixed_evalT T (noDraw_hhit ..), mean_pure]
    by_cases hx : evalT T (hread z true s x) = evalT T (hread z false s x)
    · have : evalT T (hhit z s x) = false := by
        unfold hhit
        rw [evalT_bind_noDraw T (noDraw_hread ..), evalT_bind_noDraw T (noDraw_hread ..)]
        exact decide_eq_false fun h => h hx
      simp [this]
    · have hc : ¬ Clash s.2.2 := fun hc => hx (by rw [hread_clash z hc])
      obtain ⟨t, a, b, c⟩ := hit_split T z s x hc hx
      refine (ind_le_one _).trans (le_trans ?_ (ENNReal.le_tsum t))
      exact (ind_pos ⟨x, rfl, a, b.trans (add_zero _).symm, c, hc⟩).ge
theorem names_eq : Hide.names (hostH z ω enc mat Γ H E) P = (∫⁻ T, hitChance z ω enc mat Γ H E P T ∂whole law₂).toReal := by
  unfold Hide.names Hide.chance
  congr 1
  have a (q : PMF Bool) : q true = avg q fun b => Common.ind (b = true) := by
    have := map_apply_true q id
    rwa [PMF.map_id] at this
  rw [a, lazy_eq_integral]
  refine lintegral_congr fun T => ?_
  change mean (fixed T (hstart >>= fun s => P.serve ((hostH z ω enc mat Γ H E).answer false) s >>= fun r =>
    r.1.elim (pure false) (hhit z r.2))) _ = _
  simp only [hstart, hitChance, hrun, fixed_bind_of, fixed_sample', mean_bind]
  refine congrArg _ (funext fun u => ?_)
  exact mean_pure _ _

/-- No program names a point of the hidden set with a chance above one in 2 ^ 256. -/
theorem hidesKeys_of (hd : DriveSim) (hl : DealSim) : HidesKeys := fun p π z ω enc mat Γ H E he hω P => by
  rw [hideHost_eq, names_eq]
  have h := count_bound (whole law₂) 0 (nameChance z ω enc mat Γ H E P) (measurable_nameChance z ω enc mat Γ H E P) _
    (hitChance_le z ω enc mat Γ H E P) (nameChance_shift z mat Γ H E P hd hl he hω) (nameChance_sum z ω enc mat Γ H E P)
  have c : Fintype.card Key = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [c] at h
  have h' : ∫⁻ T, hitChance z ω enc mat Γ H E P T ∂whole law₂ ≤ 1 / 2 ^ 256 :=
    (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))).2 (by rw [mul_comm]; exact_mod_cast h)
  refine (ENNReal.toReal_mono (by simp) h').trans_eq ?_
  simp
end Gyre.Keyed.Typed.Lifted
