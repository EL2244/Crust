import Graupel.Outside.Proof.TagsDeal
/-! # A false tag needs a hidden string, a break of the PRF or a guess -/
noncomputable section
namespace Graupel.Outside
open Common Classical Finset Function
open scoped ENNReal
variable {S : Type} (tag : Key → TagInput S → Key) (pair : Member → Party → Prop) (bad : Finset Member) (C : Finset Party)

theorem key_chance (k : Key) : mean (unif Key) (fun a => ind (a = k)) = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have keys : Fintype.card Key = 256 ^ 32 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [mean_ind_eq, unif_apply, keys]; norm_num
theorem host_label (val) (z : G) (b T) : (tagged tag pair).hostOf (valued tag pair val) (.label z) (b, T) =
    (ro G.dist z T).map fun r => (r.1, b, r.2) := Vouchers.hostOf_label _ rfl _ _
theorem host_vouch (val) (e s b T) : (tagged tag pair).hostOf (valued tag pair val) (.vouch e s) (b, T) =
    .pure (fun i => if pair e i then some (val e i s) else none, ((e, s) :: b.1, b.2), T) := Vouchers.hostOf_pure _ rfl _ _
theorem host_test (val) (e i s w b T) : (tagged tag pair).hostOf (valued tag pair val) (.test e i s w) (b, T) =
    .pure (pair e i ∧ w = val e i s, b.note (.test e i s w) (pair e i ∧ w = val e i s), T) := Vouchers.hostOf_pure _ rfl _ _

/-! ## Hidden strings -/
def G.place : G → Key × Member × Party | .key s e i | .entry s e i => (s, e, i)
/-- The point reads the string of an honest pair. -/
def Secret (a : Pairs Key) (z : G) : Prop :=
  pair z.place.2.1 z.place.2.2 ∧ Hid bad C z.place.2.1 z.place.2.2 ∧ a z.place.2.1 z.place.2.2 = z.place.1
def Read (a : Pairs Key) (T : Tab G.Ans) : Prop := ∃ z, Secret pair bad C a z ∧ T z ≠ none
theorem until_read (X : (tagged tag pair).Forger) (val) (d : Records) (r K : Pairs Key) (h : Pairs Digest) :
    mean (run tag pair bad C X val d (tab pair r K pair h)) (fun y => ind (y.2.1.False bad C)) ≤
      mean (run tag pair bad C X val d (tab (Open pair bad C) r K (Open pair bad C) h)) (fun y => ind (y.2.1.False bad C)) +
      mean (run tag pair bad C X val d (tab (Open pair bad C) r K (Open pair bad C) h)) fun y => ind (Read pair bad C r y.2.2) := by
  rw [← mean_add]
  refine couple_le (until_bad (Bad := fun u : (tagged tag pair).Book × Tab G.Ans => Read pair bad C r u.2)
    (Inv := fun u v : (tagged tag pair).Book × Tab G.Ans => u.1 = v.1 ∧ ∀ z, ¬ Secret pair bad C r z → u.2 z = v.2 z) ?a ?b _
    (s := (([], []), tab pair r K pair h)) (t := (([], []), tab (Open pair bad C) r K (Open pair bad C) h)) (.inr ⟨rfl, ?c⟩)) (fun _ => ind_le_one _) ?d
  case a =>
    rintro c ⟨b, T⟩ ⟨z, h1, h2⟩ y hy
    cases c with
    | label x =>
      rw [host_label, PMF.mem_support_map_iff] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      refine ⟨z, h1, ?_⟩
      rw [(mem_ro _ hy).1]
      by_cases e : z = x
      · subst e; simp
      · rwa [update_of_ne e]
    | vouch => rw [host_vouch, PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨z, h1, h2⟩
    | test => rw [host_test, PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨z, h1, h2⟩
  case b =>
    rintro c ⟨b, T⟩ ⟨b', T'⟩ ⟨e1, e2⟩ _
    obtain rfl : b = b' := e1
    cases c with
    | label x =>
      rw [host_label, host_label]
      by_cases hx : Secret pair bad C r x
      · refine Coupled.of_forall _ fun y hy _ => .inl ⟨x, hx, ?_⟩
        rw [PMF.mem_support_map_iff] at hy
        obtain ⟨y, hy, rfl⟩ := hy
        rw [(mem_ro _ hy).1]; simp
      · have e : T x = T' x := e2 x hx
        cases hT : T x with
        | some v =>
          rw [ro_some _ hT, ro_some _ (e ▸ hT), PMF.pure_map, PMF.pure_map]
          exact Coupled.pure (.inr ⟨rfl, rfl, e2⟩)
        | none =>
          rw [ro_none _ hT, ro_none _ (e ▸ hT), PMF.map_comp, PMF.map_comp]
          refine coupled_maps _ _ _ fun v _ => .inr ⟨rfl, rfl, fun z hz => ?_⟩
          show update T x (some v) z = update T' x (some v) z
          by_cases ez : z = x
          · subst ez; simp
          · rw [update_of_ne ez, update_of_ne ez]; exact e2 z hz
    | vouch => rw [host_vouch, host_vouch]; exact Coupled.pure (.inr ⟨rfl, rfl, e2⟩)
    | test => rw [host_test, host_test]; exact Coupled.pure (.inr ⟨rfl, rfl, e2⟩)
  case c =>
    intro z hz
    cases z <;> rename_i s e i <;> simp only [tab] <;> congr 1 <;> refine propext (and_congr_left fun es => ?_) <;>
      exact ⟨fun hp => ⟨hp, fun hh => hz ⟨hp, hh, es.symm⟩⟩, And.left⟩
  case d =>
    rintro y y' (e | ⟨-, e, -⟩)
    · rw [ind_pos e]; exact (ind_le_one _).trans le_add_self
    · rw [e]; exact le_self_add
theorem read_le (X : (tagged tag pair).Forger) (val) (d : Records) (T : Tab G.Ans) {q : ℕ}
    (hT : ∀ z, Hid bad C z.place.2.1 z.place.2.2 → T z = none) (hq : ∀ x, Law.Calls Vouchers.Use.isLabel (X x) q) :
    mean (unif (Pairs Key)) (fun a => mean (run tag pair bad C X val d T) fun y => ind (Read pair bad C a y.2.2)) ≤
      q * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [mean_comm]
  generalize hΨ : (fun T : Tab G.Ans => mean (unif (Pairs Key)) fun a => ind (Read pair bad C a T)) = Ψ
  refine le_trans (le_of_eq (congrArg _ (funext fun y => congrFun hΨ y.2.2))) ?_
  refine (mean_lawWith_le_calls (Ψ := fun u : (tagged tag pair).Book × Tab G.Ans => Ψ u.2) (δ := (2 ^ 256 : ℝ≥0∞)⁻¹) (c := fun _ => false)
    (Inv := fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial) ?_ (hq _) (Prog.Calls.none _ 0).law trivial).trans ?_
  · rintro c ⟨b, T⟩ _ _ _
    subst hΨ
    cases c with
    | label x =>
      rw [host_label, mean_map]
      refine mean_le _ fun y hy => ?_
      simp only [Vouchers.Use.isLabel, Bool.toNat_true, Nat.cast_one, one_mul]
      rw [← key_chance x.place.1, ← mean_pair x.place.2.1 x.place.2.2 fun a : Key => ind (a = x.place.1), ← mean_add]
      refine mean_mono _ fun a _ => le_trans (ind_mono fun ⟨z, h1, h2⟩ => ?_) (ind_or_le _ _)
      by_cases e : z = x
      · subst e; exact .inr h1.2.2
      · rw [(mem_ro _ hy).1, update_of_ne e] at h2; exact .inl ⟨z, h1, h2⟩
    | vouch => rw [host_vouch, mean_pure]; exact le_self_add
    | test => rw [host_test, mean_pure]; exact le_self_add
  · subst hΨ
    dsimp only
    rw [show (fun a => ind (Read pair bad C a T)) = fun _ => 0 from funext fun a => ind_neg fun ⟨z, h1, h2⟩ => h2 (hT z h1.2.1)]
    simp
theorem mix_pos {Y : Type} {P} (a b : Pairs Y) {e i} (h : P e i) : mix P a b e i = a e i := if_pos h
theorem mix_neg {Y : Type} {P} (a b : Pairs Y) {e i} (h : ¬ P e i) : mix P a b e i = b e i := if_neg h
theorem shown_congr {d d' : Records} (h0 : d.1 = d'.1) (h1 : ∀ e ∈ bad, d.2.1 e = d'.2.1 e) (h2 : ∀ i ∈ C, d.2.2 i = d'.2.2 i) :
    (tagged tag pair).shown (· ∈ bad) (· ∈ C) d = (tagged tag pair).shown (· ∈ bad) (· ∈ C) d' := by
  refine Prod.ext h0 (Prod.ext (funext fun e => ?_) (funext fun i => ?_))
  · by_cases he : e ∈ bad
    · simp only [Vouchers.shown, if_pos he, h1 e he]
    · simp only [Vouchers.shown, if_neg he]
  · by_cases hi : i ∈ C
    · simp only [Vouchers.shown, if_pos hi, h2 i hi]
    · simp only [Vouchers.shown, if_neg hi]
theorem shown_mix (a b K : Pairs Key) (h : Pairs Digest) :
    (tagged tag pair).shown (· ∈ bad) (· ∈ C) (dealt pair (mix (Hid bad C) a b) K h) =
      (tagged tag pair).shown (· ∈ bad) (· ∈ C) (dealt pair b K h) := by
  refine shown_congr tag pair bad C rfl (fun e he => funext fun i => ?_) fun i hi => funext fun e => ?_
  · simp only [dealt, mix_neg (P := Hid bad C) a b (e := e) (i := i) fun h => h.1 he]
  · simp only [dealt, mix_neg (P := Hid bad C) a b (e := e) (i := i) fun h => h.2 hi]
theorem tab_mix (a b a' K : Pairs Key) (h' h : Pairs Digest) :
    tab (Open pair bad C) (mix (Hid bad C) a b) (mix (Hid bad C) a' K) (Open pair bad C) (mix (Hid bad C) h' h) =
      tab (Open pair bad C) b K (Open pair bad C) h := by
  funext z
  cases z <;> rename_i s e i <;> by_cases hh : Hid bad C e i
  · exact (if_neg fun h => h.1.2 hh).trans (if_neg fun h => h.1.2 hh).symm
  · simp only [tab, mix_neg (P := Hid bad C) _ _ hh]; congr
  · exact (if_neg fun h => h.1.2 hh).trans (if_neg fun h => h.1.2 hh).symm
  · simp only [tab, mix_neg (P := Hid bad C) _ _ hh]; congr
theorem mix_self {Y : Type} (P) (a : Pairs Y) : mix P a a = a := by funext e i; simp [mix]
/-- The game in which the keys and entries of honest pairs do not stand in the table. -/
def apart (X : (tagged tag pair).Forger) (r K : Pairs Key) (h : Pairs Digest) :=
  run tag pair bad C X (fun e i s => tag (K e i) (e, i, s)) (dealt pair r K h) (tab (Open pair bad C) r K (Open pair bad C) h)
theorem reads_le (X : (tagged tag pair).Forger) {q : ℕ} (hq : ∀ x, Law.Calls Vouchers.Use.isLabel (X x) q) (K h) :
    mean (unif (Pairs Key)) (fun r => mean (apart tag pair bad C X r K h) fun y => ind (Read pair bad C r y.2.2)) ≤
      q * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← mean_mix (Hid bad C), mean_comm]
  refine mean_le _ fun b _ => le_trans (le_of_eq (congrArg _ (funext fun a => ?_))) (read_le tag pair bad C X
    (fun e i s => tag (K e i) (e, i, s)) (dealt pair b K h) (tab (Open pair bad C) b K (Open pair bad C) h) (fun z hz => ?_) hq)
  · have e := tab_mix pair bad C a b K K h h
    rw [mix_self, mix_self] at e
    unfold apart run
    rw [shown_mix, e]
    refine congrArg _ (funext fun y => ind_congr (exists_congr fun z => and_congr_left fun _ =>
      and_congr_right fun _ => and_congr_right fun hh => ?_))
    rw [mix_pos (P := Hid bad C) _ _ hh]
  · cases z <;> exact if_neg fun h => h.1.2 hz
theorem real_eq (X : (tagged tag pair).Forger) :
    (mean (unif (Pairs Key)) fun K' => mean (fixed (fun c => tag (K' c.1 c.2.1) c) (toTagPrf bad C tag pair X)) fun b => ind (b = true)) =
      mean (unif (Pairs Key)) fun r => mean (unif (Pairs Key)) fun K => mean (unif (Pairs Digest)) fun h =>
        mean (apart tag pair bad C X r K h) fun y => ind (y.2.1.False bad C) := by
  simp only [fixed_toTagPrf]
  rw [mean_comm]
  refine congrArg _ (funext fun r => Eq.trans (congrArg _ (funext fun K' => congrArg _ (funext fun K => ?_))) (mean_mix (Hid bad C) _))
  rw [mean_comm]
  refine Eq.trans (congrArg _ (funext fun h' => congrArg _ (funext fun h => ?_))) (mean_mix (Hid bad C) _)
  have e := tab_mix pair bad C r r K' K h' h
  rw [mix_self] at e
  have es : (tagged tag pair).shown (· ∈ bad) (· ∈ C) (withEntries pair bad C h' (dealt (Open pair bad C) r K h)) =
      (tagged tag pair).shown (· ∈ bad) (· ∈ C) (dealt pair r (mix (Hid bad C) K' K) (mix (Hid bad C) h' h)) := by
    have k (e i) (hh : ¬ Hid bad C e i) : mix (Open pair bad C) K 0 e i = mix pair (mix (Hid bad C) K' K) 0 e i := by
      by_cases hp : pair e i
      · rw [mix_pos (P := Open pair bad C) _ _ ⟨hp, hh⟩, mix_pos _ _ hp, mix_neg (P := Hid bad C) _ _ hh]
      · rw [mix_neg (P := Open pair bad C) _ _ fun h => hp h.1, mix_neg _ _ hp]
    refine shown_congr tag pair bad C (funext fun e => funext fun i => ?_) (fun e he => funext fun i => ?_) fun i hi => funext fun e => ?_
    · simp only [withEntries, dealt]
      by_cases hp : pair e i
      · rw [mix_pos _ _ hp]
        by_cases hh : Hid bad C e i
        · rw [if_pos ⟨hp, hh⟩, mix_pos (P := Hid bad C) _ _ hh]
        · rw [if_neg fun h => hh h.2, mix_pos (P := Open pair bad C) _ _ ⟨hp, hh⟩, mix_neg (P := Hid bad C) _ _ hh]
      · rw [if_neg fun h => hp h.1, mix_neg (P := Open pair bad C) _ _ fun h => hp h.1, mix_neg _ _ hp]
    · simp only [withEntries, dealt, k e i fun h => h.1 he]
    · simp only [withEntries, dealt, k e i fun h => h.2 hi]
  unfold apart run
  rw [es, e, valued_congr tag pair (val' := fun e i s => tag (mix (Hid bad C) K' K e i) (e, i, s)) fun e i s _ => ?_]
  by_cases hh : Hid bad C e i
  · rw [if_pos hh, mix_pos (P := Hid bad C) _ _ hh]
  · rw [if_neg hh, mix_neg (P := Hid bad C) _ _ hh]
theorem to_real (X : (tagged tag pair).Forger) {q : ℕ} (hq : ∀ x, Law.Calls Vouchers.Use.isLabel (X x) q) :
    (tagged tag pair).forged bad C X ≤ (tagPrf tag true).chance (fun _ => toTagPrf bad C tag pair X) + q / 2 ^ 256 := by
  rw [tagged_eq, chance_real, real_eq]
  have e : ((q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹).toReal = q / 2 ^ 256 := by simp [div_eq_mul_inv]
  rw [← e]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)
    (ENNReal.mul_ne_top (by simp) (by simp)) ?_
  refine le_trans (mean_mono _ fun r _ => mean_mono _ fun K _ => mean_mono _ fun h _ => until_read tag pair bad C X _ _ r K h) ?_
  simp only [mean_add]
  refine add_le_add le_rfl ?_
  rw [mean_comm]
  refine mean_le _ fun K _ => ?_
  rw [mean_comm]
  exact mean_le _ fun h _ => reads_le tag pair bad C X hq K h
end Graupel.Outside
