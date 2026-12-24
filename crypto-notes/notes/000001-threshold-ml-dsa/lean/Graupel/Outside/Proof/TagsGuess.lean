import Graupel.Outside.Proof.Tags
/-! # Under a random function a new tag is a guess -/
noncomputable section
namespace Graupel.Outside
open Common Classical Finset Function
open scoped ENNReal
variable {S : Type} (tag : Key → TagInput S → Key) (pair : Member → Party → Prop) (bad : Finset Member) (C : Finset Party)

abbrev Tagging (S : Type) := Prog (TagInput S) fun _ => Key
abbrev Guesses (S : Type) := List (TagInput S × Key)
abbrev Guessing (S : Type) := List (Member × S) × Guesses S × Tab G.Ans
variable (base : Member → Party → S → Key)
def value (e : Member) (i : Party) (s : S) : Tagging S Key := if Hid bad C e i then call (e, i, s) else pure (base e i s)
def values (e : Member) (s : S) : Tagging S (Party → Option Key) :=
  each 128 fun i => if pair e i then some <$> value bad C base e i s else pure none
/-- A test of an honest pair on a new string fails, and its tag joins the list of guesses. -/
def guessing : (c : (tagged tag pair).Use) → Guessing S → Tagging S (c.Ans × Guessing S)
  | .label z, u => (fun r => (r.1, u.1, u.2.1, r.2)) <$> sample (ro G.dist z u.2.2)
  | .vouch e s, u => (·, (e, s) :: u.1, u.2) <$> values pair bad C base e s
  | .test e i s w, u => if Hid bad C e i ∧ (e, s) ∉ u.1 then pure (False, u.1, ((e, i, s), w) :: u.2.1, u.2.2)
      else (fun v => (pair e i ∧ w = v, u)) <$> value bad C base e i s
/-- Whether a guess was right. -/
def check : Guesses S → Tagging S Bool
  | [] => pure false
  | x :: l => call x.1 >>= fun v => (fun b => decide (v = x.2) || b) <$> check l
def guessed (X : Prog (tagged tag pair).Use Vouchers.Use.Ans Unit) (T : Tab G.Ans) : Tagging S Bool :=
  X.serve (guessing tag pair bad C base) ([], [], T) >>= fun r => check r.2.2.1

/-! ## Whole tables -/
theorem fixed_check (f : TagInput S → Key) (l : Guesses S) : fixed f (check l) = .pure (decide (∃ x ∈ l, f x.1 = x.2)) := by
  induction l with
  | nil => simp [check, fixed, Prog.pure_eq]
  | cons x l ih =>
    show fixed f ((fun b => decide (f x.1 = x.2) || b) <$> check l) = _
    rw [fixed_map', ih, PMF.pure_map]; simp
theorem fixed_value (f : TagInput S → Key) (e i s) :
    fixed f (value bad C base e i s) = .pure (if Hid bad C e i then f (e, i, s) else base e i s) := by
  unfold value; split <;> rfl
theorem fixed_values (f : TagInput S → Key) (e s) : fixed f (values pair bad C base e s) =
    .pure fun i => if pair e i then some (if Hid bad C e i then f (e, i, s) else base e i s) else none := by
  refine fixed_each_pure _ _ _ fun i => ?_
  by_cases hp : pair e i
  · rw [if_pos hp, if_pos hp, fixed_map', fixed_value, PMF.pure_map]
  · rw [if_neg hp, if_neg hp]; rfl
theorem fixed_guessed (f : TagInput S → Key) (X : Prog (tagged tag pair).Use Vouchers.Use.Ans Unit) (T : Tab G.Ans) :
    mean (lawWith ((tagged tag pair).hostOf (valued tag pair fun e i s => if Hid bad C e i then f (e, i, s) else base e i s))
      X (([], []), T)) (fun y => ind (y.2.1.False bad C)) ≤
      mean (fixed f (guessed tag pair bad C base X T)) fun b => ind (b = true) := by
  rw [guessed, Prog.bind_eq, fixed_bind', fixed_serve, mean_bind]
  simp only [fixed_check, mean_pure, decide_eq_true_eq]
  refine couple_le (until_bad (Bad := fun u : Guessing S => ∃ x ∈ u.2.1, f x.1 = x.2)
    (Inv := fun (u : (tagged tag pair).Book × Tab G.Ans) (v : Guessing S) => u.1.1 = v.1 ∧ u.2 = v.2.2 ∧ ¬ u.1.False bad C) ?a ?b _
    (s := (([], []), T)) (t := ([], [], T)) (.inr ⟨rfl, rfl, by simp [Vouchers.Book.False]⟩)) (fun _ => ind_le_one _) ?d
  case a =>
    rintro c u ⟨x, h1, h2⟩ y hy
    cases c with
    | label z =>
      rw [guessing, fixed_map', PMF.mem_support_map_iff] at hy; obtain ⟨y, -, rfl⟩ := hy; exact ⟨x, h1, h2⟩
    | vouch e s =>
      rw [guessing, fixed_map', PMF.mem_support_map_iff] at hy; obtain ⟨y, -, rfl⟩ := hy; exact ⟨x, h1, h2⟩
    | test e i s w =>
      rw [guessing] at hy
      split at hy
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy; exact ⟨x, List.mem_cons_of_mem _ h1, h2⟩
      · rw [fixed_map', PMF.mem_support_map_iff] at hy; obtain ⟨y, -, rfl⟩ := hy; exact ⟨x, h1, h2⟩
  case b =>
    rintro c ⟨⟨b, b'⟩, T⟩ ⟨_, l, _⟩ ⟨rfl, rfl, h⟩ _
    cases c with
    | label z =>
      rw [host_label, guessing, fixed_map']
      refine couple_congr rfl (congrArg _ (PMF.bind_pure _)) (coupled_maps _ _ _ fun r _ => .inr ⟨rfl, rfl, rfl, h⟩)
    | vouch e s =>
      rw [host_vouch, guessing, fixed_map', fixed_values, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, rfl, rfl, fun ⟨x, h1, h2, h3, h4⟩ => h ⟨x, h1, h2, h3, fun m => h4 (List.mem_cons_of_mem _ m)⟩⟩)
    | test e i s w =>
      rw [host_test, guessing]
      by_cases hn : Hid bad C e i ∧ (e, s) ∉ b
      · rw [if_pos hn, fixed_pure']
        refine Coupled.pure ?_
        by_cases hw : w = f (e, i, s)
        · exact .inl ⟨_, List.mem_cons_self .., hw.symm⟩
        · have e : ¬ (pair e i ∧ w = if Hid bad C e i then f (e, i, s) else base e i s) := fun k => hw (by simpa only [if_pos hn.1] using k.2)
          refine .inr ⟨propext (iff_of_false e id), ?_⟩
          simp only [Vouchers.Book.note, if_neg e]
          exact ⟨trivial, trivial, h⟩
      · rw [if_neg hn, fixed_map', fixed_value, PMF.pure_map]
        refine Coupled.pure (.inr ⟨rfl, ?_⟩)
        generalize (pair e i ∧ w = if Hid bad C e i then f (e, i, s) else base e i s) = ok
        simp only [Vouchers.Book.note]
        split
        · refine ⟨rfl, trivial, fun ⟨x, h1, h2, h3, h4⟩ => ?_⟩
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact hn ⟨⟨h2, h3⟩, h4⟩
          · exact h ⟨x, h1, h2, h3, h4⟩
        · exact ⟨rfl, trivial, h⟩
  case d =>
    rintro y y' (e | ⟨-, -, -, e⟩)
    · rw [ind_pos e]; exact ind_le_one _
    · rw [ind_neg e]; exact zero_le

/-! ## Tables drawn as they are read -/
/-- The chance that the value at a point is w, given the table's entry. -/
def odd (o : Option Key) (w : Key) : ℝ≥0∞ := o.elim (2 ^ 256 : ℝ≥0∞)⁻¹ fun v => ind (v = w)
def odds' (l : Guesses S) (T : Tab fun _ : TagInput S => Key) : ℝ≥0∞ := (l.map fun x => odd (T x.1) x.2).sum
abbrev rf (S : Type) := ro (V := fun _ : TagInput S => Key) fun _ => unif Key
theorem rf_odd (z p : TagInput S) (w : Key) (T) : mean (rf S z T) (fun r => odd (r.2 p) w) = odd (T p) w := by
  by_cases e : p = z
  · subst e
    cases h : T p with
    | some v => rw [rf, ro_some _ h, mean_pure, ← h]
    | none =>
      rw [mean_congr _ (g' := fun r => ind (r.1 = w)) fun r hr => by rw [ro_at hr]; rfl, rf, ro_none _ h, mean_map]
      exact key_chance w
  · rw [mean_congr _ (g' := fun _ => odd (T p) w) fun r hr => by rw [ro_off hr e], mean_const]
theorem rf_odds (z : TagInput S) (l : Guesses S) (T) : mean (rf S z T) (fun r => odds' l r.2) = odds' l T := by
  induction l with
  | nil => exact mean_const _ _
  | cons x l ih => simp only [odds', List.map_cons, List.sum_cons] at ih ⊢; rw [mean_add, ih, rf_odd]
theorem run_odds {α : Type} (p : Tagging S α) (l : Guesses S) (T) : mean (lawWith (rf S) p T) (fun r => odds' l r.2) ≤ odds' l T :=
  mean_lawWith_le_potential (Ψ := odds' l) (fun z T => (rf_odds z l T).le) p T
theorem check_le (l : Guesses S) (T) : mean (lawWith (rf S) (check l) T) (fun r => ind (r.1 = true)) ≤ odds' l T := by
  induction l generalizing T with
  | nil => simp [check]
  | cons x l ih =>
    rw [check, mean_lawWith_call_seq, ← rf_odds x.1]
    refine mean_mono _ fun r hr => ?_
    rw [mean_lawWith_map]
    refine le_trans (mean_mono _ fun y _ => ?_) ((mean_add_const _ (fun y => ind (y.1 = true)) (ind (r.1 = x.2))).trans_le ?_)
    · exact le_trans (ind_mono fun h => by simpa [or_comm] using h) (ind_or_le (y.1 = true) (r.1 = x.2))
    · simp only [odds', List.map_cons, List.sum_cons]
      rw [add_comm, ro_at hr]
      exact add_le_add le_rfl (ih r.2)
/-- The table holds values on strings with vouchers alone. -/
def Tagged (b : List (Member × S)) (T : Tab fun _ : TagInput S => Key) : Prop := ∀ z, T z ≠ none → (z.1, z.2.2) ∈ b
theorem value_vouched {b e s} (h : (e, s) ∈ b) (i T) (hT : Tagged b T) :
    ∀ r ∈ (lawWith (rf S) (value bad C base e i s) T).support, Tagged b r.2 := fun r hr => by
  unfold value at hr
  split at hr
  · rw [lawWith_call] at hr
    intro z hz
    by_cases e : z = (e, i, s)
    · subst e; exact h
    · rw [ro_off hr e] at hz; exact hT z hz
  · rw [mem_lawWith_pure] at hr; exact hr ▸ hT
theorem guessed_le (X : Prog (tagged tag pair).Use Vouchers.Use.Ans Unit) (T : Tab G.Ans) {t : ℕ}
    (ht : Law.Calls Vouchers.Use.isTest X t) :
    mean (lazy (fun _ => unif Key) (guessed tag pair bad C base X T) fun _ => none) (fun b => ind (b = true)) ≤
      t * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [lazy_eq_lawWith, mean_map, guessed]
  refine (mean_lawWith_seq (rf S) _ _ _ _).trans_le (le_trans (mean_mono _ fun r _ => check_le r.1.2.2.1 r.2) ?_)
  refine (mean_lawWith_serve (rf S) (guessing tag pair bad C base) X _ _ fun r => odds' r.1.2.2.1 r.2).trans_le ?_
  refine (mean_lawWith_le_calls (Ψ := fun u : Guessing S × Tab fun _ : TagInput S => Key => odds' u.1.2.1 u.2)
    (δ := (2 ^ 256 : ℝ≥0∞)⁻¹) (c := fun _ => false) (Inv := fun _ u => Tagged u.1.1 u.2) ?a ?b ht (Prog.Calls.none _ 0).law
    fun z hz => absurd rfl hz).trans (by simp [odds'])
  case a =>
    rintro c ⟨u, T⟩ _ _ h y hy
    rw [under, PMF.mem_support_map_iff] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    cases c with
    | label z =>
      rw [guessing, mem_lawWith_map] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      rw [mem_lawWith_sample] at hy
      exact hy.2 ▸ h
    | vouch e s =>
      rw [guessing, mem_lawWith_map] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      refine lawWith_each_inv _ _ (Inv := Tagged ((e, s) :: u.1)) (fun i T hT r hr => ?_) T
        (fun z hz => List.mem_cons_of_mem _ (h z hz)) y hy
      split at hr
      · rw [mem_lawWith_map] at hr
        obtain ⟨r, hr, rfl⟩ := hr
        exact value_vouched bad C base (List.mem_cons_self ..) i T hT r hr
      · rw [mem_lawWith_pure] at hr; exact hr ▸ hT
    | test e i s w =>
      rw [guessing] at hy
      split at hy
      · rw [mem_lawWith_pure] at hy; subst hy; exact h
      · rename_i hn
        rw [mem_lawWith_map] at hy
        obtain ⟨y, hy, rfl⟩ := hy
        by_cases hh : Hid bad C e i
        · exact value_vouched bad C base (not_not.1 fun m => hn ⟨hh, m⟩) i T h y hy
        · rw [value, if_neg hh, mem_lawWith_pure] at hy; exact hy ▸ h
  case b =>
    rintro c ⟨u, T⟩ _ _ h
    rw [under, mean_map]
    cases c with
    | label z => rw [guessing, mean_lawWith_map]; exact (run_odds _ _ _).trans le_self_add
    | vouch e s => rw [guessing, mean_lawWith_map]; exact (run_odds _ u.2.1 T).trans le_self_add
    | test e i s w =>
      rw [guessing]
      split
      · rename_i hn
        have e : T (e, i, s) = none := not_not.1 fun m => hn.2 (h _ m)
        rw [mean_lawWith_pure]
        simp [odds', odd, e, Vouchers.Use.isTest, add_comm]
      · rw [mean_lawWith_map]; exact (run_odds _ u.2.1 T).trans le_self_add
theorem ideal_le (X : (tagged tag pair).Forger) {t : ℕ} (ht : ∀ x, Law.Calls Vouchers.Use.isTest (X x) t) :
    (tagPrf tag false).chance (fun _ => toTagPrf bad C tag pair X) ≤ t / 2 ^ 256 := by
  have e : ((t : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹).toReal = t / 2 ^ 256 := by simp [div_eq_mul_inv]
  rw [chance_ideal, ← e]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) ?_
  let c (r K : Pairs Key) (h h' : Pairs Digest) : Tagging S Bool := guessed tag pair bad C (fun e i s => tag (K e i) (e, i, s))
    (X ((tagged tag pair).shown (· ∈ bad) (· ∈ C) (withEntries pair bad C h' (dealt (Open pair bad C) r K h))))
    (tab (Open pair bad C) r K (Open pair bad C) h)
  refine (lazy_le_of_fixed _ _ (.draw (unif _) fun r => .draw (unif _) fun K => .draw (unif _) fun h => .draw (unif _) fun h' =>
    c r K h h') _ (fun b => ind (b = true)) fun f => ?_).trans ?_
  · rw [fixed_toTagPrf]
    simp only [fixed, mean_bind]
    exact mean_mono _ fun r _ => mean_mono _ fun K _ => mean_mono _ fun h _ => mean_mono _ fun h' _ =>
      fixed_guessed tag pair bad C _ f _ _
  · simp only [lazy, mean_bind]
    exact mean_le _ fun r _ => mean_le _ fun K _ => mean_le _ fun h _ => mean_le _ fun h' _ => guessed_le tag pair bad C _ _ _ (ht _)
theorem tags : Tags := fun _ tag pair bad C X q t h => by
  have h1 := to_real tag pair bad C X fun x => (h x).1
  have h2 := ideal_le tag pair bad C X fun x => (h x).2
  have h3 := le_abs_self ((tagPrf tag true).chance (fun _ => toTagPrf bad C tag pair X) -
    (tagPrf tag false).chance fun _ => toTagPrf bad C tag pair X)
  unfold advantage
  linarith
end Graupel.Outside
