import MoulinHelped.Live.Proof.Commit
import MoulinHelped.Live.Proof.Keygen.Cap
open MoulinMajority
open Common.Hop Moulin.Sampler MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.Check (factor factor_pow)
open Common.Hop (eval eval_bind fixed_eval fixed_bind)
open scoped ENNReal
variable {G : Setup} {g : Oracles}

theorem mean_prod_each {α : Type} : ∀ (n : ℕ) (p : Fin n → PMF α) (f : Fin n → α → ℝ≥0∞),
    mean (each n p) (fun v => ∏ i, f i (v i)) = ∏ i, mean (p i) (f i)
  | 0, p, f => by simp [each]
  | n + 1, p, f => by
    simp only [each, mean_bind', mean_pure', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul, mean_prod_each n]
    simp only [mul_comm (f 0 _), mean_mul]
    exact mul_comm _ _
theorem sW_sq : sW ^ 2 ≤ 1.567e22 ∧ 3 ≤ sW := by
  have e : ((weights 13 0).map fun k : ℕ => (k : ℝ) ^ 2).sum = ((((weights 13 0).map (· ^ 2)).sum : ℕ) : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]; simp [Function.comp_def]
  have v : ((weights 13 0).map (· ^ 2)).sum = 89921971422221299353 := by decide +kernel
  have sq : sW ^ 2 = 13.2 ^ 2 * 89921971422221299353 := by
    rw [sW, spread, e, v, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have pos : 0 ≤ sW := by rw [sW, spread]; positivity
  exact ⟨by rw [sq]; norm_num, by nlinarith⟩
theorem gauss_moment (l : ℝ) : mean (gauss sW) (fun z => .ofReal (Real.exp (l * z))) ≤ .ofReal (1.000001 * Real.exp (sW ^ 2 * l ^ 2 / 2)) := by
  have hs : 0 < sW := by linarith [sW_sq.2]
  have t0 := Gauss.theta_pos hs 0
  have key (z : ℤ) : gauss sW 0 z * .ofReal (Real.exp (l * z)) =
      .ofReal (Real.exp (sW ^ 2 * l ^ 2 / 2) / Gauss.theta sW 0 * Gauss.rho sW ((z : ℝ) - sW ^ 2 * l)) := by
    rw [Gauss.gauss_apply hs.ne', ← ENNReal.ofReal_mul (div_nonneg (Gauss.rho_pos _ _).le t0.le)]
    congr 1
    unfold Gauss.rho
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, mul_comm (Real.exp _), ← Real.exp_add]
    congr 2
    field_simp
    ring
  unfold mean
  simp_rw [key]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (div_nonneg (Real.exp_pos _).le t0.le) (Gauss.rho_pos _ _).le)
    ((Gauss.summable_rho hs _).mul_left _), tsum_mul_left]
  apply ENNReal.ofReal_le_ofReal
  have d : Gauss.delta 3 ≤ 1 / 10 ^ 7 := Gauss.delta_three_le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
    (show (-(255.2 : ℝ)) ≤ -(24 : ℕ) by norm_num)).trans (by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num))
  have up := (Gauss.theta_mem three_pos sW_sq.2 (sW ^ 2 * l)).2
  have low := (Gauss.theta_mem three_pos sW_sq.2 0).1
  have hc : 0 < sW * √(2 * Real.pi) := by positivity
  rw [show (∑' z : ℤ, Gauss.rho sW ((z : ℝ) - sW ^ 2 * l)) = Gauss.theta sW (sW ^ 2 * l) from rfl, div_mul_eq_mul_div, mul_div_assoc,
    mul_comm]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ t0).2 ?_) (Real.exp_pos _).le
  nlinarith
theorem built_moment (l : ℝ) (k : Fin 1301) : mean builtWide (fun u => .ofReal (Real.exp (l * u k))) ≤
    factor * .ofReal (1.000001 * Real.exp (sW ^ 2 * l ^ 2 / 2)) := by
  refine (built_le _).trans (mul_le_mul_right ?_ _)
  show mean (each 1301 fun _ => gauss sW) _ ≤ _
  rw [mean_each_update _ k]
  simp only [update_self, mean_const]
  exact gauss_moment l
theorem card_roster (hG : G.Ok) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (point_injOn hG ρ)
  simpa using this
theorem side_le (H : Finset (Party G)) (hH : #H ≤ 128) (k : Fin 1301) {l : ℝ} (hl : l ^ 2 = 4e-12 ^ 2) :
    mean (each G.n fun _ => builtWide) (fun u => .ofReal (Real.exp (l * ∑ j ∈ H, (u j k : ℝ) - 32))) ≤ 1 / 2 ^ 23 := by
  set M : ℝ≥0∞ := factor * .ofReal (1.000001 * Real.exp (sW ^ 2 * l ^ 2 / 2))
  have f1 : 1 ≤ factor := by rw [← pow_one factor, factor_pow]; exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  have M1 : 1 ≤ M := one_le_mul f1 (ENNReal.one_le_ofReal.2 (by nlinarith [Real.one_le_exp (show 0 ≤ sW ^ 2 * l ^ 2 / 2 by positivity)]))
  have e (u : Party G → Fin 1301 → ℤ) : ENNReal.ofReal (Real.exp (l * ∑ j ∈ H, (u j k : ℝ) - 32)) =
      .ofReal (Real.exp (-32)) * ∏ j, if j ∈ H then ENNReal.ofReal (Real.exp (l * u j k)) else 1 := by
    rw [prod_ite_mem, univ_inter, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_sum]
    congr 2; ring
  simp only [e, mean_mul]
  rw [mean_prod_each G.n (fun _ => builtWide) fun j u => if j ∈ H then ENNReal.ofReal (Real.exp (l * u k)) else 1]
  have p : ∏ j : Party G, mean builtWide (fun u => if j ∈ H then ENNReal.ofReal (Real.exp (l * u k)) else 1) ≤ M ^ 128 := by
    refine (prod_le_prod' (g := fun j => if j ∈ H then M else 1) fun j _ => ?_).trans ?_
    · split_ifs
      exacts [built_moment l k, (mean_const ..).le]
    · rw [prod_ite_mem, univ_inter, prod_const]; exact pow_le_pow_right₀ M1 hH
  refine (mul_le_mul_right p _).trans ?_
  rw [mul_pow, factor_pow, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (show 0 ≤ ratio 128 from (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, show (1 / 2 ^ 23 : ℝ≥0∞) = .ofReal (1 / 2 ^ 23) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : (1.000001 : ℝ) ≤ Real.exp 1e-6 := by linarith [Real.add_one_le_exp (1e-6 : ℝ)]
  have b : (2 : ℝ) ^ (-89.29 : ℝ) ≤ 1e-6 := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (show (-89.29 : ℝ) ≤ -(20 : ℕ) by norm_num)).trans (by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num)
  calc _ ≤ Real.exp (-32) * (Real.exp (128 * 1e-6) * (Real.exp 1e-6 * Real.exp (1.567e22 * 4e-12 ^ 2 / 2)) ^ 128) := by
        rw [hl]
        gcongr
        · unfold ratio; gcongr; push_cast; gcongr
        · exact sW_sq.1
    _ = Real.exp (-32 + (128 * 1e-6 + 128 * (1e-6 + 1.567e22 * 4e-12 ^ 2 / 2))) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; norm_num
    _ ≤ Real.exp (-(23 * Real.log 2)) := Real.exp_le_exp.2 (by linarith [Real.log_two_lt_d9])
    _ = _ := by rw [Real.exp_neg, show (23 : ℝ) = (23 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
variable (ρ : ℕ)
def wrapChance (K : Party G → Option Vals) : ℝ≥0∞ := mean (each G.n fun _ => builtWide) fun u =>
  ind (¬ WideOk (∑ j ∈ G.members ρ \ G.corrupt, (K j).getD (wideVals (u j))))
theorem fresh_wrap (hG : G.Ok) : wrapChance (G := G) ρ (fun _ => none) ≤ 1 / 2 ^ 11 := by
  set H := G.members ρ \ G.corrupt
  have hH : #H ≤ 128 := (card_le_card sdiff_subset).trans (card_roster hG ρ)
  let F (l : ℝ) (k : Fin 1301) (u : Party G → Fin 1301 → ℤ) : ℝ≥0∞ := .ofReal (Real.exp (l * ∑ j ∈ H, (u j k : ℝ) - 32))
  refine (mean_mono _ (g' := fun u => ∑ k, (F 4e-12 k u + F (-4e-12) k u)) fun u _ => ?_).trans ?_
  · unfold ind
    split_ifs with h
    · exact zero_le
    obtain ⟨k, hk⟩ : ∃ k : Fin 1301, 8 * 10 ^ 12 < |∑ j ∈ H, u j k| := by
      by_contra n
      refine h ⟨fun k => ∑ j ∈ H, nth (u j) k, fun k hk => ⟨?_, by simp [wideVals, Finset.sum_apply, H]⟩⟩
      simpa [nth, hk] using not_lt.1 fun e => n ⟨⟨k, hk⟩, e⟩
    refine le_trans ?_ (single_le_sum (f := fun k => F 4e-12 k u + F (-4e-12) k u) (fun _ _ => zero_le) (mem_univ k))
    have c : (8 * 10 ^ 12 : ℝ) < |∑ j ∈ H, (u j k : ℝ)| := by exact_mod_cast hk
    rcases lt_abs.1 c with c | c
    · exact le_add_right (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by linarith)))
    · exact le_add_left (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by linarith)))
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ (1 / 2 ^ 23 + 1 / 2 ^ 23) fun k _ => ?_).trans ?_
  · rw [mean_add]; exact add_le_add (side_le H hH k rfl) (side_le H hH k (by norm_num))
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.add_div, ← mul_div_assoc, ENNReal.div_le_iff (by simp) (by simp),
      show (2 : ℝ≥0∞) ^ 23 = 2 ^ 11 * 2 ^ 12 by norm_num, ← mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp)]
    norm_num
theorem chance_draw {K : Party G → Option Vals} {j : Party G} (h : K j = none) :
    mean builtWide (fun u => wrapChance ρ (update K j (some (wideVals u)))) = wrapChance ρ K := by
  unfold wrapChance
  rw [mean_each_update (fun _ : Party G => builtWide) j]
  refine mean_congr _ fun y _ => mean_congr _ fun u _ => congrArg (fun x => ind (¬ WideOk x)) (sum_congr rfl fun i _ => ?_)
  by_cases ij : i = j
  · subst ij; simp [h]
  · simp [update_of_ne ij]

abbrev Mark (G : Setup) := Party G × (ℕ × OutputShares) × Task G
def wideOnly (x : ℕ × OutputShares) : ℕ × OutputShares := (x.1, Pi.single .wideMask (x.2 .wideMask))
def markOf (a : OnlineRun G) : Mark G := (a.party, wideOnly a.own, a.transcript.task)
def lates (s : State G) : List (Mark G) := s.runs.map markOf
variable (L : List (Mark G))
def wideAt (no : ℕ) (j : Party G) : Option Vals := (L.find? fun y => y.1 = j ∧ y.2.1.1 = no ∧ y.2.2 = .keygen ρ).map (·.2.1.2 .wideMask)
def nos : Finset ℕ := ((L.filter (·.2.2 = .keygen ρ)).map (·.2.1.1)).toFinset
def wrapPot (R : ℕ) (e ε : ℝ≥0∞) : ℝ≥0∞ :=
  if #(nos ρ L) ≤ R then (∏ no ∈ nos ρ L, (1 + e * wrapChance ρ (wideAt ρ L no))) * (1 + e * ε) ^ (R - #(nos ρ L)) else 0
variable {ρ L} {R : ℕ} {e ε : ℝ≥0∞} {y : Mark G}
theorem mem_nos {no : ℕ} : no ∈ nos ρ L ↔ ∃ y ∈ L, y.2.2 = .keygen ρ ∧ y.2.1.1 = no := by simp [nos, and_assoc]
theorem pot_same (h : y ∈ L ∨ y.2.2 ≠ .keygen ρ) : wrapPot ρ (L ++ [y]) R e ε = wrapPot ρ L R e ε := by
  have n : nos ρ (L ++ [y]) = nos ρ L := by
    ext no
    simp only [mem_nos, List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨x, hx, h'⟩ => hx.elim (⟨x, ·, h'⟩) fun e => h.elim (⟨x, e ▸ ·, h'⟩) fun n => absurd (e ▸ h'.1) n,
      fun ⟨x, hx, h'⟩ => ⟨x, .inl hx, h'⟩⟩
  have k : wideAt ρ (L ++ [y]) = wideAt ρ L := by
    funext no j
    simp only [wideAt, List.find?_append]
    rcases e : L.find? _ with _ | x
    · rw [List.find?_singleton, if_neg fun a => h.elim (fun m => List.find?_eq_none.1 e y m a) fun n => n (of_decide_eq_true a).2.2]; rfl
    · rfl
  rw [wrapPot, n, k, wrapPot]
theorem pot_new (hε : wrapChance (G := G) ρ (fun _ => none) ≤ ε) {j no} {o : OutputShares} (fresh : ∀ y ∈ L, ¬ (y.1 = j ∧ y.2.1.1 = no))
    (zero : o .wideMask = 0) :
    mean builtWide (fun u => wrapPot ρ (L ++ [(j, (no, o + Pi.single .wideMask (wideVals u)), .keygen ρ)]) R e ε) ≤ wrapPot ρ L R e ε := by
  have n (x : OutputShares) : nos ρ (L ++ [(j, (no, x), .keygen ρ)]) = insert no (nos ρ L) := by
    ext no'
    simp [mem_nos, or_and_right, exists_or, or_comm, eq_comm]
  have none' : L.find? (fun y => y.1 = j ∧ y.2.1.1 = no ∧ y.2.2 = .keygen ρ) = none :=
    List.find?_eq_none.2 fun y hy a => fresh y hy ⟨(of_decide_eq_true a).1, (of_decide_eq_true a).2.1⟩
  have k (u) (no') : wideAt ρ (L ++ [(j, (no, o + Pi.single .wideMask (wideVals u)), .keygen ρ)]) no' =
      if no' = no then update (wideAt ρ L no) j (some (wideVals u)) else wideAt ρ L no' := by
    funext i
    simp only [wideAt, List.find?_append, List.find?_singleton]
    by_cases h1 : no' = no
    · subst h1
      by_cases h2 : i = j
      · subst h2; rw [none']; simp [zero]
      · simp [h2, Ne.symm h2, wideAt]
    · simp [h1, Ne.symm h1, wideAt]
  have rest (u) : ∏ x ∈ (nos ρ L).erase no, (1 + e * wrapChance ρ (if x = no then update (wideAt ρ L no) j (some (wideVals u)) else wideAt ρ L x)) =
      ∏ x ∈ (nos ρ L).erase no, (1 + e * wrapChance ρ (wideAt ρ L x)) := prod_congr rfl fun x hx => by rw [if_neg (ne_of_mem_erase hx)]
  have at' : wideAt ρ L no j = none := by rw [wideAt, none']; rfl
  have ins : insert no (nos ρ L) = insert no ((nos ρ L).erase no) := by ext; simp
  by_cases room : #(insert no (nos ρ L)) ≤ R
  swap
  · exact mean_le _ fun u _ => by rw [wrapPot, n, if_neg room]; exact zero_le
  simp only [wrapPot, n, k, if_pos room, if_pos ((card_le_card (subset_insert _ _)).trans room)]
  rw [ins]
  simp only [prod_insert (notMem_erase no _), if_true, rest, mul_assoc]
  simp only [mul_comm (1 + e * wrapChance ρ (update _ _ _)), mean_mul, mean_add, mean_const, chance_draw ρ at']
  by_cases h : no ∈ nos ρ L
  · rw [insert_erase h, ← mul_prod_erase _ _ h, mul_comm, mul_assoc]
  · have all : wideAt ρ L no = fun _ => none := funext fun i => by
      rw [wideAt, List.find?_eq_none.2 fun y hy a => h (mem_nos.2 ⟨y, hy, (of_decide_eq_true a).2.2, (of_decide_eq_true a).2.1⟩)]; rfl
    rw [card_insert_of_notMem h] at room
    rw [erase_eq_of_notMem h, card_insert_of_notMem h, all, show R - #(nos ρ L) = R - (#(nos ρ L) + 1) + 1 by omega, pow_succ, mul_assoc]
    gcongr

theorem lates_set {s : State G} {c a b} (h : s.runs[c]? = some a) (e : markOf b = markOf a) :
    (s.runs.set c b).map markOf = lates s := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp only [lates, List.map_set, e]
  exact List.ext_getElem (by simp) fun n h1 h2 => by rw [List.getElem_set]; split_ifs with k; exacts [by subst k; simp, rfl]
theorem lates_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : lates (Hop.eval g (State.settle realHooks c p s)).2 = lates s := by
  induction p generalizing s with
  | done b =>
    refine List.ext_getElem? fun n => ?_
    show ((s.runs.modify c _).map _)[n]? = _
    simp only [lates, List.getElem?_map, List.getElem?_modify]
    cases s.runs[n]? <;> simp
    split_ifs <;> cases b <;> simp [markOf, wideOnly, OnlineRun.ready]
  | fail => rfl
  | send f k =>
    rcases e : s.runs[c]? with _ | a
    · rw [State.settle, e]; rfl
    · simp only [State.settle, e, Option.elim, realHooks, pure_bind, Option.getD_some, eval_pure]
      exact lates_set e rfl
  | ask x k ih =>
    rcases e : s.runs[c]? with _ | a
    · rw [State.settle, e]; rfl
    · rw [settle_ask e, ih, lates, (served_spec a x _).1]; rfl
theorem lates_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, lates u.2 = lates s := by
  induction p generalizing s with
  | ask z k ih =>
    intro u hu
    rw [State.fastSettle] at hu
    cases ha : s.runs[c]? with
    | none => rw [ha, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hu; rw [hu]
    | some a =>
      rw [ha, Option.elim] at hu
      simp only [realHooks, id, fixed_bind, fixed_eval g (noDraw_serve' a z), eval_serve, PMF.pure_bind] at hu
      rw [ih _ _ u hu, lates, (served_spec (s := s) a z (z.at g)).1]; rfl
  | send f k =>
    intro u hu
    rw [State.fastSettle] at hu
    cases ha : s.runs[c]? with
    | none => rw [ha, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hu; rw [hu]
    | some a =>
      rw [ha, Option.elim, fixed_map, PMF.mem_support_map_iff] at hu
      obtain ⟨r, hr, rfl⟩ := hu
      simp only [lates, (padded_keeps a f x s r hr).1]
      exact lates_set ha rfl
  | done b =>
    intro u hu
    rw [show State.fastSettle realHooks c x (.done b) s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure, PMF.mem_support_pure_iff] at hu
    rw [hu]
  | fail =>
    intro u hu
    rw [show State.fastSettle realHooks c x .fail s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure, PMF.mem_support_pure_iff] at hu
    rw [hu]
theorem lates_answer (x : OnlineMove G) (s : State G) : ∀ v ∈ (fixed g (State.answer realHooks x s)).support,
    lates v.2 = lates s ∨ ∃ y ∈ lates s, lates v.2 = lates s ++ [y] := by
  intro v hv
  have same {β : Type} {y : β} {v : β × State G} (h : v ∈ (fixed g (pure (y, s) : X _)).support) : lates v.2 = lates s := by
    rw [fixed_pure, PMF.mem_support_pure_iff] at h; rw [h]
  cases x with
  | fastSign c ts msg x =>
    rw [answer_brief] at hv
    split at hv
    · exact .inl (same hv)
    rename_i a e
    split at hv
    · split_ifs at hv
      · refine .inr ⟨markOf a, List.mem_map_of_mem (List.mem_of_getElem? e), (lates_brief _ _ _ _ v hv).trans ?_⟩
        rw [lates, State.briefed, List.map_append, lates_set (b := a.left _ ts) e rfl]; rfl
      · exact .inl (same hv)
    · exact .inl (same hv)
  | fastNext c r x =>
    rw [answer_onward] at hv
    split at hv
    · rename_i a k e _; exact .inl ((lates_brief _ _ _ _ v hv).trans (lates_set e rfl))
    · exact .inl (same hv)
  | peek c r =>
    rw [answer_peek] at hv
    split at hv
    · rw [fixed_map] at hv; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv; exact .inl rfl
    · exact .inl (same hv)
  | ora z => rw [fixed_eval g (noDraw_answer ..), PMF.mem_support_pure_iff] at hv; rw [hv]; exact .inl rfl
  | look => rw [fixed_eval g (noDraw_answer ..), PMF.mem_support_pure_iff] at hv; rw [hv]; exact .inl rfl
  | next c r p =>
    rw [fixed_eval g (noDraw_answer ..), PMF.mem_support_pure_iff] at hv
    left
    rw [hv, answer_next]
    split
    · rfl
    · rename_i a e
      split
      exacts [rfl, lates_set e rfl, (lates_settle ..).trans (lates_set e rfl)]
  | sign c ts msg =>
    rw [fixed_eval g (noDraw_answer ..), PMF.mem_support_pure_iff] at hv
    rw [hv, answer_wave]
    split
    · exact .inl rfl
    · rename_i a e
      split
      · split_ifs
        · refine .inr ⟨markOf a, List.mem_map_of_mem (List.mem_of_getElem? e), (lates_settle ..).trans ?_⟩
          rw [lates, State.waved, List.map_append, lates_set (b := a.left _ ts) e rfl]; rfl
        · exact .inl rfl
      · exact .inl rfl
theorem out_wide (hG : G.Ok) {w : World G} (hw : w.Sane Task.plan) {a κ ρ} (ha : a ∈ w.runs) (hκ : a.result = some κ) (ht : a.transcript.task = .keygen ρ)
    (j o) : κ.out j o .wideMask = 0 := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have h0 : a.transcript.task.slots = 0 := by rw [ht]; rfl
  have st := (member_done h0).1 (((hw.runs c a hc).kept κ).1 hκ)
  obtain ⟨-, h3, -⟩ := passed_lock passed hG (planned G hG) hw ha hκ
  obtain ⟨z, hz, e⟩ := (stage_kept st).1 (by rw [ht]; rfl)
  simp only [Plan.trace, h3, if_true, Option.mem_def] at hz
  have := (walk_gives _ _ _ _ z hz (plan_gives _ _ _)).1
  rw [e]
  funext k
  simp [Plan.ended, this, Plan.eval]
variable (ρ) in
def Once' (w : World G) (L : List (Mark G)) : Prop := (∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2.1.1 = y.2.1.1 → x.2.1 = y.2.1) ∧
  ∀ y ∈ L, y.2.2 = .keygen ρ → ∃ I, (w.committed.map (·.1))[y.2.1.1]? = some I ∧ I.1 = .keygen ρ
theorem nos_le (hG : G.Ok) {w : World G} (hw : w.Sane Task.plan) (h : Once' ρ w L) : #(nos ρ L) ≤ cnt 0 w := by
  refine le_trans ?_ (makes_le_cnt hG hw)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hw.passed.1.filter _)]
  refine card_le_card_of_injOn (fun no => (w.committed.map (·.1)).getD no ⟨.keygen 0, fun _ => none, 0⟩) (fun no hno => ?_) fun a ha b hb e => ?_
  · obtain ⟨y, hy, ht, rfl⟩ := mem_nos.1 hno
    obtain ⟨I, hI, e⟩ := h.2 y hy ht
    simp only [List.getD_eq_getElem?_getD, hI, Option.getD_some, mem_coe, List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_of_getElem? hI, by rw [e]⟩
  · obtain ⟨x, hx, ht, rfl⟩ := mem_nos.1 ha
    obtain ⟨y, hy, ht', rfl⟩ := mem_nos.1 hb
    obtain ⟨I, hI, -⟩ := h.2 x hx ht
    obtain ⟨I', hI', -⟩ := h.2 y hy ht'
    simp only [List.getD_eq_getElem?_getD, hI, hI', Option.getD_some] at e
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 hI).1 hw.passed.1).1 (hI.trans (e ▸ hI'.symm))
theorem Once'.grows {w w' : World G} (h : Once' ρ w L) (p : w.committed <+: w'.committed) : Once' ρ w' L := by
  obtain ⟨l, hl⟩ := p
  refine ⟨h.1, fun y hy ht => (h.2 y hy ht).imp fun I e => ⟨?_, e.2⟩⟩
  rw [← hl, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e.1).1, e.1]
theorem Once'.add {w : World G} (h : Once' ρ w L) (hy : y ∈ L ∨ (∀ x ∈ L, ¬ (x.1 = y.1 ∧ x.2.1.1 = y.2.1.1)) ∧
    (y.2.2 = .keygen ρ → ∃ I, (w.committed.map (·.1))[y.2.1.1]? = some I ∧ I.1 = .keygen ρ)) : Once' ρ w (L ++ [y]) := by
  rcases hy with hy | ⟨h1, h2⟩
  · have m (x) (hx : x ∈ L ++ [y]) : x ∈ L := (List.mem_append.1 hx).elim id fun e => List.mem_singleton.1 e ▸ hy
    exact ⟨fun x hx x' hx' => h.1 x (m x hx) x' (m x' hx'), fun x hx => h.2 x (m x hx)⟩
  refine ⟨fun x hx x' hx' e e' => ?_, fun x hx => (List.mem_append.1 hx).elim (h.2 x) fun e => List.mem_singleton.1 e ▸ h2⟩
  rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hx' with hx' | hx'
  · exact h.1 x hx x' hx' e e'
  · cases List.mem_singleton.1 hx'; exact absurd ⟨e, e'⟩ (h1 x hx)
  · cases List.mem_singleton.1 hx; exact absurd ⟨e.symm, e'.symm⟩ (h1 x' hx')
  · rw [List.mem_singleton.1 hx, List.mem_singleton.1 hx']
theorem wrap_step (hG : G.Ok) (hε : wrapChance (G := G) ρ (fun _ => none) ≤ ε) {z : St (later G g)} (hz : MoulinHelped.Reached g z)
    (h : Once' ρ z.1 (lates z.2.1)) (x : Move G) : (∀ r ∈ (step Task.plan (strict G g) x z).support, Once' ρ r.2.1 (lates r.2.2.1)) ∧
      mean (step Task.plan (strict G g) x z) (fun r => wrapPot ρ (lates r.2.2.1) R e ε) ≤ wrapPot ρ (lates z.2.1) R e ε := by
  obtain ⟨w, s⟩ := z
  obtain ⟨gl, once⟩ := Glob.core hG (planned G hG) hz
  rw [(parts G).1 (later G g) (strict G g) x w s ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩]
  suffices H : ∀ y ∈ (w.ahead ((later G g).takes · · s) x).support,
      (∀ r ∈ (MoveOutcome.rest w (strict G g) s y).support, Once' ρ r.2.1 (lates r.2.2.1)) ∧
      mean (MoveOutcome.rest w (strict G g) s y) (fun r => wrapPot ρ (lates r.2.2.1) R e ε) ≤ wrapPot ρ (lates s.1) R e ε from
    ⟨fun r hr => let ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; (H y hy).1 r hr,
      by rw [mean_bind]; exact mean_le _ fun y hy => (H y hy).2⟩
  intro y hy
  have F := (fronts_holds G w _ x hG gl.sane).2 y hy
  cases y with
  | said b w' =>
    refine ⟨fun r hr => ?_, (mean_pure' ..).le⟩
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact h.grows (F.2.1.passed ▸ List.prefix_refl _)
  | late y f =>
    have at' (r) (hr : r ∈ (MoveOutcome.rest w (strict G g) s (.late (x := x) y f)).support) :
        r.2.1 = w ∧ (lates r.2.2.1 = lates s.1 ∨ ∃ y ∈ lates s.1, lates r.2.2.1 = lates s.1 ++ [y]) := by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      exact ⟨rfl, lates_answer y s.1 v hv⟩
    refine ⟨fun r hr => ?_, mean_le _ fun r hr => ?_⟩
    · rw [(at' r hr).1]
      rcases (at' r hr).2 with e | ⟨m, hm, e⟩ <;> rw [e]
      exacts [h, h.add (.inl hm)]
    · rcases (at' r hr).2 with e | ⟨m, hm, e⟩ <;> rw [e]
      exact (pot_same (.inl hm)).le
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim]
    generalize hp : (if (w'.committed.lookup I).isSome then pure (w', s) else
      ((strict G g).firstCommit w' a κ s).map fun r => (w'.with I r.1, r.2) : PMF (World G × (later G g).σ)) = first
    have facts (z₁) (h₁ : z₁ ∈ first.support) : z₁.2.1 = s.1 ∧ z₁.1.Sane Task.plan ∧ w.committed <+: z₁.1.committed ∧ a ∈ z₁.1.runs ∧
        ∀ y ∈ z₁.1.committed, y.2 = 0 := by
      have sane := P.sane
      subst hp
      rw [← pw] at sane
      split_ifs at h₁ sane
      · cases (PMF.mem_support_pure_iff ..).1 h₁
        exact ⟨rfl, sane, pw ▸ List.prefix_refl _, P.run.1, pw ▸ gl.zero⟩
      · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
        obtain ⟨e1, e2, -⟩ := first_strict hr
        refine ⟨e2, sane _, pw ▸ List.prefix_append _ _, P.run.1, fun y hy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        exacts [gl.zero y (pw ▸ hy), by rw [List.mem_singleton.1 hy]; exact e1]
    suffices H : ∀ z₁ ∈ first.support, let p := ((later G g).enter (z₁.1.entryAt I a κ) z₁.2).map fun r => (f r.1, z₁.1, r.2)
        (∀ r ∈ p.support, Once' ρ r.2.1 (lates r.2.2.1)) ∧ mean p (fun r => wrapPot ρ (lates r.2.2.1) R e ε) ≤ wrapPot ρ (lates s.1) R e ε from
      ⟨fun r hr => let ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; (H y hy).1 r hr,
        by rw [mean_bind]; exact mean_le _ fun y hy => (H y hy).2⟩
    rintro ⟨w₁, s₁, b₁⟩ h₁
    dsimp only
    obtain ⟨rfl, sane, pre, mem, zero⟩ := facts _ h₁
    have hI : I ∈ w₁.committed.map (·.1) := (sane.passed.2 I).2 ⟨a, mem, P.run.2.2, by rw [P.run.2.1]; rfl⟩
    generalize he : w₁.entryAt I a κ = en
    have e1 : en.party = a.party := by rw [← he]; rfl
    have e2 : (w₁.committed.map (·.1))[en.runNo]? = some I := by rw [← he]; exact List.getElem?_idxOf hI
    have e3 : en.transcript.task = .keygen ρ → a.transcript.task = .keygen ρ := fun e => by
      have : a.transcript.task.afterCommit = .keygen ρ := by rw [← e, ← he]; exact (Transcript.after_t _).symm
      rcases e' : a.transcript.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rw [e'] at this <;> first | exact this | cases this
    have fresh : ∀ y ∈ lates s.1, ¬ (y.1 = en.party ∧ y.2.1.1 = en.runNo) := by
      rintro _ hy ⟨h1, h2⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      obtain ⟨c, hc, s1, kept, I₀, r0, p0⟩ := once.runs b hb
      obtain ⟨l, hl⟩ := pre
      rw [← hl, List.map_append, ← show b.own.1 = en.runNo from h2, List.getElem?_append_left (List.getElem?_eq_some_iff.1 p0).1, p0] at e2
      cases e2
      exact P.fresh.1 ⟨c, mate_eq gl.sane.toTidy hc (s1.trans (h1.trans e1)) (by rw [r0]; rfl) (r0.trans P.run.2.2.symm), kept⟩
    have add (u) : Once' ρ w₁ (lates s.1 ++ [(en.party, wideOnly (en.run s.1 u).own, en.transcript.task)]) :=
      (h.grows pre).add (.inr ⟨fresh, fun e => ⟨I, e2, (rid_fst P.run.2.2).trans (e3 e)⟩⟩)
    have law : ((later G g).enter en (s.1, b₁)).map (fun r => (f r.1, w₁, r.2)) = (fixed g (en.draw realHooks)).map fun u => let r := Hop.eval g (State.settle realHooks s.1.runs.length en.flow (s.1.add (en.run s.1 u)))
        (f r.1, w₁, r.2, b₁) := by
      show PMF.map _ (PMF.map _ (fixed g (State.enter realHooks en s.1))) = _
      rw [enter_eq, fixed_bind]
      simp only [fixed_eval g (noDraw_settle ..)]
      exact (congrArg _ (PMF.map_comp (fun a => Hop.eval g (State.settle realHooks s.1.runs.length en.flow (s.1.add (en.run s.1 a)))) _ _)).trans
        (PMF.map_comp _ _ _)
    have lt (u) : lates (Hop.eval g (State.settle realHooks s.1.runs.length en.flow (s.1.add (en.run s.1 u)))).2 =
        lates s.1 ++ [(en.party, wideOnly (en.run s.1 u).own, en.transcript.task)] := by rw [lates_settle, lates, State.add, List.map_append]; rfl
    erw [law]
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact lt u ▸ add u
    refine (mean_map ..).trans_le ?_
    simp only [lt]
    by_cases mk : en.transcript.task = .keygen ρ
    swap
    · exact mean_le _ fun u _ => (pot_same (.inr mk)).le
    have out : en.out .wideMask = 0 := by
      rw [← he, World.entryAt]
      have : (w₁.committed.lookup I).getD 0 = 0 := by
        rcases hl : w₁.committed.lookup I with _ | v
        · rfl
        · obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 hl
          exact zero (I, v) (by simp [e'])
      simp [this, out_wide hG sane mem P.run.2.1 (e3 mk)]
    simp only [Entry.draw, Entry.run, mk, fill, wideOnly, Pi.add_apply, out, zero_add, Pi.single_eq_same]
    rw [show fixed g (realHooks.wideMask _) = _ from fixed_drawWide g, mean_map]
    simpa only [zero_add] using pot_new (o := 0) hε fresh rfl
theorem wrapPot_full {w : World G} {s : State G} (h : Once' ρ w (lates s)) {n} (many : ManyWrap ρ n s) (few : #(nos ρ (lates s)) ≤ R) :
    (1 + e) ^ n ≤ wrapPot ρ (lates s) R e ε := by
  obtain ⟨N, hn, hN⟩ := many
  have one (no) (hno : no ∈ N) : no ∈ nos ρ (lates s) ∧ wrapChance ρ (wideAt ρ (lates s) no) = 1 := by
    obtain ⟨o, ho, bad⟩ := hN no hno
    have k (j) (hj : j ∈ G.members ρ \ G.corrupt) : wideAt ρ (lates s) no j = some (o j .wideMask) := by
      obtain ⟨a, ha, h1, h2, h3⟩ := ho j hj
      have m : markOf a ∈ lates s := List.mem_map_of_mem ha
      rcases e : (lates s).find? fun y => y.1 = j ∧ y.2.1.1 = no ∧ y.2.2 = .keygen ρ with _ | x
      · exact absurd (by simp [markOf, wideOnly, h1, h2, h3]) (List.find?_eq_none.1 e _ m)
      · have hx : x.1 = j ∧ x.2.1.1 = no ∧ x.2.2 = .keygen ρ := by simpa using List.find?_some e
        rw [wideAt, e, Option.map_some, h.1 x (List.mem_of_find?_eq_some e) _ m (hx.1.trans h1.symm) (by rw [hx.2.1, markOf, h2]; rfl)]
        simp [markOf, wideOnly, h2]
    refine ⟨?_, (mean_congr _ fun u _ => ?_).trans (mean_const _ 1)⟩
    · obtain ⟨j, hj⟩ : (G.members ρ \ G.corrupt).Nonempty := nonempty_iff_ne_empty.2 fun e => bad ⟨0, fun k _ => by simp [e]⟩
      obtain ⟨a, ha, -, h2, h3⟩ := ho j hj
      exact mem_nos.2 ⟨_, List.mem_map_of_mem ha, h3, by rw [markOf, h2]; rfl⟩
    · rw [sum_congr rfl fun j hj => by rw [k j hj, Option.getD_some]]
      exact if_pos bad
  rw [wrapPot, if_pos few]
  refine le_trans ?_ (le_mul_of_one_le_right' (one_le_pow_of_one_le' le_self_add _))
  calc (1 + e) ^ n ≤ (1 + e) ^ #N := pow_le_pow_right₀ le_self_add hn
    _ = ∏ no ∈ N, (1 + e * wrapChance ρ (wideAt ρ (lates s) no)) := by
        rw [prod_congr rfl fun no hno => by rw [(one no hno).2, mul_one], prod_const]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le' (fun no hno => (one no hno).1) fun _ _ _ => le_self_add

theorem wrapRare : WrapRare (1 / 2 ^ 11) := by
  intro G α g A ρ n v R hG hv calls
  have ev : (1 : ℝ≥0∞) + (v - 1 : ℕ) = v := by exact_mod_cast Nat.add_sub_cancel' hv
  have main (k : ℕ) (calls : Law.Calls opensKey A k) (z : St (later G g)) (hz : MoulinHelped.Reached g z) (h : Once' ρ z.1 (lates z.2.1))
      (few : cnt 0 z.1 + k ≤ R) : Hop.val (step Task.plan (strict G g))
      (fun (_ : α) z => if z.2.2 = false ∧ ManyWrap ρ n z.2.1 then 1 else 0) A z ≤
      ((v : ℝ≥0∞) ^ n)⁻¹ * wrapPot ρ (lates z.2.1) R (v - 1 : ℕ) (1 / 2 ^ 11) := by
    clear * - hG hv ev calls hz h few
    induction A generalizing z k with
    | ret a =>
      refine (val_ret ..).trans_le ?_
      split_ifs with h1
      · rw [← ENNReal.inv_mul_cancel (a := (v : ℝ≥0∞) ^ n) (pow_ne_zero n (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hv))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top v))]
        exact mul_le_mul_right (ev ▸ wrapPot_full h h1.2 ((nos_le hG (glob hG (planned G hG) hz).sane h).trans (le_of_add_le_left few))) _
      · exact zero_le
    | draw p f ih => exact (val_draw ..).trans_le (avg_le_of _ _ _ fun b hb => ih b _ (calls b hb) z hz h few)
    | ask x f ih =>
      obtain ⟨keep, le⟩ := wrap_step (R := R) (e := (v - 1 : ℕ)) hG (fresh_wrap ρ hG) hz h x
      exact (val_ask ..).trans_le ((avg_mono' _ fun r hr => ih r.1 _ (calls.2 r.1) r.2 (reached_steady x z hz r hr) (keep r hr)
        (by have := cnt_moves (moves_of hG (planned G hG) hr); have := calls.1; dsimp only at *; omega)).trans
        ((mean_mul ..).trans_le (mul_le_mul_right le _)))
  refine (main R calls _ .refl ⟨nofun, nofun⟩ (by simp [cnt, World.empty])).trans_eq ?_
  show ((v : ℝ≥0∞) ^ n)⁻¹ * wrapPot ρ [] R _ _ = _
  simp [wrapPot, nos, div_eq_mul_inv, mul_comm]
end MoulinHelped.Live
