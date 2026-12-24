import Glaze.Game.Proof.Argument.RareWork
/-! # An unlucky draw is rare

A potential holds the flag and a deposit for each last challenge under a name with no honest proof yet. Each call raises its mean by a
small sum, and by `2⁻³⁸⁴` for each string that has shown. -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

/-! ## The potential -/
/-- The last challenges under names with no honest proof. -/
def waiting (s : Lab Γ) : ℝ≥0∞ := ∑' y : Last Γ, ind (s.chal y.point ≠ none ∧ s.done y.1.1 = none)
def owed (s : Lab Γ) : ℝ≥0∞ := ind s.bad + 2⁻¹ ^ 248 * waiting s
/-- A step from `s` raises the potential by `c` in the mean, shows `k` strings at most, and gives answers that meet `ok`. -/
def Pays (p : PMF (β × Lab Γ)) (s : Lab Γ) (c : ℝ≥0∞) (k : ℕ) (ok : β → Prop) : Prop :=
  mean p (fun r => owed r.2) ≤ owed s + c ∧ ∀ r ∈ p.support, Small r.2.chal ∧ #r.2.known ≤ #s.known + k ∧ ok r.1
theorem Pays.mono {p : PMF (β × Lab Γ)} {s c c' k k' ok} (h : Pays p s c k ok) (hc : c ≤ c') (hk : k ≤ k') : Pays p s c' k' ok :=
  ⟨h.1.trans (add_le_add_right hc _), fun r hr => ⟨(h.2 r hr).1, (h.2 r hr).2.1.trans (by omega), (h.2 r hr).2.2⟩⟩
theorem Pays.bind {p : PMF (α × Lab Γ)} {f : α × Lab Γ → PMF (β × Lab Γ)} {s c c' k k' ok ok'} (h : Pays p s c k ok)
    (h' : ∀ r : α × Lab Γ, Small r.2.chal → #r.2.known ≤ #s.known + k → Pays (f r) r.2 c' k' ok') :
    Pays (p.bind f) s (c + c') (k + k') ok' := by
  have h' (r) (hr) := h' r (h.2 r hr).1 (h.2 r hr).2.1
  refine ⟨?_, fun r hr => ?_⟩
  · rw [mean_bind, ← add_assoc]
    exact (mean_mono _ fun r hr => (h' r hr).1).trans ((mean_add_const ..).le.trans (add_le_add_left h.1 _))
  · obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have := (h.2 x hx).2.1; have := (h' x hx).2 r hr
    exact ⟨this.1, by omega, this.2.2⟩
/-- One draw that raises the flag at the event `E`. -/
theorem pays_map {l : PMF α} {f : α → β × Lab Γ} {s : Lab Γ} {E : α → Prop} {c d : ℝ≥0∞} {k : ℕ} {ok : β → Prop}
    (hE : mean l (fun v => ind (E v)) ≤ c) (h : ∀ v ∈ l.support, ((f v).2.bad → s.bad ∨ E v) ∧ waiting (f v).2 ≤ waiting s + d ∧
      Small (f v).2.chal ∧ #(f v).2.known ≤ #s.known + k ∧ ok (f v).1) : Pays (l.map f) s (c + 2⁻¹ ^ 248 * d) k ok := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [mean_map]
    refine (mean_mono _ (g' := fun v => ind (E v) + (owed s + 2⁻¹ ^ 248 * d)) fun v hv => ?_).trans ?_
    · calc owed (f v).2 ≤ (ind s.bad + ind (E v)) + 2⁻¹ ^ 248 * (waiting s + d) :=
            add_le_add ((ind_mono (h v hv).1).trans (ind_or_le ..)) (mul_le_mul_right (h v hv).2.1 _)
        _ = _ := by unfold owed; ring
    · rw [mean_add_const, add_left_comm (owed s)]; exact add_le_add_left hE _
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (h v hv).2.2

/-! ## One read -/
theorem mean_some (p : PMF α) (o : Option β) (E : β → α → Prop) {c : ℝ≥0∞} (h : ∀ x, mean p (fun a => ind (E x a)) ≤ c) :
    mean p (fun a => ind (∃ x ∈ o, E x a)) ≤ c := by
  rcases o with _ | x
  · exact mean_le _ fun a _ => (ind_neg fun ⟨_, e, _⟩ => nomatch e).le.trans zero_le
  · exact (mean_ind_mono _ fun a _ ⟨y, e, h⟩ => Option.some.inj e ▸ h).trans (h x)
theorem mean_given (p : PMF α) (A : Prop) (E : α → Prop) {c : ℝ≥0∞} (h : A → mean p (fun a => ind (E a)) ≤ c) :
    mean p (fun a => ind (A ∧ E a)) ≤ c := by
  by_cases a : A
  · exact (mean_ind_mono _ fun _ _ e => e.2).trans (h a)
  · exact mean_le _ fun _ _ => (ind_neg fun e => a e.1).le.trans zero_le
/-- The chance of an unlucky challenge. -/
def luck : Ora₃ Γ → ℝ≥0∞
  | .degree .. => 2⁻¹ ^ 206 | .mix _ => 2⁻¹ ^ 219 | .points .. => 2⁻¹ ^ 217 | .finish .. => .ofReal (2 ^ (-198.1 : ℝ)) + 2⁻¹ ^ 269 | _ => 0
/-- A last challenge leaves a deposit. -/
def lasts : Ora₃ Γ → ℝ≥0∞ | .finish .. => 1 | _ => 0
theorem waiting_put (s s' : Lab Γ) (z : Ora₃ Γ) (v : z.Ans) (hc : s'.chal = update s.chal z (some v)) (hd : s'.done = s.done) :
    waiting s' ≤ waiting s + lasts z := by
  have : ∑' y : Last Γ, ind (y.point = z) ≤ lasts z := by
    clear hc v
    cases z with
    | finish t q v n =>
      refine (tsum_eq_single (t, q, v, n) fun y hy => ind_neg fun e => hy ?_).le.trans (ind_le_one _)
      cases e; rfl
    | _ => exact (ENNReal.tsum_eq_zero.2 fun y => ind_neg fun e => nomatch e).le
  refine le_trans ?_ (add_le_add_right this _)
  unfold waiting
  rw [← ENNReal.tsum_add, hc, hd]
  refine ENNReal.tsum_le_tsum fun y => (ind_mono fun h => ?_).trans (ind_or_le ..)
  by_cases e : y.point = z
  · exact .inr e
  · exact .inl ⟨update_of_ne e _ s.chal ▸ h.1, h.2⟩
variable (hD : DegreeTest) (hM : Mixes) (hE : Points) (hP : Places)
include hD hM hE hP
theorem unlucky_le (s : Lab Γ) (z : Ora₃ Γ) : mean z.law (fun v => ind (s.Unlucky z v ∨ s.Meets z v)) ≤ luck z := by
  cases z with
  | degree b root => exact (mean_ind_mono _ fun _ _ h => h.resolve_right id).trans (hD _ _).1
  | mix t => exact (mean_ind_mono _ fun _ _ h => h.resolve_right id).trans (mean_some _ _ _ fun R => mean_given _ _ _ (hM Γ t _))
  | points t q =>
    exact (mean_ind_mono _ fun _ _ h => h.resolve_right id).trans
      (mean_some _ _ _ fun R => mean_some _ _ _ fun γ => mean_given _ _ _ (hE Γ t _ γ q).2)
  | finish t q v n =>
    exact (mean_ind_or_le ..).trans (add_le_add (mean_some _ _ _ fun e => mean_given _ _ _ ((hP.2.2 Γ t q v n).1 _))
      (mean_some _ _ _ fun x => (hP.2.2 Γ t q v n).2 _))
  | _ => exact mean_le _ fun _ _ => (ind_neg fun h => h.elim id id).le
theorem pays_challenge {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : IsChallenge z) :
    Pays (prim z s) s (luck z + 2⁻¹ ^ 248 * lasts z) #(holds z) (Few z) := by
  unfold prim
  rcases h : s.full z with _ | v
  · refine pays_map (unlucky_le hD hM hE hP s z) fun v hv => ?_
    simp only [Lab.put, if_pos hz]
    exact ⟨id, waiting_put _ _ z v rfl rfl, hs.put (few_law hv), card_union_le .., few_law hv⟩
  · refine ⟨(mean_pure ..).le.trans le_self_add, fun r hr => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hs, Nat.le_add_right .., hs z v ((if_pos hz).symm.trans h)⟩
omit hD hM hE hP
theorem pays_digest {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : ¬ IsChallenge z) :
    Pays (prim z s) s ((#s.known + #(holds z) : ℕ) * 2⁻¹ ^ 384) (#(holds z) + 1) (Few z) := by
  have few (v) : Few z v := by cases z <;> first | trivial | exact absurd trivial hz
  unfold prim
  rcases h : s.full z with _ | v
  · refine (pays_map (d := 0) (mean_key hz (s.known ∪ holds z)) fun v hv => ?_).mono ?_ le_rfl
    · simp only [Lab.put, if_neg hz]
      exact ⟨id, le_self_add, hs, (card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) 1), few v⟩
    · rw [mul_zero, add_zero]; exact mul_le_mul_left (Nat.cast_le.2 (card_union_le ..)) _
  · refine ⟨(mean_pure ..).le.trans le_self_add, fun r hr => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hs, Nat.le_add_right .., few v⟩
theorem card_holds (z : Ora₃ Γ) : #(holds z) ≤ 2 := by
  cases z <;> first | exact card_le_two | exact Nat.zero_le _ | exact (card_singleton _).le.trans one_le_two
/-- The sum of the chances of unlucky challenges in one call, with the deposit. -/
def toll : ℝ≥0∞ := 2⁻¹ ^ 206 + (2⁻¹ ^ 219 + (2⁻¹ ^ 217 + (.ofReal (2 ^ (-198.1 : ℝ)) + 2⁻¹ ^ 269 + 2⁻¹ ^ 248)))
include hD hM hE hP
theorem pays_read {s : Lab Γ} (hs : Small s.chal) (z : Ora₃ Γ) :
    Pays (lawWith prim (early z) s) s (toll + (#s.known + 2 : ℕ) * 2⁻¹ ^ 384) 3 (Few z) := by
  have one {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : IsChallenge z) :
      Pays (lawWith prim (ora₃ z) s) s (luck z + 2⁻¹ ^ 248 * lasts z) #(holds z) (Few z) :=
    (lawWith_call prim z s).symm ▸ pays_challenge hD hM hE hP hs hz
  have two {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : ¬ IsChallenge z) :
      Pays (lawWith prim (ora₃ z) s) s ((#s.known + #(holds z) : ℕ) * 2⁻¹ ^ 384) (#(holds z) + 1) (Few z) :=
    (lawWith_call prim z s).symm ▸ pays_digest hs hz
  have plain {z : Ora₃ Γ} (hz : ¬ IsChallenge z) : Pays (lawWith prim (ora₃ z) s) s (toll + (#s.known + 2 : ℕ) * 2⁻¹ ^ 384) 3 (Few z) :=
    (two hs hz).mono (le_add_left (mul_le_mul_left (Nat.cast_le.2 (Nat.add_le_add_left (card_holds z) _)) _))
      (Nat.add_le_add_right (card_holds z) 1)
  have step {β} {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : IsChallenge z) {f : z.Ans → Code₃ Γ β} {c k ok}
      (h : ∀ r : z.Ans × Lab Γ, Small r.2.chal → #r.2.known ≤ #s.known + #(holds z) → Pays (lawWith prim (f r.1) r.2) r.2 c k ok) :
      Pays (lawWith prim (ora₃ z >>= f) s) s (luck z + 2⁻¹ ^ 248 * lasts z + c) (#(holds z) + k) ok :=
    (pays_challenge hD hM hE hP hs hz).bind h
  cases z with
  | leaf | node | entries | tree => exact plain id
  | degree b root =>
    refine (one hs (z := .degree b root) trivial).mono ?_ (by simp [holds])
    simp only [luck, lasts, mul_zero, add_zero, toll, add_assoc, le_self_add]
  | block b root t =>
    refine (step hs (z := .degree b root) trivial (c := (#s.known + 2 : ℕ) * 2⁻¹ ^ 384) fun r hr l =>
      (two hr (z := .block b root t) id).mono (mul_le_mul_left (Nat.cast_le.2 ?_) _) le_rfl).mono ?_ (by simp [holds])
    · simp only [holds, card_singleton, card_empty] at l ⊢; omega
    · simp only [luck, lasts, mul_zero, add_zero, toll]; exact add_le_add_left le_self_add _
  | mix t =>
    refine (step hs (z := tested t) trivial fun r hr _ => one hr (z := .mix t) trivial).mono ?_ (by simp [holds, tested])
    simp only [tested, luck, lasts, mul_zero, add_zero, toll]
    exact le_add_right (add_le_add_right le_self_add _)
  | points t q =>
    refine (step hs (z := tested t) trivial fun r hr _ => step hr (z := .mix t) trivial fun r hr _ =>
      one hr (z := .points t q) trivial).mono ?_ (by simp [holds, tested])
    simp only [tested, luck, lasts, mul_zero, add_zero, toll]
    exact le_add_right (add_le_add_right (add_le_add_right le_self_add _) _)
  | finish t q v n =>
    refine (step hs (z := tested t) trivial fun r hr _ => step hr (z := .mix t) trivial fun r hr _ =>
      step hr (z := .points t q) trivial fun r hr _ => one hr (z := .finish t q v n) trivial).mono ?_ (by simp [holds, tested])
    simp only [tested, luck, lasts, mul_zero, add_zero, mul_one, toll]
    exact le_self_add

/-! ## One call -/
omit hD hM hE in
theorem pays_toil {s : Lab Γ} (hs : Small s.chal) (t q v) : Pays (lab (.toil t q v) s) s 0 0 (Lawful (.toil t q v)) := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [lab, mean_map, add_zero]
    let N (s : Lab Γ) := ∑' y : Last Γ, ind ((s.chal y.point ≠ none ∧ s.done y.1.1 = none) ∧ y.1.1 ≠ t.1)
    refine (mean_mono _ (g' := fun r => ind (s.done t.1 = none ∧ s.Clash t.1 r.1.2.2) + (ind s.bad + 2⁻¹ ^ 248 * N s)) fun r hr => ?_).trans ?_
    · rw [← add_assoc, add_comm _ (ind s.bad)]
      refine add_le_add (ind_or_le ..) (mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ind_mono fun h => ?_) _)
      have ne : y.1.1 ≠ t.1 := fun e => by simpa [e] using h.2
      exact ⟨⟨ro_keeps _ (labour_calls t q v fun e => ne (congrArg _ e)) _ r hr ▸ h.1, (update_of_ne ne ..).symm.trans h.2⟩, ne⟩
    · rw [mean_add_const, add_left_comm]
      refine add_le_add_right ?_ _
      by_cases d : s.done t.1 = none
      · refine (add_le_add_left ((mean_ind_mono _ fun _ _ h => h.2).trans (labour_clash t q v hP s)) _).trans ?_
        rw [← mul_add, ← ENNReal.tsum_add]
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ?_) _
        by_cases e : y.1.1 = t.1
        · rw [ind_neg (p := _ ∧ _ ≠ _) fun h => h.2 e, add_zero]; exact ind_mono fun h => ⟨h.1, e ▸ d⟩
        · rw [ind_neg (p := _ ∧ _ = _) fun h => e h.2, zero_add]; exact ind_mono fun h => h.1
      · rw [(mean_ind_eq_zero ..).2 fun _ _ h => d h.1, zero_add]
        exact mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ind_mono fun h => h.1) _
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨hs.run _ x hx, le_rfl, labour_few t q v hs x hx⟩
theorem pays_lab {s : Lab Γ} (hs : Small s.chal) (x : Low Γ) :
    Pays (lab x s) s (toll + (#s.known + 2 : ℕ) * 2⁻¹ ^ 384) 3 (Lawful x) := by
  have more {S : Finset Seed} (h : #S ≤ #s.known + 2) : (#S : ℝ≥0∞) * 2⁻¹ ^ 384 + 2⁻¹ ^ 248 * 0 ≤ toll + (#s.known + 2 : ℕ) * 2⁻¹ ^ 384 := by
    rw [mul_zero, add_zero]; exact le_add_left (mul_le_mul_left (Nat.cast_le.2 h) _)
  have add {S : Finset Seed} (h : #S ≤ 2) : #(s.known ∪ S) ≤ #s.known + 2 := (card_union_le ..).trans (Nat.add_le_add_left h _)
  cases x with
  | read z => exact pays_read hD hM hE hP hs z
  | write z v =>
    refine ⟨(mean_pure ..).le.trans le_self_add, fun r hr => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hs, (card_insert_le ..).trans (Nat.add_le_add_right (add (card_holds z)) 1), trivial⟩
  | fresh =>
    refine (pays_map (d := 0) (k := 1) (mean_seed s.known) fun u _ => ?_).mono (more (Nat.le_add_right ..)) (by norm_num)
    exact ⟨id, le_self_add, hs, card_insert_le .., trivial⟩
  | top l r =>
    refine (pays_map (d := 0) (mean_key (Γ := Γ) (z := .tree l r) id (s.known ∪ {narrow l, narrow r})) fun u _ => ?_).mono
      (more (add card_le_two)) le_rfl
    exact ⟨id, le_self_add, hs, (card_insert_le ..).trans (Nat.add_le_add_right (add card_le_two) 1), trivial⟩
  | look r B =>
    refine (pays_map (E := fun _ => False) (c := 0) (d := 0) (k := 1) (mean_le _ fun _ _ => ind_false.le) fun u hu => ?_).mono
      (by rw [mul_zero, add_zero]; exact zero_le) (by norm_num)
    exact ⟨.inl, le_add_right (ENNReal.tsum_le_tsum fun y => ind_mono fun h => ⟨ro_keeps _ (extract_calls _ r B y) _ u hu ▸ h.1, h.2⟩),
      hs.run _ u hu, card_insert_le .., trivial⟩
  | toil t q v => exact (pays_toil hP hs t q v).mono zero_le (Nat.zero_le _)

/-! ## All calls -/
theorem owed_run (p : Work Γ α) (n : ℕ) (hp : Costs Lawful p n) {s : Lab Γ} (hs : Small s.chal) :
    mean (lawWith lab p s) (fun r => ind r.2.bad) ≤ owed s + (n * toll + (n * (#s.known + 2 * n) : ℕ) * 2⁻¹ ^ 384) := by
  induction p generalizing s n with
  | ret a => exact (mean_pure ..).le.trans (le_self_add.trans le_self_add)
  | draw l k ih => exact (mean_bind ..).le.trans (mean_le _ fun b hb => ih b n (hp b hb) hs)
  | ask x k ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hp.1; omega⟩
    have h := pays_lab hD hM hE hP hs x
    refine (mean_bind ..).le.trans ((mean_mono _ (g' := fun r => owed r.2 + (j * toll + (j * (#s.known + 3 + 2 * j) : ℕ) * 2⁻¹ ^ 384))
      fun r hr => (ih r.1 j (hp.2 r.1 (h.2 r hr).2.2) (h.2 r hr).1).trans ?_).trans ?_)
    · have := (h.2 r hr).2.1
      gcongr
    · rw [mean_add_const]
      refine (add_le_add_left h.1 _).trans ?_
      rw [add_assoc, add_add_add_comm, ← add_mul, ← Nat.cast_add, Nat.cast_succ, add_mul, one_mul, add_comm toll]
      gcongr
      nlinarith
omit hD hM hE hP
theorem toll_le : toll.toReal + 2⁻¹ ^ 384 ≤ 1 / 2 ^ 198 := by
  have h : (2 : ℝ) ^ (-198.1 : ℝ) ≤ 15 / 16 * 2⁻¹ ^ 198 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 10) (by norm_num)).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-198.1 : ℝ) * (10 : ℕ) = -((1981 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_pow, ← pow_mul, ← inv_pow, show 1981 = 1 + 198 * 10 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have small (n) (l : 206 ≤ n) : (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ 8 * 2⁻¹ ^ 198 := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) l
  unfold toll
  rw [ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_ofReal (by positivity)]
  · simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have := small 206 le_rfl; have := small 219 (by norm_num); have := small 217 (by norm_num); have := small 269 (by norm_num)
    have := small 248 (by norm_num); have := small 384 (by norm_num)
    rw [one_div, ← inv_pow]
    generalize (2⁻¹ : ℝ) ^ 206 = a at *; generalize (2⁻¹ : ℝ) ^ 219 = b at *; generalize (2⁻¹ : ℝ) ^ 217 = c at *
    generalize (2⁻¹ : ℝ) ^ 269 = d at *; generalize (2⁻¹ : ℝ) ^ 248 = e at *; generalize (2⁻¹ : ℝ) ^ 384 = f at *
    have : (0 : ℝ) ≤ 2⁻¹ ^ 198 := by positivity
    generalize (2⁻¹ : ℝ) ^ 198 = g at *
    linarith
  all_goals finiteness

theorem rare_of (hD : DegreeTest) (hM : Mixes) (hE : Points) (hP : Places) : Rare := by
  intro Γ α p n hp
  have h := owed_run hD hM hE hP p n hp (s := {}) fun _ _ e => nomatch e
  have z : owed ({} : Lab Γ) = 0 := by
    unfold owed waiting
    rw [ind_neg id, ENNReal.tsum_eq_zero.2 fun y => ind_neg fun h => h.1 rfl, mul_zero, add_zero]
  have fin : toll ≠ ⊤ := by unfold toll; finiteness
  rw [z, zero_add, card_singleton] at h
  refine (ENNReal.toReal_mono (by finiteness) h).trans ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have := mul_le_mul_of_nonneg_left toll_le (Nat.cast_nonneg (α := ℝ) n)
  rw [div_eq_mul_one_div, div_eq_mul_inv _ (2 ^ 384), ← inv_pow]
  generalize (2⁻¹ : ℝ) ^ 384 = f at *
  push_cast
  linarith

end Glaze.Game.Argument
