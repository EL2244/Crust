import Ml87.Glaze.Joined.Proof.Argument.RareWork
-- A copy of `Glaze.Joined.Proof.Argument.Rare` at the constants of ML-DSA-87.
/-! # An unlucky draw is rare -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {α β : Type} {κ : Kind}

/-! ## The potential -/
/-- The last challenges under names with no honest proof. -/
def waiting (s : Lab Γ) : ℝ≥0∞ := ∑' y : Last Γ, ind (s.chal y.point ≠ none ∧ s.done y.name = none)
def owed (s : Lab Γ) : ℝ≥0∞ := ind s.bad + 2⁻¹ ^ 202 * waiting s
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
      Small (f v).2.chal ∧ #(f v).2.known ≤ #s.known + k ∧ ok (f v).1) : Pays (l.map f) s (c + 2⁻¹ ^ 202 * d) k ok := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [mean_map]
    refine (mean_mono _ (g' := fun v => ind (E v) + (owed s + 2⁻¹ ^ 202 * d)) fun v hv => ?_).trans ?_
    · calc owed (f v).2 ≤ (ind s.bad + ind (E v)) + 2⁻¹ ^ 202 * (waiting s + d) :=
            add_le_add ((ind_mono (h v hv).1).trans (ind_or_le ..)) (mul_le_mul_right (h v hv).2.1 _)
        _ = _ := by unfold owed; ring
    · rw [mean_add_const, add_left_comm (owed s)]; exact add_le_add_left hE _
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (h v hv).2.2

/-! ## One read -/
/-- The chance of an unlucky challenge. -/
def luck : Ora₃ Γ → ℝ≥0∞
  | .degree .. => 2⁻¹ ^ 202 | .matrix _ => 2 ^ (-196.4 : ℝ) | .mix .. => 2⁻¹ ^ 219 | .points .. => .ofReal (2 ^ (-198.4 : ℝ))
  | .finish .. => .ofReal (2 ^ (-192.9 : ℝ)) + 2⁻¹ ^ 228 | _ => 0
/-- A last challenge leaves a deposit. -/
def lasts : Ora₃ Γ → ℝ≥0∞ | .finish .. => 1 | _ => 0
theorem waiting_put (s s' : Lab Γ) (z : Ora₃ Γ) (v : z.Ans) (hc : s'.chal = update s.chal z (some v)) (hd : s'.done = s.done) :
    waiting s' ≤ waiting s + lasts z := by
  have : ∑' y : Last Γ, ind (y.point = z) ≤ lasts z := by
    clear hc v
    cases z with
    | finish κ t q n v n' =>
      refine (tsum_eq_single ⟨κ, t, q, n, v, n'⟩ fun y hy => ind_neg fun e => hy ?_).le.trans (ind_le_one _)
      obtain ⟨_, _, _, _, _, _⟩ := y; cases e; rfl
    | _ => exact (ENNReal.tsum_eq_zero.2 fun y => ind_neg fun e => nomatch e).le
  refine le_trans ?_ (add_le_add_right this _)
  unfold waiting
  rw [← ENNReal.tsum_add, hc, hd]
  refine ENNReal.tsum_le_tsum fun y => (ind_mono fun h => ?_).trans (ind_or_le ..)
  by_cases e : y.point = z
  · exact .inr e
  · exact .inl ⟨update_of_ne e _ s.chal ▸ h.1, h.2⟩
variable (hD : DegreeTest) (hM : Mixes) (hE : Points) (hP : Places) (hT : TestSound)
include hD hM hE hP hT
theorem unlucky_le (s : Lab Γ) (z : Ora₃ Γ) : mean z.law (fun v => ind (s.Unlucky z v ∨ s.Meets z v)) ≤ luck z := by
  cases z with
  | degree κ b root => exact (mean_ind_mono _ fun _ _ h => h.resolve_right id).trans (hD κ _ _).1
  | matrix t => exact (mean_ind_mono _ fun _ _ h => h.resolve_right id).trans (mean_some _ _ _ fun R => mean_given _ _ _ (hT _ _))
  | mix κ t => exact (mean_ind_mono _ fun _ _ h => h.resolve_right id).trans (mean_some _ _ _ fun R => mean_given _ _ _ (hM Γ κ _ _))
  | points κ t q n =>
    exact (mean_ind_mono _ fun _ _ h => h.resolve_right id).trans
      (mean_some _ _ _ fun R => mean_some _ _ _ fun γ => mean_given _ _ _ fun h => (hE Γ κ t _ γ q).2 h n)
  | finish κ t q n v n' =>
    exact (mean_ind_or_le ..).trans (add_le_add (mean_some _ _ _ fun e => mean_given _ _ _ (((hP κ).2.2 Γ t q n v n').1 _))
      (mean_some _ _ _ fun x => ((hP κ).2.2 Γ t q n v n').2 _))
  | _ => exact mean_le _ fun _ _ => (ind_neg fun h => h.elim id id).le
theorem pays_challenge {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : IsChallenge z) : Pays (prim z s) s (luck z + 2⁻¹ ^ 202 * lasts z) #(holds z) (Few z) := by
  unfold prim
  rcases h : s.full z with _ | v
  · refine pays_map (unlucky_le hD hM hE hP hT s z) fun v hv => ?_
    simp only [Lab.put, if_pos hz]
    exact ⟨id, waiting_put _ _ z v rfl rfl, hs.put (few_law hv), card_union_le .., few_law hv⟩
  · refine ⟨(mean_pure ..).le.trans le_self_add, fun r hr => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hs, Nat.le_add_right .., hs z v ((if_pos hz).symm.trans h)⟩
theorem pays_matrix {s : Lab Γ} (hs : Small s.chal) (t : Start Γ .block) : Pays (prim (.matrix t) s) s (luck (.matrix t)) 0 (Few (.matrix t)) := by
  unfold prim
  rcases h : s.full (.matrix t) with _ | v
  · refine (pays_map (d := 0) (k := 0) (unlucky_le hD hM hE hP hT s (.matrix t)) fun v hv => ?_).mono (by rw [mul_zero, add_zero]) le_rfl
    simp only [Lab.put, if_neg (show ¬ IsChallenge (.matrix t) from id), if_neg (show ¬ IsDigest (.matrix t) from id)]
    exact ⟨Or.imp_right .inl, le_self_add, hs, le_rfl, trivial⟩
  · refine ⟨(mean_pure ..).le.trans le_self_add, fun r hr => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hs, le_rfl, trivial⟩
omit hD hM hE hP hT
theorem pays_digest {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : IsDigest z) :
    Pays (prim z s) s ((#s.known + #(holds z) : ℕ) * 2⁻¹ ^ 384) (#(holds z) + 1) (Few z) := by
  have few (v) : Few z v := by cases z <;> first | trivial | exact hz.elim
  unfold prim
  rcases h : s.full z with _ | v
  · refine (pays_map (d := 0) (mean_key hz (s.known ∪ holds z)) fun v hv => ?_).mono ?_ le_rfl
    · simp only [Lab.put, if_neg hz.not_challenge, if_pos hz]
      exact ⟨id, le_self_add, hs, (card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) 1), few v⟩
    · rw [mul_zero, add_zero]; exact mul_le_mul_left (Nat.cast_le.2 (card_union_le ..)) _
  · refine ⟨(mean_pure ..).le.trans le_self_add, fun r hr => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hs, Nat.le_add_right .., few v⟩
theorem card_holds (z : Ora₃ Γ) : #(holds z) ≤ 2 := by
  cases z <;> first | exact card_le_two | exact Nat.zero_le _ | exact (card_singleton _).le.trans one_le_two
/-- The sum of the chances of unlucky challenges in one call, with the deposit. -/
def toll : ℝ≥0∞ := 2 ^ (-196.4 : ℝ) + (2⁻¹ ^ 202 + (2⁻¹ ^ 219 + (.ofReal (2 ^ (-198.4 : ℝ)) + (.ofReal (2 ^ (-192.9 : ℝ)) + 2⁻¹ ^ 228 + 2⁻¹ ^ 202))))
include hD hM hE hP hT
theorem pays_read {s : Lab Γ} (hs : Small s.chal) (z : Ora₃ Γ) : Pays (lawWith prim (ahead z) s) s (toll + (#s.known + 2 : ℕ) * 2⁻¹ ^ 384) 3 (Few z) := by
  have one {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : IsChallenge z) : Pays (lawWith prim (ora₃ z) s) s (luck z + 2⁻¹ ^ 202 * lasts z) #(holds z) (Few z) :=
    (lawWith_call prim z s).symm ▸ pays_challenge hD hM hE hP hT hs hz
  have two {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : IsDigest z) :
      Pays (lawWith prim (ora₃ z) s) s ((#s.known + #(holds z) : ℕ) * 2⁻¹ ^ 384) (#(holds z) + 1) (Few z) := (lawWith_call prim z s).symm ▸ pays_digest hs hz
  have plain {z : Ora₃ Γ} (hz : IsDigest z) : Pays (lawWith prim (ora₃ z) s) s (toll + (#s.known + 2 : ℕ) * 2⁻¹ ^ 384) 3 (Few z) :=
    (two hs hz).mono (le_add_left (mul_le_mul_left (Nat.cast_le.2 (Nat.add_le_add_left (card_holds z) _)) _)) (Nat.add_le_add_right (card_holds z) 1)
  have step {β} {s : Lab Γ} (hs : Small s.chal) {z : Ora₃ Γ} (hz : IsChallenge z) {f : z.Ans → Code₃ Γ β} {c k ok}
      (h : ∀ r : z.Ans × Lab Γ, Small r.2.chal → #r.2.known ≤ #s.known + #(holds z) → Pays (lawWith prim (f r.1) r.2) r.2 c k ok) :
      Pays (lawWith prim (ora₃ z >>= f) s) s (luck z + 2⁻¹ ^ 202 * lasts z + c) (#(holds z) + k) ok := (pays_challenge hD hM hE hP hT hs hz).bind h
  cases z with
  | leaf | fork | entries | tree | node => exact plain trivial
  | degree κ b root =>
    refine (one hs (z := .degree κ b root) trivial).mono ?_ (by simp [holds])
    simp only [luck, lasts, mul_zero, add_zero, toll]
    exact le_add_right (le_add_left le_self_add)
  | digest κ b root t =>
    refine (step hs (z := .degree κ b root) trivial (c := (#s.known + 2 : ℕ) * 2⁻¹ ^ 384) fun r hr l =>
      (two hr (z := .digest κ b root t) trivial).mono (mul_le_mul_left (Nat.cast_le.2 ?_) _) le_rfl).mono ?_ (by simp [holds])
    · simp only [holds, card_singleton] at l ⊢; omega
    · simp only [luck, lasts, mul_zero, add_zero, toll]; exact add_le_add_left (le_add_left le_self_add) _
  | matrix t =>
    refine (step hs (z := tested t) trivial fun r hr _ => (lawWith_call prim (.matrix t) r.2).symm ▸ pays_matrix hD hM hE hP hT hr t).mono ?_ (by simp [holds, tested])
    simp only [tested, luck, lasts, mul_zero, add_zero, toll]
    exact le_add_right ((add_comm ..).le.trans (add_le_add_right le_self_add _))
  | mix κ t =>
    refine (step hs (z := tested t) trivial fun r hr _ => one hr (z := .mix κ t) trivial).mono ?_ (by simp [holds, tested])
    simp only [tested, luck, lasts, mul_zero, add_zero, toll]
    exact le_add_right (le_add_left (add_le_add_right le_self_add _))
  | points κ t q n =>
    refine (step hs (z := tested t) trivial fun r hr _ => step hr (z := .mix κ t) trivial fun r hr _ =>
      one hr (z := .points κ t q n) trivial).mono ?_ (by simp [holds, tested])
    simp only [tested, luck, lasts, mul_zero, add_zero, toll]
    exact le_add_right (le_add_left (add_le_add_right (add_le_add_right le_self_add _) _))
  | finish κ t q n v n' =>
    refine (step hs (z := tested t) trivial fun r hr _ => step hr (z := .mix κ t) trivial fun r hr _ =>
      step hr (z := .points κ t q n) trivial fun r hr _ => one hr (z := .finish κ t q n v n') trivial).mono ?_ (by simp [holds, tested])
    simp only [tested, luck, lasts, mul_zero, add_zero, mul_one, toll]
    exact le_add_right le_add_self

/-! ## One call -/
omit hD hM hE hT in
theorem pays_toil {s : Lab Γ} (hs : Small s.chal) (t : Start Γ κ) (γ) : Pays (lab (.toil κ t γ) s) s 0 0 (Lawful (.toil κ t γ)) := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [lab, mean_map, add_zero]
    let N (s : Lab Γ) := ∑' y : Last Γ, ind ((s.chal y.point ≠ none ∧ s.done y.name = none) ∧ y.name ≠ (κ, t.name))
    refine (mean_mono _ (g' := fun r => ind (s.done (κ, t.name) = none ∧ s.Clash κ t.name r.1.2.2.2.2) + (ind s.bad + 2⁻¹ ^ 202 * N s)) fun r hr => ?_).trans ?_
    · rw [← add_assoc, add_comm _ (ind s.bad)]
      refine add_le_add (ind_or_le ..) (mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ind_mono fun h => ?_) _)
      have ne : y.name ≠ (κ, t.name) := fun e => by simpa [e] using h.2
      exact ⟨⟨labour_keeps t γ hr ne h.1, (update_of_ne ne ..).symm.trans h.2⟩, ne⟩
    · rw [mean_add_const, add_left_comm]
      refine add_le_add_right ?_ _
      by_cases d : s.done (κ, t.name) = none
      · refine (add_le_add_left ((mean_ind_mono _ fun _ _ h => h.2).trans (labour_clash t γ hP s)) _).trans ?_
        rw [← mul_add, ← ENNReal.tsum_add]
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ?_) _
        by_cases e : y.name = (κ, t.name)
        · rw [ind_neg (p := _ ∧ _ ≠ _) fun h => h.2 e, add_zero]; exact ind_mono fun h => ⟨h.1, e ▸ d⟩
        · rw [ind_neg (p := _ ∧ _ = _) fun h => e h.2, zero_add]; exact ind_mono fun h => h.1
      · rw [(mean_ind_eq_zero ..).2 fun _ _ h => d h.1, zero_add]
        exact mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ind_mono fun h => h.1) _
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨hs.run _ x hx, le_rfl, labour_few t γ hs hx⟩
theorem pays_lab {s : Lab Γ} (hs : Small s.chal) (x : Low Γ) : Pays (lab x s) s (toll + (#s.known + 2 : ℕ) * 2⁻¹ ^ 384) 3 (Lawful x) := by
  have more {S : Finset Seed} (h : #S ≤ #s.known + 2) : (#S : ℝ≥0∞) * 2⁻¹ ^ 384 + 2⁻¹ ^ 202 * 0 ≤ toll + (#s.known + 2 : ℕ) * 2⁻¹ ^ 384 := by
    rw [mul_zero, add_zero]; exact le_add_left (mul_le_mul_left (Nat.cast_le.2 h) _)
  have add {S : Finset Seed} (h : #S ≤ 2) : #(s.known ∪ S) ≤ #s.known + 2 := (card_union_le ..).trans (Nat.add_le_add_left h _)
  cases x with
  | read z => exact pays_read hD hM hE hP hT hs z
  | write z v =>
    refine ⟨(mean_pure ..).le.trans le_self_add, fun r hr => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hs, (card_insert_le ..).trans (Nat.add_le_add_right (add (card_holds z)) 1), trivial⟩
  | mark u =>
    refine ⟨(mean_pure ..).le.trans le_self_add, fun r hr => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hs, (card_insert_le ..).trans (by simp), trivial⟩
  | fresh =>
    refine (pays_map (d := 0) (k := 1) (mean_seed s.known) fun u _ => ?_).mono (more (Nat.le_add_right ..)) (by norm_num)
    exact ⟨id, le_self_add, hs, card_insert_le .., trivial⟩
  | top y =>
    refine (pays_map (d := 0) (mean_seed (s.known ∪ holds y.point)) fun u _ => ?_).mono (more (add (card_holds _))) le_rfl
    exact ⟨id, le_self_add, hs, (card_insert_le ..).trans (Nat.add_le_add_right (add (card_holds _)) 1), trivial⟩
  | look id l K x =>
    refine (pays_map (E := fun _ => False) (c := 0) (d := 0) (k := 0) (mean_le _ fun _ _ => ind_false.le) fun u hu => ?_).mono
      (by rw [mul_zero, add_zero]; exact zero_le) (by norm_num)
    exact ⟨.inl, le_add_right (ENNReal.tsum_le_tsum fun y => ind_mono fun h => ⟨ro_keeps _ (extract_calls _ id l K x y) _ u hu ▸ h.1, h.2⟩),
      hs.run _ u hu, le_rfl, trivial⟩
  | toil κ t γ => exact (pays_toil hP hs t γ).mono zero_le (Nat.zero_le _)

/-! ## All calls -/
theorem owed_run (p : Work Γ α) (n : ℕ) (hp : Costs Lawful p n) {s : Lab Γ} (hs : Small s.chal) :
    mean (lawWith lab p s) (fun r => ind r.2.bad) ≤ owed s + (n * toll + (n * (#s.known + 2 * n) : ℕ) * 2⁻¹ ^ 384) := by
  induction p generalizing s n with
  | ret a => exact (mean_pure ..).le.trans (le_self_add.trans le_self_add)
  | draw l k ih => exact (mean_bind ..).le.trans (mean_le _ fun b hb => ih b n (hp b hb) hs)
  | ask x k ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hp.1; omega⟩
    have h := pays_lab hD hM hE hP hT hs x
    refine (mean_bind ..).le.trans ((mean_mono _ (g' := fun r => owed r.2 + (j * toll + (j * (#s.known + 3 + 2 * j) : ℕ) * 2⁻¹ ^ 384))
      fun r hr => (ih r.1 j (hp.2 r.1 (h.2 r hr).2.2) (h.2 r hr).1).trans ?_).trans ?_)
    · have := (h.2 r hr).2.1
      gcongr
    · rw [mean_add_const]
      refine (add_le_add_left h.1 _).trans ?_
      rw [add_assoc, add_add_add_comm, ← add_mul, ← Nat.cast_add, Nat.cast_succ, add_mul, one_mul, add_comm toll]
      gcongr
      nlinarith
omit hD hM hE hP hT
theorem two_rpow_le {a : ℝ} {k : ℕ} {c : ℝ} (e : a * 10 = -(k : ℝ)) (pos : 0 ≤ c) (h : 1 ≤ c ^ 10 * 2 ^ k) : (2 : ℝ) ^ a ≤ c := by
  refine (pow_le_pow_iff_left₀ (by positivity) pos (n := 10) (by norm_num)).1 ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, e, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
  exact h
theorem toll_le : toll.toReal ≤ 1 / 2 ^ (192.7 : ℝ) := by
  have split (a : ℝ) : (2 : ℝ) ^ (-192.7 + a) = 2 ^ a * 2 ^ (-192.7 : ℝ) := by rw [Real.rpow_add two_pos, mul_comm]
  have pos : (0 : ℝ) < 2 ^ (-192.7 : ℝ) := by positivity
  have part {a c : ℝ} (h : (2 : ℝ) ^ a ≤ c) : (2 : ℝ) ^ (-192.7 + a) ≤ c * 2 ^ (-192.7 : ℝ) := by rw [split]; exact mul_le_mul_of_nonneg_right h pos.le
  have a := part (two_rpow_le (a := -0.2) (k := 2) (c := 0.871) (by norm_num) (by norm_num) (by norm_num))
  have b := part (two_rpow_le (a := -3.7) (k := 37) (c := 0.078) (by norm_num) (by norm_num) (by norm_num))
  have c := part (two_rpow_le (a := -5.7) (k := 57) (c := 0.02) (by norm_num) (by norm_num) (by norm_num))
  have d := part (two_rpow_le (a := -9.3) (k := 93) (c := 0.002) (by norm_num) (by norm_num) (by norm_num))
  have small (n : ℕ) (l : 202 ≤ n) : (2⁻¹ : ℝ) ^ n ≤ 2 ^ (-192.7 + -9.3 : ℝ) := by
    rw [show (-192.7 + -9.3 : ℝ) = -((202 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) l
  unfold toll
  rw [ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow]
  · simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have := small 202 le_rfl; have := small 219 (by norm_num); have := small 228 (by norm_num)
    rw [show (-192.7 + -0.2 : ℝ) = -192.9 by norm_num] at a
    rw [show (-192.7 + -3.7 : ℝ) = -196.4 by norm_num] at b
    rw [show (-192.7 + -5.7 : ℝ) = -198.4 by norm_num] at c
    rw [one_div, ← Real.rpow_neg (by norm_num)]
    generalize (2⁻¹ : ℝ) ^ 202 = x at *; generalize (2⁻¹ : ℝ) ^ 290 = y at *; generalize (2⁻¹ : ℝ) ^ 228 = z at *
    linarith
  all_goals first | finiteness | exact ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top

theorem rare_of (hD : DegreeTest) (hM : Mixes) (hE : Points) (hP : Places) (hT : TestSound) : Rare := by
  intro Γ α p n hp
  have h := owed_run hD hM hE hP hT p n hp (s := {}) fun _ _ e => nomatch e
  have z : owed ({} : Lab Γ) = 0 := by
    unfold owed waiting
    rw [ind_neg id, ENNReal.tsum_eq_zero.2 fun y => ind_neg fun h => h.1 rfl, mul_zero, add_zero]
  have fin : toll ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top, by finiteness⟩
  rw [z, zero_add, card_empty] at h
  refine (ENNReal.toReal_mono (by finiteness) h).trans ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have := mul_le_mul_of_nonneg_left toll_le (Nat.cast_nonneg (α := ℝ) n)
  rw [div_eq_mul_one_div, div_eq_mul_inv _ (2 ^ 384), ← inv_pow]
  generalize (2⁻¹ : ℝ) ^ 384 = f at *
  push_cast
  linarith

end Glaze.Game.Joined.Argument
