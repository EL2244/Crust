import Pingo.Powers.Proof.Offsets
import Pingo.Powers.Proof.Algebra
/-! Lemma H6 (a) to (c) on one pool and one view. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
open Engine.Proof (mean_swap unif_add')
variable {G : Setting}

theorem unif_shift {W M D : Type} [Fintype W] [AddGroup W] [Fintype D] [Nonempty D] (φ : W → M) (e : D → W) (μ : PMF M)
    (law : ∀ w, (unif D).map (fun δ => φ (w + e δ)) = μ) : (unif W).map φ = μ := by
  rw [← on_all (W := W) (t := fun _ => True) fun _ => trivial]
  exact on_shift ⟨0, trivial⟩ φ e (fun _ _ _ => trivial) μ fun w _ => law w

theorem redraw_plus {Q : G.Label → G.Group → Prop} {d : G.Table} (h : ∀ ℓ A, d ℓ A ≠ 0 → Q ℓ A) (t u : G.Table) :
    redraw Q t (u + d) = redraw Q t u + d := by
  funext ℓ A
  simp only [redraw, Pi.add_apply]
  split_ifs with k
  · rfl
  · rw [by_contra fun n => k (h ℓ A n), add_zero]

/-- Values at some places, and zero at the others. -/
def spread {β : Type} [Zero β] {Q : Fin G.T → Prop} (δ : {j // Q j} → β) (j : Fin G.T) : β := if h : Q j then δ ⟨j, h⟩ else 0

theorem spread_val {β : Type} [Zero β] {Q : Fin G.T → Prop} (δ : {j // Q j} → β) (j : {j // Q j}) : spread δ j.1 = δ j :=
  dif_pos j.2

/-- Pads of one round under one digest: the value `c j` from each other honest `j` toward `l`. -/
def fanPad (L : G.Lay) (v : G.View) (l : Fin G.T) (c : Fin G.T → G.Msg) : G.Table :=
  offset 0 (fun r g p A => if r = round (v.len + 1) ∧ g = v.now then
    ∑ j with Honest L j ∧ j ≠ l, (if A = pair L l j then sign j l * c j p else 0) else 0) 0

theorem hid_fanPad {L : G.Lay} {v : G.View} {l : Fin G.T} (hl : Honest L l) (c) : Hid HiddenPad (fanPad L v l c) := fun ℓ A h => by
  cases ℓ <;> simp only [fanPad, offset, Pi.zero_apply, ne_eq, not_true] at h
  split_ifs at h
  · obtain ⟨j, hj, k⟩ := exists_ne_zero_of_sum_ne_zero h
    have : G.Secret A := by rw [by_contra fun n => k (if_neg n), secret_pair]; exact ⟨hl, (mem_filter.1 hj).2.1⟩
    exact ⟨trivial, this, this⟩
  · exact absurd rfl h

theorem sum_fanPad {L : G.Lay} {v : G.View} {l j : Fin G.T} (hj : Honest L j) (ne : j ≠ l) (c) :
    ∑ l' ∈ univ.erase j, padOf L v (fanPad L v l c) j l' = keep L (v.len + 1) (c j) := by
  simp only [padOf, fanPad, offset, and_self, if_true]
  rw [← keep_sum]
  congr 1; funext p
  simp only [Finset.sum_apply, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_eq_single j]
  · rw [pair_comm L l j, sum_pair L ne.symm, ← mul_assoc, sign_sq, one_mul]
  · refine fun k _ hk => sum_eq_zero fun l' _ => if_neg fun e => ?_
    rcases pair_eq e with ⟨a, -⟩ | ⟨a, -⟩
    · exact ne a
    · exact hk a.symm
  · exact fun h => absurd (by simpa using And.intro hj ne) h

theorem hid_fan' {L : G.Lay} {g : G.Dg} {l : Fin G.T} (hl : Honest L l) (c) : Hid HiddenPad (offset 0 0 (fan L g l c)) :=
  fun ℓ A h => by
    have := hid_verdict (P := fun _ _ => True) (g := g) (b := 0) hl (fun _ _ _ => trivial) (fun _ _ _ k => absurd rfl k) c ℓ A h
    cases ℓ <;> simp only [offset, Pi.zero_apply, ne_eq, not_true] at h
    exact ⟨trivial, this.2.2, this.2.2⟩

theorem pads : Pads := fun G _ L v t l hl => by
  refine ⟨unif_shift _ (fun δ : {j // Honest L j ∧ j ≠ l} → G.Msg => fanPad L v l (spread δ)) _ fun u => ?_,
    unif_shift _ (fun δ : {j // Honest L j ∧ j ≠ l} → Fin G.T → G.F => offset 0 0 (fan L v.now l (-spread δ))) _ fun u => ?_⟩
  · refine Eq.trans ?_ (unif_add' (fun j : {j // Honest L j ∧ j ≠ l} => message L v (redraw HiddenPad t u) j) _)
    congr 1; funext δ j
    rw [redraw_plus fun ℓ A h => (hid_fanPad hl _ ℓ A h).2.1, message_plus (hid_fanPad hl _), sum_fanPad j.2.1 j.2.2, spread_val,
      Pi.add_apply, keep_add, keep_message]
  · refine Eq.trans ?_ (unif_map_add fun (j : {j // Honest L j ∧ j ≠ l}) w => toward L v (redraw HiddenPad t u) w j)
    congr 1; funext δ j w
    rw [redraw_plus fun ℓ A h => (hid_fan' hl _ ℓ A h).2.1, toward_plus (hid_fan' hl _), toward_pads,
      sum_fan_other L _ j.2.1 j.2.2, Pi.neg_apply, Pi.neg_apply, neg_neg, spread_val]
    rfl

theorem blinds : Blinds := fun G ok L v t nz => by
  obtain ⟨l, -, -, hl, -⟩ := exists_two_honest ok L
  let Q := fun ℓ A => HiddenPad ℓ A ∨ StarBlind L ℓ A
  let β : ({j // Honest L j} → Fin G.T → G.F) → Fin G.T → G.F := fun δ w =>
    (∑ j with Honest L j, spread δ j w) / delta v.seen (values L t v.pid)
  have h1 : ∀ δ, Hid (fun _ _ => True) (blindShift L v t (ustar ok L) l (β δ)) := fun δ =>
    hid_blindShift (secret_star L) hl (fun _ _ _ => trivial) (fun _ => trivial) _
  have h2 : ∀ δ ℓ A, blindShift L v t (ustar ok L) l (β δ) ℓ A ≠ 0 → Q ℓ A := fun δ ℓ A h => by
    have := (h1 δ ℓ A h).2.2
    cases ℓ <;> simp only [blindShift, offset, Pi.zero_apply, ne_eq, not_true] at h
    · exact .inr ⟨⟨_, _, rfl⟩, by_contra fun n => h (if_neg fun k => n k.2)⟩
    · exact .inl this
  refine unif_shift _ (fun δ : {j // Honest L j} → Fin G.T → G.F =>
    blindShift L v t (ustar ok L) l (β δ) + offset 0 0 (fan L v.now l (-spread δ))) _ fun u => ?_
  refine Eq.trans ?_ (unif_map_add fun (j : {j // Honest L j}) w => toward L v (redraw Q t u) w j)
  congr 1; funext δ j w
  have pts : ∀ j, points L j (redraw Q t u) v.pid = points L j t v.pid := fun j =>
    inputs_congr _ (fun _ => funext fun _ => if_neg (by simp [Q, HiddenPad, StarBlind]))
      fun _ _ => funext fun _ => if_neg (by simp [Q, HiddenPad, StarBlind])
  rw [← add_assoc, redraw_plus fun ℓ A h => .inl (hid_fan' hl _ ℓ A h).2.1, redraw_plus (h2 δ), toward_plus (hid_fan' hl _),
    toward_plus (h1 δ), toward_pads, toward_only pts, add_assoc]
  refine congrArg _ ?_
  by_cases e : j.1 = l
  · obtain ⟨j, hj⟩ := j
    obtain rfl : j = l := e
    rw [blindShift_self ok (h1 δ) hl, sum_fan_self, div_mul_cancel₀ _ nz,
      ← add_sum_erase _ _ (show j ∈ univ.filter (Honest L) by simpa using hl), add_assoc,
      show (univ.filter (Honest L)).erase j = univ.filter fun k => Honest L k ∧ k ≠ j by ext k; simp [and_comm]]
    simp only [Pi.neg_apply, sum_neg_distrib, add_neg_cancel, add_zero]
    exact congrFun (spread_val δ ⟨j, hj⟩) w
  · rw [blindShift_other _ j.2 e, zero_add, sum_fan_other L _ j.2 e, Pi.neg_apply, Pi.neg_apply, neg_neg, spread_val]

/-- A shift of the pieces for `U*` of the masks of one round. -/
def roundShift (L : G.Lay) (pid : G.Dg) (n : ℕ) (δ : G.Msg) : G.Table
  | .mask pid' r p, A => if pid' = pid ∧ r = round n ∧ A = starGroup L then -δ p else 0
  | _, _ => 0

theorem mask_roundShift (ok : G.Ok) (L : G.Lay) (pid : G.Dg) (n : ℕ) (δ : G.Msg) (t : G.Table) (r : ℕ) (p : G.Place) :
    (values L (t + roundShift L pid n δ) pid).mask r p = (values L t pid).mask r p - if round r = round n then δ p else 0 := by
  simp only [values, inputs, value, Pi.add_apply, sum_add_distrib, roundShift, true_and, ← group_ustar ok,
    (group_injective L).eq_iff]
  split_ifs with h <;> simp [h, sub_eq_add_neg]

theorem truth_roundShift (ok : G.Ok) (L : G.Lay) (pid : G.Dg) {n : ℕ} (hn : n ≤ 31) (δ : G.Msg) (t : G.Table) (v : G.Seen) :
    (∀ r < n, truth L r v (values L (t + roundShift L pid n δ) pid) = truth L r v (values L t pid)) ∧
      truth L n v (values L (t + roundShift L pid n δ) pid) = keep L n (truth L n v (values L t pid) + δ) := by
  have s : (values L (t + roundShift L pid n δ) pid).secret = (values L t pid).secret := by
    simp only [values, inputs, Pi.add_apply, roundShift, add_zero]
  have m : ∀ u p, u < n → (values L (t + roundShift L pid n δ) pid).mask u p = (values L t pid).mask u p := fun u p lt => by
    rw [mask_roundShift ok, if_neg fun e => lt.ne (round_inj (by omega) hn e), sub_zero]
  refine ⟨fun r lt => term_congr _ _ s fun u p le _ => m u p (by omega), keep_congr fun p hp => ?_⟩
  rw [form_congr v s (fun u q lt _ => m u q lt) hp, mask_roundShift ok, if_pos rfl]
  simp only [truth, term, keep, if_pos hp, Pi.add_apply]
  ring

theorem shows : Powers.Shows := fun G ok L v pid t => ext_mean fun g => by
  let H : ℕ → G.Table → (Fin 31 → G.Msg) → Fin 31 → G.Msg := fun n u m r =>
    if r.val < n then truth L (r + 1) v (values L (redraw (StarMask L) t u) pid) else keep L (r + 1) (m r)
  have step : ∀ n : Fin 31, mean (unif G.Table) (fun u => mean (unif _) fun m => g (H (n + 1) u m)) =
      mean (unif G.Table) fun u => mean (unif _) fun m => g (H n u m) := fun n => by
    have one : ∀ δ : G.Msg, mean (unif G.Table) (fun u => mean (unif _) fun m => g (H (n + 1) u m)) =
        mean (unif G.Table) fun u => mean (unif _) fun m => g (H (n + 1) (u + roundShift L pid (n + 1) δ) m) := fun δ =>
      (mean_unif_equiv (Equiv.addRight (roundShift L pid (n + 1) δ)) fun u => mean (unif _) fun m => g (H (n + 1) u m)).symm
    rw [← mean_const (unif G.Msg) (mean (unif G.Table) _), mean_congr (unif G.Msg) fun δ _ => one δ, mean_comm]
    refine mean_congr _ fun u _ => ?_
    rw [mean_comm, mean_swap (fun (m : Fin 31 → G.Msg) (x : G.Msg) => update m n x) (fun m _ => m n) (by simp) (by simp)
      fun m => g (H n u m)]
    refine mean_congr _ fun m _ => ?_
    rw [← mean_unif_equiv (Equiv.addLeft (truth L (n + 1) v (values L (redraw (StarMask L) t u) pid)))
      fun x => g (H n u (update m n x))]
    refine mean_congr _ fun δ _ => congrArg g (funext fun r => ?_)
    have q : ∀ ℓ A, roundShift L pid (n + 1) δ ℓ A ≠ 0 → StarMask L ℓ A := fun ℓ A h => by
      cases ℓ <;> simp only [roundShift, ne_eq, not_true] at h
      exact ⟨⟨_, _, _, rfl⟩, by_contra fun k => h (if_neg fun e => k e.2.2)⟩
    obtain ⟨a, b⟩ := truth_roundShift ok L pid (n := n + 1) (by omega) δ (redraw (StarMask L) t u) v
    simp only [H, redraw_plus q]
    rcases lt_trichotomy r n with k | rfl | k
    · rw [if_pos (by omega), if_pos (by omega), a _ (by omega)]
    · rw [if_pos (by omega), if_neg (by omega), b, update_self]; rfl
    · rw [if_neg (by omega), if_neg (by omega), update_of_ne k.ne']
  have all : ∀ n ≤ 31, mean (unif G.Table) (fun u => mean (unif _) fun m => g (H n u m)) =
      mean (unif G.Table) fun u => mean (unif _) fun m => g (H 0 u m) := fun n hn => by
    induction n with
    | zero => rfl
    | succ n ih => exact (step ⟨n, by omega⟩).trans (ih (by omega))
  have := all 31 le_rfl
  simp only [H, Fin.is_lt, if_true, Nat.not_lt_zero, if_false, mean_const] at this
  rw [mean_map, mean_map, this]

theorem keeps : Keeps := fun G ok L v pid prior len kept => ext_mean fun g => by
  let test : (Fin 31 → G.Msg) → Prop := fun y => ∀ r : Fin 31, r.val < v.length → reply v (r + 1) = y r
  let c := mean (unif (Fin 31 → G.Msg)) fun m => ind (test fun r => keep L (r + 1) (m r))
  have each : ∀ t, mean (unif G.Table) (fun u => ind (IsTrue L v (values L (redraw (StarMask L) t u) pid))) = c := fun t => by
    have := congrArg (mean · fun y => ind (test y)) (shows G ok L v pid t)
    simp only [mean_map] at this
    refine Eq.trans (mean_congr _ fun u _ => ind_congr ⟨fun k r lt => k _ (by omega) lt, fun k r h1 h2 => ?_⟩) this
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact k ⟨r, by omega⟩ h2
  have c0 : c ≠ 0 := fun z => (mean_ind_eq_zero _ _).1 z (fun r => reply v (r + 1)) (PMF.mem_support_uniformOfFintype _)
    fun r lt => (kept _ (by omega) lt).symm
  have key := mul_mean_given (prior.bind fun t => (unif G.Table).map (t, ·))
    (fun x => IsTrue L v (values L (redraw (StarMask L) x.1 x.2) pid)) fun x => g x.1
  rw [← mean_ind] at key
  simp only [mean_bind, mean_map, each, mean_const] at key
  refine (ENNReal.mul_right_inj c0 (mean_ind_ne_top _ _)).1 ?_
  rw [mean_map, key, ← mean_mul]
  refine mean_congr _ fun t _ => ?_
  rw [← each t, ← mean_mul_const]
  exact mean_congr _ fun u _ => by unfold ind; split_ifs <;> simp

theorem pointsClaim : Points := fun _ ok L v t =>
  ⟨fun len h => ⟨congrFun (pts_eq ok len h), fun a ha u => by
    rw [← true_mu (by rw [View.seen, List.length_map]; exact (show 30 ≤ 31 by omega).trans_eq len.symm) h ha (Nat.succ_le_of_lt u.2)]
    simp only [powers, if_pos ha]
    exact shares_power L v.seen t v.pid a _⟩, fun hid _ hj => points_mix L hj hid t v.pid⟩

end Pingo.Powers.Proof
