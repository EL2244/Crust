import Ml87.Glaze.Joined.Proof.Session.StepsStore
-- A copy of `Glaze.Joined.Proof.Session.StepsShares` at the constants of ML-DSA-87.
/-! # Sessions: shares of the coin that are read one after another -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Function Classical JointTest JointTest.Store
open Finset hiding image
open scoped ENNReal

section General
variable {A B X Y : Type}
/-- An involution keeps the distribution of two uniform values. -/
theorem mean_unif_swap [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A × B → A × B) (he : Involutive e) (φ : A × B → ℝ≥0∞) :
    mean (Common.unif A) (fun a => mean (Common.unif B) fun b => φ (e (a, b))) =
      mean (Common.unif A) fun a => mean (Common.unif B) fun b => φ (a, b) := by
  rw [← mean_unif_prod, ← mean_unif_prod (g := fun x => φ (e x))]; exact mean_unif_equiv he.toPerm φ
/-- Two distributions that are flat on one set are equal. -/
theorem eq_of_flat {T : X → Prop} {p q : PMF X} (hp : ∀ x ∈ p.support, T x) (hq : ∀ x ∈ q.support, T x)
    (fp : ∀ x y, T x → T y → p x = p y) (fq : ∀ x y, T x → T y → q x = q y) : p = q := by
  obtain ⟨x₀, h₀⟩ := p.support_nonempty
  have form (r : PMF X) (hr : ∀ x ∈ r.support, T x) (fr : ∀ x y, T x → T y → r x = r y) (x) : r x = ind (T x) * r x₀ := by
    by_cases c : T x
    · rw [ind_pos c, one_mul, fr x x₀ c (hp x₀ h₀)]
    · rw [ind_neg c, zero_mul]; exact (PMF.apply_eq_zero_iff r x).2 fun h => c (hr x h)
  have total (r : PMF X) (hr : ∀ x ∈ r.support, T x) (fr : ∀ x y, T x → T y → r x = r y) : (∑' x, ind (T x)) * r x₀ = 1 := by
    rw [← ENNReal.tsum_mul_right, ← r.tsum_coe]; exact tsum_congr fun x => (form r hr fr x).symm
  have e : p x₀ = q x₀ := by
    rw [← mul_one (p x₀), ← total q hq fq, ← mul_assoc, mul_comm (p x₀), total p hp fp, one_mul]
  ext x
  rw [form p hp fp x, form q hq fq x, e]
/-- If a value is shown first and the rest is drawn given it, then this is the content after the value was shown. -/
theorem after_bind (q : PMF A) (r : A → PMF X) {g : A → Y} (hg : Injective g) {y : A} (hy : y ∈ q.support) :
    Store.after (q.bind fun y => (r y).map (g y, ·)) (g y) = r y := by
  have key (φ : X → ℝ≥0∞) : (mean (q.bind fun y => (r y).map (g y, ·)) fun x => if x.1 = g y then φ x.2 else 0) = q y * mean (r y) φ := by
    rw [mean_bind, mean, tsum_eq_single y fun z hz => ?_]
    · simp only [mean_map, if_true]
    · simp only [mean_map, if_neg (hg.ne hz), mean_const, mul_zero]
  refine ext_mean fun φ => ?_
  have h1 := mul_mean_given (q.bind fun y => (r y).map (g y, ·)) (·.1 = g y) fun _ => 1
  have h2 := mul_mean_given (q.bind fun y => (r y).map (g y, ·)) (·.1 = g y) fun x => φ x.2
  rw [mean_const, mul_one] at h1
  rw [h1.trans (by convert key fun _ => 1), mean_const, mul_one] at h2
  rw [Store.after, mean_map]
  exact (ENNReal.mul_right_inj hy (q.apply_ne_top y)).1 (h2.trans (by convert key φ))
end General

section Sums
variable {ι G : Type} [DecidableEq ι] [AddCommGroup G]
/-- Values that keep the known entries and reach the sum `E` by the entry at `l₀`. -/
def settle (S : Finset ι) (E : G) (known : ι → Option G) (l₀ : ι) (w : ι → G) : ι → G :=
  update (fun l => (known l).getD (w l)) l₀ (E - ∑ l ∈ S.erase l₀, (known l).getD (w l))
variable {S : Finset ι} {E : G} {known : ι → Option G} {l₀ : ι}
theorem settle_sum (hl : l₀ ∈ S) (hk : known l₀ = none) (w : ι → G) :
    ∑ l ∈ S, settle S E known l₀ w l = E ∧ ∀ l v, known l = some v → settle S E known l₀ w l = v := by
  refine ⟨?_, fun l v h => ?_⟩
  · rw [← add_sum_erase _ _ hl, settle, update_self, sum_congr rfl fun l h => update_of_ne (ne_of_mem_erase h) .., sub_add_cancel]
  · rw [settle, update_of_ne (fun e => by rw [e, hk] at h; cases h), h]; rfl
theorem settle_add (hl : l₀ ∈ S) (w δ : ι → G) (h1 : ∑ l ∈ S, δ l = 0) (h2 : ∀ l v, known l = some v → δ l = 0) :
    settle S E known l₀ (w + δ) = settle S E known l₀ w + δ := by
  have e (l) : (known l).getD ((w + δ) l) = (known l).getD (w l) + δ l := by
    rcases c : known l with _ | v
    · rfl
    · rw [h2 l v c, add_zero]; rfl
  funext l
  by_cases c : l = l₀
  · subst c
    rw [← add_sum_erase _ _ hl] at h1
    simp only [settle, update_self, Pi.add_apply, ← eq_neg_iff_add_eq_zero] at h1 ⊢
    simp only [← Pi.add_apply w δ, e, sum_add_distrib, h1]; abel
  · simp only [settle, Pi.add_apply, update_of_ne c]; exact e l
theorem given_sum [Fintype (ι → G)] (hl : l₀ ∈ S) (hk : known l₀ = none) :
    given (Common.unif (ι → G)) (fun u => ∑ l ∈ S, u l = E ∧ ∀ l v, known l = some v → u l = v) =
      (Common.unif (ι → G)).map (settle S E known l₀) := by
  have ne : (Common.unif (ι → G)).toOuterMeasure {u | ∑ l ∈ S, u l = E ∧ ∀ l v, known l = some v → u l = v} ≠ 0 :=
    event_ne_zero_iff.2 ⟨_, settle_sum hl hk 0, PMF.mem_support_uniformOfFintype _⟩
  refine eq_of_flat (fun x hx => given_passes ne hx) (fun x hx => ?_) (fun x y hx hy => ?_) fun x y hx hy => ?_
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; exact settle_sum hl hk w
  · rw [given_apply ne, given_apply ne, if_pos hx, if_pos hy, unif_apply, unif_apply]
  · rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight (y - x)) fun w => ind (_ = y)]
    refine congrArg _ (funext fun w => ind_congr ?_)
    rw [Equiv.coe_addRight, settle_add hl w (y - x) (by simp [hx.1, hy.1]) fun l v h => by simp [hx.2 l v h, hy.2 l v h]]
    exact ⟨fun e => by rw [e]; abel, fun e => by rw [← sub_eq_zero, ← sub_eq_zero.2 e]; abel⟩
end Sums

variable {Γ : Setting} {B : Order Γ} {S : Finset (Party Γ.ρ)} {due : Score} {known : Party Γ.ρ → Option Score} {l₀ : Party Γ.ρ}
theorem shareLaw_eq (hl : l₀ ∈ S) (hk : known l₀ = none) : shareLaw (S, due) B known =
    B.line.coin.bind fun E => (Common.unif (Party Γ.ρ → Score)).map fun w => .coin E (settle S ((E.1 : Score) - due) known l₀ w) := by
  simp only [shareLaw, given_sum hl hk, PMF.map_comp]; rfl
/-- The coin keeps its distribution. -/
theorem shareLaw_coin (J : Finset (Party Γ.ρ) × Score) (known) : (shareLaw J B known).map Cell.toCoin = B.line.coin :=
  ext_mean fun φ => by simp only [shareLaw, mean_bind, mean_map, Cell.toCoin, mean_const]
/-- One more share is uniform while another member's share is unread. -/
theorem shareLaw_hide {i} (hi : known i = none) (hl : l₀ ∈ S) (ne : l₀ ≠ i) (hk : known l₀ = none) :
    ((shareLaw (S, due) B known).bind fun x => (pure (.share (x.vector i), x) : PMF (Cell Γ × Cell Γ))) =
      (Common.unif Score).bind fun y => (shareLaw (S, due) B (update known i (some y))).map (Cell.share y, ·) := by
  refine ext_mean fun φ => ?_
  have hk' (y) : update known i (some y) l₀ = none := (update_of_ne ne ..).trans hk
  simp only [shareLaw_eq hl hk, shareLaw_eq hl (hk' _), mean_bind, mean_map, mean_pure', Cell.vector]
  rw [mean_comm (Common.unif Score)]
  refine congrArg _ (funext fun E => ?_)
  have := mean_unif_swap (A := Party Γ.ρ → Score) (B := Score) (fun x => (update x.1 i x.2, x.1 i)) (fun x => by simp)
    fun x => φ (.share (x.1 i), .coin E (settle S ((E.1 : Score) - due) known l₀ x.1))
  have e (w : Party Γ.ρ → Score) (y) : settle S ((E.1 : Score) - due) known l₀ (update w i y) = settle S ((E.1 : Score) - due) (update known i (some y)) l₀ w := by
    have pt (l) : (known l).getD (update w i y l) = (update known i (some y) l).getD (w l) := by
      by_cases c : l = i
      · subst c; simp [hi]
      · simp [c]
    simp only [settle, pt]
  simp only [update_self, mean_const, e] at this
  rw [mean_comm, this]
  exact congrArg _ (funext fun w => by rw [settle, update_of_ne ne.symm, hi]; rfl)
/-- The shares of a part that misses a member are uniform. -/
theorem shareLaw_deal {T : Finset (Party Γ.ρ)} (hl : l₀ ∈ S) (ne : l₀ ∉ T) :
    ((shareLaw (S, due) B fun _ => none).bind fun x => (Common.unif (Party Γ.ρ → Score)).map fun junk =>
      (Cell.shares fun l => if l ∈ T then x.vector l else junk l, x)) =
      (Common.unif (Party Γ.ρ → Score)).bind fun v => (shareLaw (S, due) B fun l => if l ∈ T then some (v l) else none).map (Cell.shares v, ·) := by
  refine ext_mean fun φ => ?_
  have e0 (v : Party Γ.ρ → Score) := shareLaw_eq (B := B) (due := due) (known := fun l => if l ∈ T then some (v l) else none) hl (if_neg ne)
  simp only [shareLaw_eq (known := fun _ => none) hl rfl, e0, mean_bind, mean_map, Cell.vector]
  rw [mean_comm (Common.unif (Party Γ.ρ → Score)) B.line.coin]
  refine congrArg _ (funext fun E => ?_)
  have := mean_unif_swap (A := Party Γ.ρ → Score) (B := Party Γ.ρ → Score)
    (fun x => (fun l => if l ∈ T then x.1 l else x.2 l, fun l => if l ∈ T then x.2 l else x.1 l))
    (fun x => by ext l <;> by_cases c : l ∈ T <;> simp [c])
    fun x => φ (.shares x.1, .coin E (settle S ((E.1 : Score) - due) (fun l => if l ∈ T then some (x.1 l) else none) l₀ x.2))
  rw [← this]
  refine congrArg _ (funext fun w => congrArg _ (funext fun junk => ?_))
  dsimp only
  congr 3
  · funext l; split_ifs with c
    · rw [settle, update_of_ne fun e : l = l₀ => ne (e ▸ c)]; rfl
    · rfl
  · have pt (l) : (if l ∈ T then some (if l ∈ T then w l else junk l) else none).getD (if l ∈ T then junk l else w l) = w l := by
      split_ifs <;> rfl
    simp only [settle, pt, Option.getD_none]
/-- How the late store answers a call that shows a value. -/
theorem later_ask {A : Type} {s : Laws Γ} {i p f} (e : s i = some p) (q : PMF A) (r : A → PMF (Cell Γ)) {g : A → Cell Γ} (hg : Injective g)
    (h : p.bind f = q.bind fun y => (r y).map (g y, ·)) :
    later (.ask i f) s = q.map fun y => (some (g y), update s i (some (r y))) := by
  refine ext_mean fun φ => ?_
  simp only [later, e, Option.elim, h, mean_bind, mean_map, mean_const]
  exact mean_congr _ fun y hy => by rw [after_bind q r hg hy]
theorem later_whole {s : Laws Γ} {i p} (e : s i = some p) :
    later (.ask i fun c => pure (c, c)) s = p.map fun y => (some y, update s i (some (.pure y))) :=
  later_ask e p (fun y => .pure y) injective_id (congrArg _ (funext fun _ => (PMF.pure_map ..).symm))

end Glaze.Game.Joined.Sess
