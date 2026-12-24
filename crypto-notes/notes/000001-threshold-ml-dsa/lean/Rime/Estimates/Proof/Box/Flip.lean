import Rime.Estimates.Proof.Box.End
import Rime.Estimates.Proof.Box.FlipBad
import Rime.Estimates.Proof.Box.FlipMap
open Common.Hop
noncomputable section
set_option exponentiation.threshold 400
namespace Rime
namespace Estimates
namespace Rest
namespace Core
namespace Flip
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {F : Frame} {G : Bytes → Out} {φ : Figures} {Q α σ ι : Type} {R : Q → Type}
theorem val_mono (h : (x : Q) → σ → PMF (R x × σ)) {f f' : α → σ → ℝ≥0∞} (le : ∀ a s, f a s ≤ f' a s) (p : Prog Q R α) (s : σ) :
    val h f p s ≤ val h f' p s := avg_le_avg fun _ _ => le _ _
theorem val_add (h : (x : Q) → σ → PMF (R x × σ)) (f f' : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a s => f a s + f' a s) p s = val h f p s + val h f' p s := mean_add ..
theorem mean_tsum {β : Type} (p : PMF β) (f : ι → β → ℝ≥0∞) : mean p (fun b => ∑' k, f k b) = ∑' k, mean p (f k) := by
  unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem val_tsum (h : (x : Q) → σ → PMF (R x × σ)) (f : ι → α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a s => ∑' k, f k a s) p s = ∑' k, val h (f k) p s := mean_tsum _ fun k (r : α × σ) => f k r.1 r.2
theorem ite_mean {β : Type} (c : Prop) (p : PMF β) (E : β → Prop) :
    (if c then mean p fun r => ind (E r) else 0) = mean p fun r => ind (c ∧ E r) := by
  by_cases h : c <;> simp [h]
theorem claim_le (o) (s : State) : ends G (Wins (.claim false)) o s ≤ ends G (Wins .unset) o s +
    ∑' k : ℕ × ℕ, up k.1 k.2 G o s + ind (Bad (s.atts.map (·.pick))) := by
  simp only [up, ends, ite_mean, ← mean_tsum]
  rw [← mean_const (got G o s) (ind (Bad _)), ← mean_add, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases h : ¬ s.lost ∧ ∃ x ∈ r, Wins (.claim false) s x
  swap; · rw [ind, if_neg h]; exact zero_le
  obtain ⟨l, x, hx, w⟩ := h
  refine (ind_le_one _).trans ?_
  by_cases u : Wins .unset s x
  · exact ((ind_true.ge.trans (ind_mono fun _ => ⟨l, x, hx, u⟩)).trans le_self_add).trans le_self_add
  by_cases bad : Bad (s.atts.map (·.pick))
  · exact (ind_true.ge.trans (ind_mono fun _ => bad)).trans le_add_self
  simp only [Wins, not_forall, not_not] at u
  obtain ⟨b, hb, all, p, hp, e⟩ := u
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  have hp' : (s.atts.map (·.pick))[n]? = some (some p) := by rw [List.getElem?_map, hn]; exact congrArg some hp
  have ns : ¬ b.shown := fun k => bad (.inr ⟨p, List.mem_of_getElem? hp', w b hb k p hp e⟩)
  simp only [Att.shown, not_forall] at ns
  obtain ⟨i, hi, ns⟩ := ns
  have un : i ∉ b.seen := fun k => ns ⟨k, by
    rw [List.getElem?_eq_getElem hi]; exact congrArg some (List.all_eq_true.1 all _ (List.getElem_mem hi))⟩
  refine le_trans ?_ (le_add_self.trans le_self_add)
  refine le_trans (ind_true.ge.trans (ind_mono fun _ => ?_)) (le_of_eq_of_le (by rfl) (ENNReal.le_tsum (n, i)))
  exact ⟨⟨b, hn, hi, un, all⟩, l, x, hx, ⟨p, hp', e⟩, fun m q ne hm k => bad (.inl ⟨m, n, q, p, ne, hm, hp', k.trans e.symm⟩)⟩
theorem down_le (o) (s : State) : ∑' k : ℕ × ℕ, down k.1 k.2 G o s ≤ ends G (Wins .unset) o s := by
  simp only [down, ends, ite_mean, ← mean_tsum]
  refine mean_mono _ fun r _ => ?_
  by_cases h : ∃ k : ℕ × ℕ, Down k.1 k.2 s.atts ∧ ¬ s.lost ∧ ∃ x ∈ r, Only k.1 s x
  swap; · exact (ENNReal.tsum_eq_zero.2 fun k => if_neg fun u => h ⟨k, u⟩).le.trans zero_le
  obtain ⟨⟨n, i⟩, ⟨b, hb, hi, e⟩, l, x, hx, ⟨p, hp, px⟩, only⟩ := h
  have no : b.coins[i]? = some false := by rw [e]; exact List.getElem?_set_self (by simpa using hi)
  refine (tsum_eq_single (n, i) fun ⟨m, j⟩ ne => if_neg ?_).le.trans ?_
  swap
  · refine (ind_le_one _).trans (ind_true.ge.trans (ind_mono fun _ => ⟨l, x, hx, fun c hc all q hq qx => ?_⟩))
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hc
    by_cases mn : m = n
    · subst mn; rw [hb] at hm; cases hm
      simpa using List.all_eq_true.1 all false (List.mem_of_getElem? no)
    · exact only m q mn (by rw [List.getElem?_map, hm]; exact congrArg some hq) qx
  · rintro ⟨⟨c, hc, hj, e'⟩, -, y, hy, ⟨q, hq, qy⟩, -⟩
    cases Option.mem_unique hx hy
    by_cases mn : m = n
    · subst mn; rw [hb] at hc; cases hc
      have ij : j ≠ i := fun u => ne (by rw [u])
      rw [e', List.getElem?_set_ne ij, List.getElem?_replicate] at no; simp at no
    · exact only m q mn hq qy
theorem val_claim (fit : F.Fit φ) (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) (h : s.atts = []) :
    val (law F G) (ends G (Wins (.claim false))) p s ≤ .ofReal (F.least / (F.least - 1)) * val (law F G) (ends G (Wins .unset)) p s
      + F.na * (F.na * .ofReal φ.cell + 8 / 2 ^ 384) := by
  have c0 : 0 < F.least - 1 := by linarith [fit.2.1]
  have flip : ∑' k : ℕ × ℕ, val (law F G) (up k.1 k.2 G) p s ≤ .ofReal (1 / (F.least - 1)) * val (law F G) (ends G (Wins .unset)) p s := by
    have : .ofReal (F.least - 1) * ∑' k : ℕ × ℕ, val (law F G) (up k.1 k.2 G) p s ≤ val (law F G) (ends G (Wins .unset)) p s := by
      rw [← ENNReal.tsum_mul_left]
      refine (ENNReal.tsum_le_tsum fun k => val_before fit.2.1 p s (by simp [h])).trans ?_
      rw [← val_tsum]; exact val_mono _ down_le p s
    refine le_trans (le_of_eq ?_) (mul_le_mul_right this _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel c0.ne', ENNReal.ofReal_one, one_mul]
  refine (val_mono _ claim_le p s).trans ?_
  rw [val_add, val_add, val_tsum]
  refine add_le_add ((add_le_add le_rfl flip).trans (le_of_eq ?_)) ?_
  · rw [show F.least / (F.least - 1) = 1 + 1 / (F.least - 1) by field_simp; ring, ENNReal.ofReal_add zero_le_one (by positivity),
      add_mul, ENNReal.ofReal_one, one_mul]
  · refine (val_le_falls (risk F φ) (fun _ _ => le_self_add) (risk_falls fit) p s).trans (le_of_eq ?_)
    simp [risk, h, Bad]
theorem chance_le_of_val {I Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l l' : α → σ → Prog Z V Bool) (A : I → Prog Q R α) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (le : ∀ g, ∀ y ∈ (fixed g f).support, val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2 ≤
      .ofReal c * val (fun x s => fixed g (h x s)) (fun a s => fixed g (l' a s) true) (A y.1) y.2 + .ofReal d) :
    (Game.on ν f h l).chance A ≤ c * (Game.on ν f h l').chance A + d := by
  have := (fixes I Q α Z σ R V ν f h l A).2.2 (play f h l A) (play f h l' A) (pure false) (.ofReal c) (.ofReal d)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top fun g => by
      rw [(fixes I Q α Z σ R V ν f h l A).1, (fixes I Q α Z σ R V ν f h l' A).1, avg_eq_mean, avg_eq_mean, ← mean_mul,
        ← mean_const (fixed g f) (.ofReal d), add_right_comm, ← mean_add]
      exact (mean_mono _ (le g)).trans le_self_add
  rw [chance_on, chance_on]
  simpa [ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd, lazy_pure] using this
end Flip
open Classical Shared.Games Shared.GamesRime Common Rime.Estimates.Rest.Core.Flip
open scoped ENNReal
theorem flips : Flips := fun F φ B fit => by
  have cell := fit.1.signs.2.2.1
  have c0 : 0 < F.least - 1 := by linarith [fit.2.1]
  have c1 : 0 ≤ F.least / (F.least - 1) := by have := fit.2.1; positivity
  refine (chance_le_of_val _ _ _ _ (ending .unset) B _ (F.na * (F.na * φ.cell + 8 / 2 ^ 384)) c1 (by positivity)
    fun G y hy => ?_).trans ?_
  · simp only [fixed_ending]
    refine (val_claim fit _ _ ?_).trans (add_le_add le_rfl (le_of_eq ?_))
    · simp only [fixed_bind, Flip.fixed_sample, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
      obtain ⟨_, -, _, -, rfl⟩ := hy; rfl
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
      simp
  · rw [add_assoc]
    refine add_le_add le_rfl ?_
    have : 0 ≤ (F.na : ℝ) ^ 2 * φ.cell := by positivity
    calc (F.na : ℝ) * (F.na * φ.cell + 8 / 2 ^ 384) = F.na ^ 2 * φ.cell + 8 * F.na / 2 ^ 384 := by ring
      _ ≤ _ := by linarith
end Core
end Rest
end Estimates
end Rime
