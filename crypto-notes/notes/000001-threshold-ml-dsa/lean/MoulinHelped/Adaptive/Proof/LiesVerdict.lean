import MoulinHelped.Adaptive.Proof.LiesVerdictKeep
/-! # A first verdict that passes on a false w costs twice the chance of a guess -/
open Common.Hop MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Call Trail Caller Hosts stage ideal Flat Ok boxI)
open scoped ENNReal
variable {G : Setup} {α : Type}
namespace Veil
variable {c : Call G} {l : Trail G} {z : St G} {F : Option Vals × Seen G → ℝ≥0∞}

theorem avg_K (z : St G) (f : Seen G → ℝ≥0∞) (dead : ∀ b t, f (b, t, true) = 0) :
    avg z.K f = avg (unif (Noise G)) fun δ => if z.ok δ then f (z.lift δ, z.t, false) else 0 := by
  rw [St.K, Up.mean_map]
  refine Up.mean_congr _ fun δ _ => ?_
  split_ifs with h
  · rw [decide_eq_false (not_not.2 h)]
  · rw [decide_eq_true h, dead]
theorem watch_eq (x : Brief.Ask G) (b t fl) (dead : ∀ r b t, F (r, b, t, true) = 0) : avg (watch boxI Passes x (b, t, fl)) F =
    if fl = true ∨ Passes b t x then 0 else avg (boxI x b) fun r => F (r.1, r.2, learn t x, false) := by
  rw [watch, Up.mean_map]
  split_ifs with h
  · refine (Up.mean_congr _ fun r _ => ?_).trans (Up.mean_const ..)
    rw [show (fl || decide (Passes b t x)) = true by rcases h with h | h <;> simp [h], dead]
  · rw [show (fl || decide (Passes b t x)) = false by simpa using h]
theorem step (l : Trail G) (z : St G) (x : Brief.Ask G) (F : Option Vals × Seen G → ℝ≥0∞) (I : Inv l z) (R : Rule l x)
    (dead : ∀ r s, s.2.2 = true → F (r, s) = 0) :
    avg z.K (fun s => avg (watch boxI Passes x s) F) = avg (strict x z) fun r => avg r.2.K fun s => F (r.1, s) := by
  have dead' (r b t) : F (r, b, t, true) = 0 := dead r _ rfl
  rw [avg_K _ _ fun b t => by rw [watch_eq x b t true dead', if_pos (.inl rfl)]]
  simp only [watch_eq x _ _ false dead', fun (r : Option Vals × St G) => avg_K r.2 (fun s => F (r.1, s)) (dead' r.1), Bool.false_eq_true, false_or]
  rcases x with no | c
  · simp only [strict, Brief.lazy, Up.mean_map, show ∀ b, ¬ Passes b z.t (.inl no) from fun _ => id, if_false]
    rw [Up.mean_comm]
    refine Up.mean_congr _ fun δ _ => ?_
    split_ifs
    exacts [Up.mean_congr _ fun u _ => rfl, (Up.mean_const ..).symm]
  have fail (δ) (h : ¬ c.holds ((z.lift δ).last c)) : boxI (.inr c) (z.lift δ) = pure (none, z.lift δ) := if_neg h
  by_cases tr : Tried z.t c
  · simp only [strict, if_pos tr, Up.mean_pure']
    refine Up.mean_congr _ fun δ _ => ?_
    by_cases h : c.holds ((z.lift δ).last c)
    · rw [if_pos (show Passes _ _ (.inr c) from ⟨h, tr⟩), ite_self, if_neg fun q : (z.refused c).ok δ => q.2 h]
    · rw [if_neg fun q : Passes _ _ (.inr c) => h q.1, fail δ h, Up.mean_pure']
      exact if_congr ⟨fun q => ⟨q, h⟩, And.left⟩ rfl rfl
  have np (δ) : ¬ Passes (z.lift δ) z.t (.inr c) := fun q => tr q.2
  simp only [strict, if_neg tr, if_neg (np _)]
  by_cases h : c.holds (z.b.last c)
  swap
  · simp only [if_neg h, Up.mean_pure', fail _ fun q => h ((I.holds R.1 tr).1 q)]
    rfl
  rw [if_pos h, Up.mean_map, Up.mean_comm]
  refine Up.mean_congr _ fun δ _ => ?_
  by_cases ok : z.ok δ
  swap
  · rw [if_neg ok]
    exact ((Up.mean_congr _ fun u _ => if_neg ok).trans (Up.mean_const ..)).symm
  obtain ⟨a1, a2⟩ := I.absorbs (δ := δ) R.1
  let X := if z.b.Last c then spread (z.sh δ) c (hide c z.t δ) else hide c z.t δ
  have aX : ∀ u : Flat, nth (u + Brief.Hid.flat X) = nth u + X := by unfold X; split_ifs; exacts [a2.1, a1.1]
  rw [if_pos ok, show boxI (.inr c) (z.lift δ) = _ from if_pos ((I.holds R.1 tr).2 h), Up.mean_map, ← Up.mean_unif_add (Brief.Hid.flat X)]
  refine Up.mean_congr _ fun u _ => Eq.trans ?_ (if_pos ok).symm
  have key : (z.lift δ).sends c (nth u + X) (ideal c z.b (nth u + X)) =
      ((z.b.sends c (nth u) (ideal c z.b (nth u))).1, (z.sent c (nth u)).lift δ) := by
    refine Eq.trans ?_ (sends_shift (fun e => funext fun j => I.free _ j (fun s => by simpa [e] using I.pads _ j s) δ) (shown_hide R.1.1 δ))
    by_cases la : z.b.Last c
    · rw [show X = _ from if_pos la, a2.2 la, if_pos la]; rfl
    · exact Brief.sends_early (fun q => la (shift_Last.1 q)) ..
  rw [aX, I.ideal R.1, key]
  rfl
theorem rate_small : (2 : ℝ≥0∞) ^ 180 * rateQ ≤ 2⁻¹ := by
  have c8 : 2 ^ 181 ≤ Fintype.card MacField.Kq := by rw [MacField.card_F8]; norm_num [q]
  have h8 : rateQ ≤ (2 ^ 181)⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast c8)
  refine (mul_le_mul_right h8 _).trans_eq ?_
  rw [pow_succ _ 180, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
/-- At least half of the noise has seen no verdict pass. -/
theorem Inv.half (I : Inv l z) (small : G.maxRuns ≤ 2 ^ 168) : 2⁻¹ ≤ avg (unif (Noise G)) fun δ => if z.ok δ then 1 else 0 := by
  have card : #z.T ≤ 2 ^ 180 := by
    have := card_le_card (show z.T ⊆ range G.maxRuns ×ˢ range 128 ×ˢ range 32 from fun p hp => by
      obtain ⟨h1, h2, h3, -⟩ := I.paid p hp
      simp only [mem_product, mem_range]; exact ⟨h1, h2, h3⟩)
    rw [card_product, card_product, card_range, card_range, card_range] at this
    exact this.trans ((Nat.mul_le_mul_right _ small).trans_eq (by norm_num))
  have rare : avg (unif (Noise G)) (fun δ => if z.ok δ then 0 else 1) ≤ 2⁻¹ :=
    I.rare.trans ((mul_le_mul_left (by exact_mod_cast card) _).trans rate_small)
  have one : avg (unif (Noise G)) (fun δ => if z.ok δ then 1 else 0) + avg (unif (Noise G)) (fun δ => if z.ok δ then 0 else 1) = 1 := by
    rw [← Up.mean_add]
    exact (Up.mean_congr _ fun δ _ => by split_ifs <;> simp).trans (Up.mean_const _ 1)
  exact (ENNReal.add_le_add_iff_right (by simp : (2⁻¹ : ℝ≥0∞) ≠ ⊤)).1 (ENNReal.inv_two_add_inv_two.trans_le (one.ge.trans (add_le_add_right rare _)))
def start : St G := ⟨{}, 0, 0, 0, fun _ => True, ∅⟩
theorem inv_start : Inv [] (start : St G) :=
  ⟨trivial, fun _ _ => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩, nofun, nofun, nofun, fun _ _ _ _ => rfl, fun _ _ ⟨_, h, _⟩ => (nomatch h),
    fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, by simp [start], nofun⟩
theorem clean_eq (pay : α → Brief.Box G → Truth G → ℝ≥0∞) (A : Caller G α) (R : Brief.Ruled Rule A []) : clean boxI Passes pay A =
    Hop.val strict (fun a z => avg (unif (Noise G)) fun δ => if z.ok δ then pay a (z.lift δ) z.t else 0) A start := by
  have := val_family_live (h := watch boxI Passes) (fin := fun a z => if z.2.2 then 0 else pay a z.1 z.2.1) St.K Inv (·.2.2 = true)
    (Gap.val_dead _ (fun a s d => if_pos d) fun x s d r hr => by
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (Bool.or_eq_true ..).mpr (.inl d)) keeps step A [] start R inv_start
  have e (δ : Noise G) : ((start.lift δ, start.t, decide (¬ start.ok δ)) : Seen G) = Seen.init :=
    Prod.ext shift_zero (Prod.ext rfl (decide_eq_false (not_not.2 trivial)))
  rw [St.K, Up.mean_map] at this
  simp only [e, Up.mean_const] at this
  refine this.trans (congrArg (fun f => Hop.val strict f A start) (funext₂ fun a z => ?_))
  rw [avg_K _ _ fun _ _ => if_pos rfl]
  rfl
end Veil
open Veil in
theorem verdicts : Verdicts := by
  intro G α A fc small N
  rw [clean_eq _ A (ruled_of A _ N), clean_eq _ A (ruled_of A _ N)]
  refine val_obeys_le Veil.Inv Veil.keeps (fun a l z I E => ?_) A [] start N inv_start
  rcases e : fc a with _ | c
  · exact Up.mean_mono _ fun δ _ => by simp
  by_cases tr : Tried z.t c
  swap
  · refine (Up.mean_le _ fun δ _ => ?_).trans zero_le
    split_ifs with a b
    · obtain ⟨_, q, p⟩ := b; cases q; exact absurd p.2 tr
    all_goals exact le_rfl
  refine le_trans (Up.mean_mono _ fun δ _ => ?_) ((I.guess (E c e).1 tr).trans ?_)
  · split_ifs with a b h
    exacts [le_rfl, absurd (by obtain ⟨_, q, p⟩ := b; cases q; exact p.1) h, zero_le, le_rfl, zero_le, le_rfl]
  · obtain ⟨k, τ, hτ, -⟩ := tr
    simp only [Option.elim, if_pos (And.intro k (List.ne_nil_of_mem hτ))]
    calc rateQ = 2 * rateQ * 2⁻¹ := by rw [mul_right_comm, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ ≤ 2 * rateQ * _ := mul_le_mul_right (I.half small) _
      _ = _ := by rw [← Up.mean_mul]; exact Up.mean_congr _ fun δ _ => by split_ifs <;> simp
end MoulinHelped.Adaptive.Liar
