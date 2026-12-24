import Ml87.Glaze.Centred.Proof.Plants.RareWorld
import Ml87.Glaze.Centred.Proof.Plants.Spread
-- A copy of `Glaze.Centred.Proof.Plants.Rare` at the constants of ML-DSA-87.
/-! # A record is seldom hashed before its `t` is drawn -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
namespace Rarely
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr j q Q : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ} {k : Fin R}
variable {p : Prog (Inner π Γ) Inner.Ans α} {s : State π D R R₀}

/-- With early ends that count nothing, the last two levels have one value. -/
theorem zero_eq (F) : val (joint test C U n Qr 6 j z u X) (fun _ => 0) p F s = val (joint test C U n Qr 7 j z u X) (fun _ => 0) p F s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => simp only [val_draw, ih]
  | ask y f ih =>
    simp only [val_ask, ih]
    simp only [joint, mean_atop]
    by_cases a : ∃ k, Aims k y s.1
    · exact (guess_machine a.choose_spec).zero ..
    · rw [machine_last (not_exists.1 a)]
theorem Guess.result {σ : Type} {S P} {p p' : Code π D R α} (g : Guess k S P p p') {h : Host _ σ} {s r} (hr : .inr r ∈ (ends h p s).support) : P r.1 :=
  ((g.tame (o := fun _ => False) nofun (fun _ _ => id) id).reach (B := fun _ => False) (I := fun _ => True)
    (fun _ _ r _ _ _ => by cases r <;> [exact id; trivial]) trivial _ hr).1
theorem machine_reach {y m b} : ∀ r ∈ (ends (under (D := D) test C n Qr j z u X) (machine test C U n Qr 6 z X y m) b).support,
    r.elim (· = true → ∃ k, Aims k y m) fun r => Grow (cost y) m r.1.2 := fun r hr => by
  by_cases a : ∃ k, Aims k y m
  · cases r <;> [exact fun _ => a; exact ((guess_machine a.choose_spec).result hr).1]
  · have := reach_quiet (quiet_machine (not_exists.1 a)) b r hr
    cases r <;> [exact fun c => (this c).elim; exact this]
variable (test C U n Qr j z u) in
/-- The chance that the run ends with the verdict true at the first opening on the name with the number `k`. -/
def hit (k : Fin R) (X : Fin R → Full Γ) : Prog (Inner π Γ) Inner.Ans α → State π D R R₀ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw l f, s => mean l fun b => hit k X (f b) s
  | .ask y f, s => val (under test C n Qr j z u X) (if Aims k y s.1 then early₁ else fun _ => 0) (machine test C U n Qr 6 z X y s.1)
      (fun r => hit k X (f r.1.1) (r.1.2, r.2)) s.2
theorem le_hits (hp : Paid cost p q) (h : Numbered s.1) (room : s.1.count + q ≤ Q) :
    val (joint test C U n Qr 6 j z u X) early₁ p (fun _ => 0) s ≤ ∑ k : Fin R with k.val < Q, hit C test U n Qr j z u k X p s := by
  induction p generalizing s q with
  | ret a => exact (val_ret _).trans_le zero_le
  | draw l f ih => simp only [val_draw, hit, ← mean_sum]; exact mean_mono _ fun b hb => ih b (hp b hb) h room
  | ask y f ih =>
    rw [val_ask, joint, mean_atop]
    simp only [hit, val, ← mean_sum]
    refine mean_mono _ fun r hr => ?_
    have := machine_reach r hr
    rcases r with (_ | _) | r
    · exact (ind_neg nofun).trans_le zero_le
    · obtain ⟨k, a⟩ := this rfl
      have lt : k.val < Q := let ⟨_, _, r, _, _, e⟩ := a; (h _ _ e).1.trans_le (le_self_add.trans room)
      exact le_trans (by simp only [if_pos a, Sum.elim_inl, le_refl]) (single_le_sum (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ k, lt⟩))
    · exact ih r.1.1 (s := (r.1.2, r.2)) (hp.2 _) (this.numbered h) (by have := this.count; have := hp.1; dsimp only; omega)
theorem hit_past (h : Numbered s.1) (e : Past k s.1) : hit C test U n Qr j z u k X p s = 0 := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => simp only [hit, ih _ h e, mean_const]
  | ask y f ih =>
    obtain ⟨sid, a, b⟩ := e
    rw [hit, if_neg fun ⟨_, _, r, _, c, d⟩ => b ((h _ _ a).2 _ d ▸ c)]
    refine le_antisymm ((val_mono_on (F' := fun _ => 0) _ fun r hr => (ih r.1.1 (s := (r.1.2, r.2)) ?_ ?_).le).trans (val_le _ (by simp) (by simp))) zero_le
    all_goals have g := machine_reach _ hr
    exacts [g.numbered h, ⟨sid, g.number _ _ a, g.echo _ b⟩]
/-- The deals that show `e` and have the verdicts `v`. -/
theorem hit_class {μ : PMF (Full Γ)} {e v} {M : ℝ≥0∞} (hM : ∀ w t, mean μ (fun a => ind (early U.1 C a.1 = e ∧ shifted a w = t)) ≤ M)
    (hp : Paid cost p q) (h : Numbered s.1) (room : s.1.asked.encard + q ≤ Q) (i : Unset k s.2) :
    mean μ (fun a => ind (early U.1 C a.1 = e ∧ Clear Γ.Δ test a.1.2.1 = v) * hit C test U n Qr j z u k (update X k a) p s) ≤ Q * M := by
  by_cases c : ∃ a : Full Γ, early U.1 C a.1 = e
  swap
  · exact (mean_le _ fun a _ => by rw [ind_neg fun d => c ⟨a, d.1⟩, zero_mul]).trans zero_le
  obtain ⟨a₀, rfl⟩ := c
  have same (a a' : Full Γ) (c : early U.1 C a.1 = early U.1 C a₀.1 ∧ Clear Γ.Δ test a.1.2.1 = v) (c' : early U.1 C a'.1 = early U.1 C a₀.1 ∧ Clear Γ.Δ test a'.1.2.1 = v) :=
    c.2.trans c'.2.symm
  induction p generalizing s q with
  | ret a => simp [hit]
  | draw l f ih =>
    simp only [hit, ← mean_mul]
    rw [mean_comm]
    exact mean_le _ fun b hb => ih b (hp b hb) h room i
  | ask y f ih =>
    have code (a : Full Γ) (c : early U.1 C a.1 = early U.1 C a₀.1) : machine (D := D) test C U n Qr 6 z (update X k a) = machine test C U n Qr 6 z (update X k a₀) :=
      machine_shows (funext fun k' => by
        by_cases d : k' = k
        · subst d; simp only [shows, update_self, c]
        · simp only [shows, update_of_ne d])
    have next (E) : mean μ (fun a => ind (early U.1 C a.1 = early U.1 C a₀.1 ∧ Clear Γ.Δ test a.1.2.1 = v) * val (under test C n Qr j z u (update X k a)) E
        (machine test C U n Qr 6 z (update X k a) y s.1) (fun r => hit C test U n Qr j z u k (update X k a) (f r.1.1) (r.1.2, r.2)) s.2) =
        mean μ fun a => ind (early U.1 C a.1 = early U.1 C a₀.1 ∧ Clear Γ.Δ test a.1.2.1 = v) * val (under test C n Qr j z u (update X k a)) E
        (machine test C U n Qr 6 z (update X k a₀) y s.1) (fun r => hit C test U n Qr j z u k (update X k a) (f r.1.1) (r.1.2, r.2)) s.2 :=
      mean_congr _ fun a _ => by
        by_cases c : early U.1 C a.1 = early U.1 C a₀.1
        · rw [code a c]
        · rw [ind_neg fun d => c d.1, zero_mul, zero_mul]
    simp only [hit, next]
    split
    · next a =>
      have g := guess_machine (X := update X k a₀) (z := z) (test := test) (C := C) (U := U) (n := n) (Qr := Qr) a
      refine le_trans (mean_mono _ fun x _ => mul_le_mul_right (val_mono_on _ fun r hr => (hit_past (s := (r.1.2, r.2)) ?_ ?_).le) _)
        (g.le same (le_self_add.trans room) (fun w t => (mean_mono _ fun _ _ => ind_mono fun c => ⟨c.1.1, c.2⟩).trans (hM w t)) i)
      exacts [(g.result hr).1.numbered h, (g.result hr).2]
    · next a =>
      have t : Tame (Shifts k) (fun r => Grow (cost y) s.1 r.2) (machine test C U n Qr 6 z (update X k a₀) y s.1) := by
        by_cases b : ∃ k', Aims k' y s.1
        · obtain ⟨k', b⟩ := b
          refine ((guess_machine b).tame (fun _ ⟨w, e⟩ => e ▸ trivial) (fun _ ⟨w, e⟩ ⟨w', e'⟩ => a ?_) nofun).mono fun _ g => g.1
          cases e.symm.trans e'; exact b
        · exact (quiet_machine (not_exists.1 b)).fewer fun _ ⟨w, e⟩ => e ▸ trivial
      refine swap same t (fun r g i => ih r.1.1 (s := (r.1.2, r.2)) (hp.2 _) (g.numbered h) (le_trans ?_ room) i) i
      refine (add_le_add_left g.asked _).trans (le_of_eq ?_)
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]

/-! ## The masses -/
theorem indep_sum {ι β : Type} [Fintype ι] [AddCommMonoid β] (l : PMF β) (S : Finset ι) (g : β → ℝ≥0∞) :
    mean (indep fun _ : ι => l) (fun ψ => g (∑ i ∈ S, ψ i)) = mean (each #S fun _ => l) fun ψ => g (∑ i, ψ i) := by
  induction S using Finset.induction_on generalizing g with
  | empty => exact (mean_const ..).trans (mean_const _ (g 0)).symm
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi, each_cons, Spreading.mean_indep_update _ i, mean_comm]
    simp only [mean_bind, mean_map, sum_insert hi, update_self, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine mean_congr _ fun a _ => Eq.trans (mean_congr _ fun y _ => ?_) (ih fun b => g (a + b))
    rw [sum_congr rfl fun l hl => update_of_ne (ne_of_mem_of_not_mem hl hi) a y]
theorem mean_full (g : Drawn Γ.ρ → ℝ≥0∞) : mean (fullDraw C) (g ·.1) = mean (drawing (summed Γ.ρ #Cᶜ)) g := by
  simp only [fullDraw, drawing, summed, mean_bind', mean_pure']
  refine mean_congr _ fun a _ => mean_congr _ fun d _ => ?_
  rw [mean_comm]
  exact indep_sum (ownNoise Γ.ρ) Cᶜ fun y => mean _ fun K => g (a, ⟨d.piece, update d.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, d.piece U + y)⟩, K)
variable (C U) in
/-- The largest mass of `t` among the deals that show `e`. -/
def largest (e : Early Γ.ρ) : ℝ≥0∞ := ⨆ x : Pair × Common.Vec 8 Fq, mean (fullDraw C) fun a => ind (early U.1 C a.1 = e ∧ shifted a x.1 = x.2)
theorem largest_sum {b : ℝ≥0∞} (h : ∀ (w : Early Γ.ρ → Pair) (t : Early Γ.ρ → Common.Vec 8 Fq),
    mean (fullDraw C) (fun a => ind (shifted a (w (early U.1 C a.1)) = t (early U.1 C a.1))) ≤ b) : ∑' e, largest C U e ≤ 2 * b := by
  have near (e) : ∃ x : Pair × Common.Vec 8 Fq, largest C U e ≤ 2 * mean (fullDraw C) fun a => ind (early U.1 C a.1 = e ∧ shifted a x.1 = x.2) := by
    by_cases o : largest C U e = 0
    · exact ⟨0, o.trans_le zero_le⟩
    obtain ⟨x, c⟩ := lt_iSup_iff.1 (ENNReal.half_lt_self o (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => mean_ind_le_one ..)))
    exact ⟨x, by rw [mul_comm]; exact (ENNReal.div_le_iff_le_mul (by simp) (by simp)).1 c.le⟩
  choose x hx using near
  refine (ENNReal.tsum_le_tsum hx).trans ?_
  rw [ENNReal.tsum_mul_left, ← Spreading.mean_tsum]
  refine mul_le_mul_right (le_trans (mean_mono _ fun a _ => ?_) (h (x · |>.1) (x · |>.2))) _
  rw [tsum_eq_single (early U.1 C a.1) fun e c => ind_neg fun d => c d.1.symm]
  exact ind_mono And.right
theorem hit_le {b : ℝ≥0∞} (h : ∑' e, largest C U e ≤ b) (hp : Paid cost p Q) :
    mean (fullDraw C) (fun a => hit C test U n Qr j z u k (update X k a) p (start D R z)) ≤ 2 ^ Γ.ρ.N * (Q * b) := by
  let f (a) := hit C test U n Qr j z u k (update X k a) p (start D R z)
  let V (a : Full Γ) (i) : Bool := Clear Γ.Δ test a.1.2.1 i
  calc _ ≤ mean (fullDraw C) fun a => ∑ v : Party Γ.ρ → Bool, ∑' e, ind (early U.1 C a.1 = e ∧ Clear Γ.Δ test a.1.2.1 = (v · = true)) * f a :=
        mean_mono _ fun a _ => le_trans (le_trans (by rw [ind_pos ⟨rfl, funext fun i => by simp [V]⟩, one_mul]) (ENNReal.le_tsum (early U.1 C a.1)))
          (single_le_sum (f := fun v : Party Γ.ρ → Bool => ∑' e, ind (early U.1 C a.1 = e ∧ Clear Γ.Δ test a.1.2.1 = (v · = true)) * f a) (fun _ _ => zero_le) (mem_univ (V a)))
    _ ≤ ∑ _v : Party Γ.ρ → Bool, Q * b := by
        rw [mean_sum]
        refine sum_le_sum fun v _ => ?_
        rw [Spreading.mean_tsum]
        refine (ENNReal.tsum_le_tsum fun e => hit_class (Q := Q) (s := start D R z) (k := k) (M := largest C U e) (fun w t => le_iSup_of_le (w, t) le_rfl) hp
          (fun _ _ e => by cases e) (by simp [start]) rfl).trans ?_
        rw [ENNReal.tsum_mul_left]; gcongr
    _ = _ := by simp
end Rarely
open Rarely

theorem rare : Rare := by
  intro spread Γ π D test C U n Qr R R₀ z u p Q row lt _ sub hp
  have small := largest_sum (C := C) (U := U) fun w t => (mean_full _).trans_le (spread Γ.ρ C U w t row lt sub)
  have split (X) : val (joint (D := D) (R := R) test C U n Qr 6 5 z u X) early₁ p (fun r => ind r.1) (start D R z) ≤
      val (joint test C U n Qr 7 5 z u X) early₁ p (fun r => ind r.1) (start D R z) + ∑ k : Fin R with k.val < Q, hit C test U n Qr 5 z u k X p (start D R z) := by
    refine le_trans ?_ (add_le_add ((zero_eq _).trans_le (mean_mono _ fun r _ => by cases r <;> [exact zero_le; rfl])) (le_hits hp (fun _ _ e => by cases e) (by simp [start])))
    rw [val, val, val, ← mean_add]
    exact mean_mono _ fun r _ => by cases r <;> simp
  refine (mean_mono _ fun X _ => split X).trans ?_
  rw [mean_add, mean_sum]
  refine add_le_add_right ((sum_le_card_nsmul _ _ (2 ^ 25 * (Q * (2 * (1 / 2 ^ 600))) : ℝ≥0∞) fun k _ => ?_).trans ?_) _
  · rw [mean_each_update _ k, mean_comm]
    refine mean_le _ fun X _ => (hit_le small hp).trans ?_
    gcongr
    exacts [one_le_two, (Keys.sizes row).small]
  · have few : #{k : Fin R | k.val < Q} ≤ Q := (card_le_card_of_injOn (t := range Q) Fin.val (fun k h => mem_coe.2 (mem_range.2 (mem_filter.1 h).2))
      Fin.val_injective.injOn).trans_eq (card_range Q)
    beta_reduce
    rw [nsmul_eq_mul, mul_left_comm, ← mul_assoc (_ : ℝ≥0∞) Q, mul_left_comm, sq, div_eq_mul_inv (_ * _)]
    refine mul_le_mul' (mul_le_mul_left (by exact_mod_cast few) _) ?_
    rw [← mul_assoc, ← pow_succ, show (600 : ℕ) = 88 + 512 from rfl, pow_add _ 88, one_div, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_of_le_one_left' (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)))

end Glaze.Game.Generated.Plants
