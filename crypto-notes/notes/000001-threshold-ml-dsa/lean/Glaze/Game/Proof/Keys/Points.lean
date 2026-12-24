import Glaze.Game.Proof.Keys.PointsSteps
/-! # Names at valid points rarely agree -/
noncomputable section
namespace Glaze.Game.OnKeys
namespace Marked
open Common Function Classical Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open scoped ENNReal
variable {P : Plan} {Y W β : Type} [Fintype W] [Nonempty W] (step : Y → P.S) (view : Y → P.κ) (opens : Y → P.Id → P.Rnd) (fits : Y → P.V → Prop) (r : ℕ)

/-- At most `r` steps have a valid point. -/
def Few (z : State P) : Prop := {s | ∃ y, step y = s ∧ Valid P step view opens fits z y}.encard ≤ r
/-- No collision of fingerprints, and no two valid points with one name. -/
def Sound (z : State P) (T : Y → Option W) : Prop := ¬ Coll z ∧
  ∀ y y', y ≠ y' → Valid P step view opens fits z y → Valid P step view opens fits z y' → T y ≠ none → T y ≠ T y'
/-- The valid points that have a name. -/
def named (z : State P) (T : Y → Option W) : Set Y := {y | Valid P step view opens fits z y ∧ T y ≠ none}
/-- The chance that is left after `k` such points. -/
def left (W : Type) [Fintype W] (r k : ℕ) : ℝ≥0∞ := (∑ i ∈ Ico k r, (i : ℝ≥0∞)) / Fintype.card W
def potential (u : State P × (Y → Option W)) : ℝ≥0∞ := if Few step view opens fits r u.1 then
  if Sound step view opens fits u.1 u.2 then min 1 (left W r (named step view opens fits u.1 u.2).ncard) else 1 else 0
variable {step view opens fits r} {z : State P} {T : Y → Option W} {t H : ℕ}
theorem potential_le (u : State P × (Y → Option W)) : potential step view opens fits r u ≤ 1 := by
  unfold potential; split_ifs
  exacts [min_le_left .., le_rfl, zero_le]
theorem left_succ {k : ℕ} (h : k < r) : left W r (k + 1) + k / Fintype.card W = left W r k := by
  rw [left, left, sum_eq_sum_Ico_succ_bot h, ENNReal.add_div, add_comm]
theorem left_zero : left W r 0 ≤ r ^ 2 / (2 * Fintype.card W) := by
  have h : (∑ i ∈ range r, i) * 2 ≤ r ^ 2 := by rw [sum_range_id_mul_two, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have h' : (∑ i ∈ Ico 0 r, (i : ℝ≥0∞)) * 2 ≤ r ^ 2 := by
    have := (Nat.cast_le (α := ℝ≥0∞)).2 h
    rwa [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, range_eq_Ico] at this
  rw [left, ← ENNReal.mul_div_mul_right _ _ (two_ne_zero) ENNReal.ofNat_ne_top, mul_comm (Fintype.card W : ℝ≥0∞)]
  exact ENNReal.div_le_div_right h' _
theorem step_toss (x : Call P) (h : Fine z) (ht : sz z.com + Tosses.weight x ≤ t) (hT : sz T ≤ H) :
    mean (beside P (.inl x) (z, T)) (fun y => potential step view opens fits r y.2) ≤ potential step view opens fits r (z, T) +
      (Tosses.weight x * phi P t + (isStep x).toNat * (H / Fintype.card P.Rnd)) := by
  have a := acts_host (step := step) (view := view) (opens := opens) (fits := fits) (S := {y | T y ≠ none}) x h ht hT
  rw [beside, mean_map]
  by_cases f : Few step view opens fits r z
  swap
  · refine (mean_le _ fun y hy => ?_).trans zero_le
    refine (if_neg fun f' => f (le_trans (Set.encard_le_encard ?_) f')).le
    exact fun s ⟨b, e, v⟩ => ⟨b, e, (a.keeps y hy).2.1 b v⟩
  by_cases g : Sound step view opens fits z T
  swap
  · exact (mean_le_one _ fun _ => potential_le _).trans (((if_pos f).trans (if_neg g)).ge.trans le_self_add)
  refine (mean_le_add_bad _ (B := fun y => ¬ Quiet step view opens fits {y | T y ≠ none} z y.2) (g' := fun _ => potential step view opens fits r (z, T))
    (fun _ => potential_le _) fun y hy q => ?_).trans (by rw [mean_const]; exact add_le_add_right (a.rare g.1) _)
  have q := not_not.1 q
  have e : named step view opens fits y.2 T = named step view opens fits z T :=
    Set.ext fun b => ⟨fun m => ⟨q.2 b m.2 m.1, m.2⟩, fun m => ⟨(a.keeps y hy).2.1 b m.1, m.2⟩⟩
  have g' : Sound step view opens fits y.2 T := ⟨q.1, fun b b' ne v v' n c => g.2 b b' ne (q.2 b n v) (q.2 b' (fun x => n (c.trans x)) v') n c⟩
  simp only [potential, if_pos f, if_pos g, if_pos g', e]
  split_ifs
  exacts [le_rfl, zero_le]
variable (one : ∀ y y' v, step y = step y' → view y = view y' → (∀ j ∈ P.who (step y), opens y j = opens y' j) → fits y v → fits y' v → y = y')
include one
theorem inj (c : ¬ Coll z) : Set.InjOn step {y | Valid P step view opens fits z y} := by
  rintro y ⟨i, a, v, l, o, d, f, m⟩ y' ⟨i', a', v', l', o', d', f', m'⟩ e
  rw [← e] at l' o' d' m'
  obtain rfl : i = i' := singleton_injective (l.symm.trans l')
  obtain ⟨k, rfl⟩ := Prod.mk.inj (Option.some.inj (d.symm.trans d'))
  refine one y y' v.1 e k (fun j hj => ?_) f f'
  by_cases ne : j = i
  · subst ne; exact Option.some.inj (Prod.mk.inj (Option.some.inj (o.symm.trans o'))).2
  · obtain ⟨p, b⟩ := m j hj ne
    obtain ⟨p', b'⟩ := m' j hj ne
    exact by_contra fun n => c ⟨_, _, _, _, _, _, by rw [l]; exact notMem_singleton.2 ne, n, b, b', by rw [k]⟩
theorem step_name (y : Y) : mean (beside P (.inr y) (z, T)) (fun y => potential step view opens fits r y.2) ≤ potential step view opens fits r (z, T) := by
  rw [beside, mean_map]
  cases e : T y with
  | some w => rw [value_some_t e, mean_pure]
  | none =>
    rw [value_none_t e, mean_map]
    by_cases f : Few step view opens fits r z
    swap
    · exact (mean_le _ fun _ _ => (if_neg f).le).trans zero_le
    by_cases g : Sound step view opens fits z T
    swap
    · exact (mean_le_one _ fun _ => potential_le _).trans ((if_pos f).trans (if_neg g)).ge
    by_cases v : Valid P step view opens fits z y
    swap
    · refine mean_le _ fun w _ => ?_
      have same {b} (m : Valid P step view opens fits z b) : update T y (some w) b = T b := update_of_ne (fun c : b = y => v (c ▸ m)) ..
      have g' : Sound step view opens fits z (update T y (some w)) := ⟨g.1, fun b b' ne m m' => by rw [same m, same m']; exact g.2 b b' ne m m'⟩
      have e' : named step view opens fits z (update T y (some w)) = named step view opens fits z T :=
        Set.ext fun b => and_congr_right fun m => by rw [same m]
      simp only [potential, if_pos f, if_pos g, if_pos g', e', le_refl]
    have all : {y | Valid P step view opens fits z y}.encard ≤ r := by
      rw [← (inj one g.1).encard_image]
      refine le_trans (Set.encard_le_encard ?_) f
      exact fun s ⟨b, m, e⟩ => ⟨b, e, m⟩
    have fin : (named step view opens fits z T).Finite := (Set.finite_of_encard_le_coe all).subset fun _ m => m.1
    have out : y ∉ named step view opens fits z T := fun m => m.2 e
    have lt : (named step view opens fits z T).ncard < r := by
      have := (Set.encard_le_encard (Set.insert_subset v fun _ m => m.1 : insert y (named step view opens fits z T) ⊆ _)).trans all
      rw [Set.encard_insert_of_notMem out, ← fin.cast_ncard_eq] at this
      exact_mod_cast this
    let B : Set W := (fun b => (T b).getD (Classical.arbitrary W)) '' named step view opens fits z T
    rw [potential, if_pos f, if_pos g]
    refine le_min (mean_le_one _ fun _ => potential_le _) ?_
    refine (mean_le_add_bad _ (B := (· ∈ B)) (g' := fun _ => left W r ((named step view opens fits z T).ncard + 1)) (fun _ => potential_le _)
      fun w _ miss => ?_).trans ?_
    · have e' : named step view opens fits z (update T y (some w)) = insert y (named step view opens fits z T) := Set.ext fun b => by
        by_cases c : b = y
        · subst c; simp [named, v]
        · simp [named, c]
      have hit {b} (m : Valid P step view opens fits z b) (c : T b = some w) : False := miss ⟨b, ⟨m, by simp [c]⟩, by simp [c]⟩
      have g' : Sound step view opens fits z (update T y (some w)) := ⟨g.1, fun b b' ne m m' n c => by
        by_cases a : b = y
        · subst a; rw [update_self, update_of_ne ne.symm] at c; exact hit m' c.symm
        · rw [update_of_ne a] at n c
          by_cases a' : b' = y
          · subst a'; rw [update_self] at c; exact hit m c
          · rw [update_of_ne a'] at c; exact g.2 b b' ne m m' n c⟩
      simp only [potential, if_pos f, if_pos g', e', Set.ncard_insert_of_notMem out fin]
      exact min_le_right ..
    · rw [mean_const, ← left_succ lt]
      exact add_le_add_right (mean_unif_set B _ ((Set.encard_image_le ..).trans fin.cast_ncard_eq.ge)) _
theorem run (Z : Prog (Call P ⊕ Y) (Two (Call.Ans P) fun _ => W) β) {q n h : ℕ} (hq : Z.Calls (· matches .inl (.G _)) q)
    (hn : Z.Calls (fun | .inl (.G _) => false | .inl _ => true | .inr _ => false) n) (hh : Z.Calls Sum.isRight h) (f : Fine z)
    (ht : sz z.com + (q + n * (P.N + 2) : ℕ) ≤ t) (hT : sz T + h ≤ H) :
    mean (lawWith (beside P) Z (z, T)) (fun x => potential step view opens fits r x.2) ≤ potential step view opens fits r (z, T) +
      ((q + n * (P.N + 2) : ℕ) * phi P t + n * (H / Fintype.card P.Rnd)) := by
  induction Z generalizing q n h z T with
  | ret a => exact (mean_pure ..).le.trans le_self_add
  | draw p k ih => exact (mean_bind ..).le.trans (mean_le _ fun b _ => ih b (hq b) (hn b) (hh b) f ht hT)
  | ask x k ih =>
    refine (mean_bind ..).le.trans ?_
    rcases x with x | y
    · obtain ⟨q', n', e, en, a, b⟩ : ∃ q' n', q + n * (P.N + 2) = q' + n' * (P.N + 2) + Tosses.weight x ∧ n = n' + (isStep x).toNat ∧
          (∀ r, (k r).Calls (· matches .inl (.G _)) q') ∧ ∀ r, (k r).Calls (fun | .inl (.G _) => false | .inl _ => true | .inr _ => false) n' := by
        cases x
        case G =>
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q from hq.1)
          exact ⟨q, n, by simp only [Tosses.weight]; omega, rfl, hq.2, hn.2⟩
        all_goals
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hn.1)
          exact ⟨q, n, by simp only [Tosses.weight, Nat.succ_mul]; omega, rfl, hq.2, hn.2⟩
      have w : sz z.com + Tosses.weight x ≤ t := le_trans (by rw [e]; gcongr; exact Nat.le_add_left ..) ht
      have s := acts_host (step := step) (view := view) (opens := opens) (fits := fits) (S := ∅) (H := 0) x f w (by simp)
      refine (mean_mono _ (g' := fun y => potential step view opens fits r y.2 + ((q' + n' * (P.N + 2) : ℕ) * phi P t + n' * (H / Fintype.card P.Rnd)))
        fun y hy => ?_).trans ?_
      · obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        refine ih _ (a _) (b _) (hh.2 _) (s.keeps c hc).1 (le_trans ?_ ht) hT
        rw [e, Nat.cast_add _ (Tosses.weight x), add_comm _ (Tosses.weight x : ℕ∞), ← add_assoc]
        exact add_le_add_left (s.keeps c hc).2.2 _
      · rw [mean_add_const]
        refine (add_le_add_left (step_toss x f w (le_self_add.trans hT)) _).trans_eq ?_
        rw [e, en]; push_cast; ring
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from hh.1)
      refine (mean_mono _ (g' := fun y => potential step view opens fits r y.2 + ((q + n * (P.N + 2) : ℕ) * phi P t + n * (H / Fintype.card P.Rnd)))
        fun c hc => ?_).trans ?_
      · obtain ⟨c, hc', rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
        refine ih (h := h) _ (hq.2 _) (hn.2 _) (hh.2 _) f ht (le_trans ?_ hT)
        rw [Nat.cast_add, add_comm (h : ℕ∞), ← add_assoc]
        exact add_le_add_left (sz_value hc') _
      · rw [mean_add_const]
        exact add_le_add_left (step_name one y) _
end Marked
open Common Marked MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open scoped ENNReal
theorem points : Points := fun P Y W β _ _ step view opens fits Z T r q n h h' one hq hn hh hT => by
  have main := run (r := r) (z := .init P) (T := T) (t := q + n * (P.N + 2)) (H := h + h') one Z hq hn hh (fun _ _ _ e => nomatch e)
    (by rw [show (State.init P).com = fun _ => none from rfl, sz_none, zero_add]) (by rw [Nat.cast_add, add_comm]; exact add_le_add_right hT _)
  refine (mean_mono _ fun x _ => ?_).trans (main.trans ?_)
  · by_cases c : Clash P step view opens fits r x.2.1 x.2.2
    · obtain ⟨f, y, y', ne, v, v', a, b⟩ := c
      exact (ind_le_one _).trans ((if_pos f).trans (if_neg fun g => g.2 y y' ne v v' a b)).ge
    · exact (ind_neg c).le.trans zero_le
  · have e : named step view opens fits (.init P) T = ∅ := Set.eq_empty_of_forall_notMem fun y ⟨⟨_, _, _, _, o, _⟩, _⟩ => nomatch o
    have a : potential step view opens fits r (.init P, T) ≤ r ^ 2 / (2 * Fintype.card W) := by
      unfold potential
      split_ifs with f g
      · rw [e, Set.ncard_empty]; exact (min_le_right ..).trans left_zero
      · exact absurd ⟨fun ⟨_, _, _, _, _, _, _, _, o, _⟩ => (nomatch o), fun _ _ _ ⟨_, _, _, _, o, _⟩ => (nomatch o)⟩ g
      · exact zero_le
    rw [add_assoc]
    refine add_le_add a (le_of_eq ?_)
    rw [phi, add_comm]
    push_cast
    simp only [div_eq_mul_inv]; ring

end Glaze.Game.OnKeys
