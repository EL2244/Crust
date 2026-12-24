import LowerBounds.Looks.Proof.Basic
/-! # The windows of a set -/
namespace LowerBounds.Looks
open Finset

variable {N h : ℕ} {Z : Finset (Fin N)}

theorem wrap {x s z : ℕ} (hx : x < z) (hs : s < z) : (x + z - s) % z = if s ≤ x then x - s else x + z - s := by
  split_ifs with c
  · rw [show x + z - s = x - s + z by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem card_run {s z : ℕ} (hs : s < z) (hh : h ≤ z) : #{x ∈ range z | (x + z - s) % z < h} = h := by
  conv_rhs => rw [← card_range h]
  refine card_nbij' (fun x => (x + z - s) % z) (fun y => if y + s < z then y + s else y + s - z) (fun x hx => ?_) (fun y hy => ?_)
    (fun x hx => ?_) fun y hy => ?_
  all_goals simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at *
  · exact hx.2
  · rw [wrap (by split_ifs <;> omega) hs]; split_ifs <;> omega
  · rw [wrap hx.1 hs]; split_ifs <;> omega
  · rw [wrap (by split_ifs <;> omega) hs]; split_ifs <;> omega

theorem card_starts {x z : ℕ} (hx : x < z) (hh : h ≤ z) : #{a ∈ range z | (x + z - a) % z < h} = h := by
  conv_rhs => rw [← card_range h]
  refine card_nbij' (fun a => (x + z - a) % z) (fun y => (x + z - y) % z) (fun a ha => ?_) (fun y hy => ?_)
    (fun a ha => ?_) fun y hy => ?_
  all_goals simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at *
  · exact ha.2
  · rw [wrap hx (s := y) (by omega), wrap hx (by split_ifs <;> omega)]; split_ifs <;> omega
  · rw [wrap hx ha.1, wrap hx (by split_ifs <;> omega)]; split_ifs <;> omega
  · rw [wrap hx (s := y) (by omega), wrap hx (by split_ifs <;> omega)]; split_ifs <;> omega

/-- The place of a member. -/
def rank (Z : Finset (Fin N)) (p : Fin N) : ℕ := #{q ∈ Z | q < p}

theorem rank_lt {p : Fin N} (hp : p ∈ Z) : rank Z p < #Z :=
  card_lt_card ⟨filter_subset _ _, fun c => lt_irrefl p (mem_filter.1 (c hp)).2⟩

theorem rank_injOn : Set.InjOn (rank Z) Z := by
  have mono : ∀ p ∈ Z, ∀ q, p < q → rank Z p < rank Z q := fun p hp q hpq =>
    card_lt_card ⟨fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hpq⟩,
      fun c => lt_irrefl p (mem_filter.1 (c (mem_filter.2 ⟨hp, hpq⟩))).2⟩
  intro p hp q hq e
  rcases lt_trichotomy p q with c | c | c
  exacts [absurd e (mono p hp q c).ne, c, absurd e (mono q hq p c).ne']

theorem image_rank : Z.image (rank Z) = range #Z :=
  eq_of_subset_of_card_le (fun x hx => by obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact mem_range.2 (rank_lt hp))
    (by rw [card_range, card_image_of_injOn rank_injOn])

theorem card_rank (P : ℕ → Prop) [DecidablePred P] : #{p ∈ Z | P (rank Z p)} = #{x ∈ range #Z | P x} := by
  rw [← image_rank, filter_image, card_image_of_injOn (rank_injOn.mono fun p hp => (mem_filter.1 hp).1)]

/-- The run that starts at the place `s`. -/
def run (h : ℕ) (Z : Finset (Fin N)) (s : ℕ) : Finset (Fin N) := {p ∈ Z | (rank Z p + #Z - s) % #Z < h}

theorem windows_eq (c : h < #Z) : windows h Z = (range (#Z / (#Z).gcd h)).image fun a => run h Z (a * (#Z).gcd h) :=
  if_neg (not_le.2 c)

theorem run_inj (h1 : 1 ≤ h) (c : h < #Z) {s s' : ℕ} (hs : s < #Z) (hs' : s' < #Z) (e : run h Z s = run h Z s') : s = s' := by
  have key : ∀ x < #Z, ((x + #Z - s) % #Z < h ↔ (x + #Z - s') % #Z < h) := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (image_rank ▸ mem_range.2 hx : x ∈ Z.image (rank Z))
    simpa [run, hp] using congrArg (p ∈ ·) e
  have a := key s hs
  have b := key (if s = 0 then #Z - 1 else s - 1) (by split_ifs <;> omega)
  rw [wrap hs hs, wrap hs hs'] at a
  rw [wrap (by split_ifs <;> omega) hs, wrap (by split_ifs <;> omega) hs'] at b
  split_ifs at a b <;> omega

theorem start_lt (c : h < #Z) {a : ℕ} (ha : a ∈ range (#Z / (#Z).gcd h)) : a * (#Z).gcd h < #Z := by
  have pos : 0 < (#Z).gcd h := Nat.gcd_pos_of_pos_left _ (by omega)
  conv_rhs => rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left (#Z) h)]
  exact Nat.mul_lt_mul_of_pos_right (mem_range.1 ha) pos

theorem starts_injOn (h1 : 1 ≤ h) (c : h < #Z) :
    Set.InjOn (fun a => run h Z (a * (#Z).gcd h)) (range (#Z / (#Z).gcd h)) := fun _ ha _ ha' e =>
  Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ (by omega)) (run_inj h1 c (start_lt c ha) (start_lt c ha') e)

theorem card_windows (h1 : 1 ≤ h) (Z : Finset (Fin N)) : #(windows h Z) = ω h #Z := by
  unfold ω
  split_ifs with c
  · rw [windows, if_pos c, card_singleton]
  · rw [windows_eq (not_le.1 c), card_image_of_injOn (starts_injOn h1 (not_le.1 c)), card_range]

theorem mem_windows {H : Finset (Fin N)} (hH : H ∈ windows h Z) : H ⊆ Z ∧ #H = min #Z h := by
  by_cases c : #Z ≤ h
  · rw [windows, if_pos c, mem_singleton] at hH
    exact ⟨hH.le, by rw [hH, min_eq_left c]⟩
  · rw [windows_eq (not_le.1 c)] at hH
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hH
    refine ⟨filter_subset _ _, ?_⟩
    rw [run, card_rank fun x => (x + #Z - a * (#Z).gcd h) % #Z < h, card_run (start_lt (not_le.1 c) ha) (by omega),
      min_eq_right (by omega)]

theorem card_holding (h1 : 1 ≤ h) {p : Fin N} (hp : p ∈ Z) : #{H ∈ windows h Z | p ∈ H} = κ h #Z := by
  unfold κ
  split_ifs with c
  · rw [windows, if_pos c, filter_singleton, if_pos hp, card_singleton]
  · have c' := not_le.1 c
    rw [windows_eq c', filter_image, card_image_of_injOn ((starts_injOn h1 c').mono fun a ha => (mem_filter.1 ha).1)]
    have pos : 0 < (#Z).gcd h := Nat.gcd_pos_of_pos_left _ (by omega)
    have x := rank_lt hp
    simp only [run, mem_filter, hp, true_and]
    obtain ⟨z, hz⟩ := Nat.gcd_dvd_left (#Z) h
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (#Z) h
    generalize (#Z).gcd h = d at *
    generalize rank Z p = r at *
    rw [hz] at x c' ⊢
    subst hk
    rw [Nat.mul_div_cancel_left _ pos, Nat.mul_div_cancel_left _ pos]
    refine (congrArg card (filter_congr fun a _ => ?_)).trans
      (card_starts (h := k) (x := r / d) (z := z) ((Nat.div_lt_iff_lt_mul pos).2 (by rwa [mul_comm]))
        (Nat.lt_of_mul_lt_mul_left c').le)
    rw [mul_comm d k, ← Nat.div_lt_iff_lt_mul pos, Nat.mod_mul_right_div_self, mul_comm a, Nat.sub_mul_div, Nat.add_mul_div_left _ _ pos]

end LowerBounds.Looks
