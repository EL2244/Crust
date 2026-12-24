import Gyre.Async.Statement.Plan.Numbering

namespace Gyre.Async.Plan

variable {P A : Type}

def In (p a n : ℕ) : Prop := a ≤ p ∧ p < a + n

theorem pair_inj {a u a' u' C : ℕ} (h : a * C + u = a' * C + u') (hu : u < C) (hu' : u' < C) : a = a' ∧ u = u' := by
  have e : ∀ {a u : ℕ}, u < C → (a * C + u) / C = a := fun {a u} hu => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, Nat.zero_add]
  have h1 : a = a' := by rw [← e (a := a) hu, h, e hu']
  subst h1
  exact ⟨rfl, by omega⟩

theorem pair_lt {a u N C : ℕ} (ha : a < N) (hu : u < C) : a * C + u < N * C := by
  have : (a + 1) * C ≤ N * C := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul] at this
  omega

theorem turn_inj {p a i i' n : ℕ} (h : In p (a + i * n) n) (h' : In p (a + i' * n) n) : i = i' :=
  (pair_inj (u := p - (a + i * n)) (u' := p - (a + i' * n)) (C := n) (by have := h.1; have := h'.1; omega)
    (by have := h.1; have := h.2; omega) (by have := h'.1; have := h'.2; omega)).1

theorem turn_lt {p a i N n : ℕ} (h : In p (a + i * n) n) (hi : i < N) : In p a (N * n) := by
  have := pair_lt (u := p - (a + i * n)) (C := n) hi (by have := h.1; have := h.2; omega)
  exact ⟨by have := h.1; omega, by have := h.1; omega⟩

theorem before_succ (size : ℕ → ℕ) (k : ℕ) : before size (k + 1) = before size k + size k := by
  simp [before, List.range_succ]

theorem before_le (size : ℕ → ℕ) {k N : ℕ} (h : k < N) : before size k + size k ≤ before size N := by
  induction h with
  | refl => rw [before_succ]
  | step _ ih => rw [before_succ]; omega

theorem before_inj {size : ℕ → ℕ} {p a k k' : ℕ} (h : In p (a + before size k) (size k))
    (h' : In p (a + before size k') (size k')) : k = k' := by
  rcases lt_trichotomy k k' with hk | hk | hk
  · have := before_le size hk; have := h.2; have := h'.1; omega
  · exact hk
  · have := before_le size hk; have := h'.2; have := h.1; omega

theorem before_mono {size size' : ℕ → ℕ} (h : ∀ k, size k ≤ size' k) : ∀ N, before size N ≤ before size' N
  | 0 => le_rfl
  | N + 1 => by rw [before_succ, before_succ]; exact Nat.add_le_add (before_mono h N) (h N)

theorem le_cdiv_mul (x : ℕ) {y : ℕ} (hy : 0 < y) : x ≤ cdiv x y * y := by
  have h1 := Nat.div_add_mod (x + y - 1) y
  have h2 := Nat.mod_lt (x + y - 1) hy
  rw [cdiv, Nat.mul_comm]
  omega

theorem le_two_pow_lg (x : ℕ) : x ≤ 2 ^ lg x := by
  unfold lg
  split_ifs with h
  · simpa using h
  · exact Nat.le_of_pred_lt Nat.lt_log2_self

theorem two_pow_lt_of_lt_lg {x n : ℕ} (h : n < lg x) : 2 ^ n < x := by
  unfold lg at h
  split_ifs at h with h1
  · omega
  · have := (Nat.le_log2 (n := x - 1) (k := n) (by omega)).1 (by omega)
    omega

theorem rank_lt {s : Sid P A} {j : ℕ} (hj : j ∈ s.members) : rank s j < s.m := List.idxOf_lt_length_of_mem hj

theorem rank_inj {s : Sid P A} {j j' : ℕ} (hj : j ∈ s.members) (h : rank s j = rank s j') : j = j' :=
  (List.idxOf_inj hj).1 h

theorem placeIn_inj {b b' Y p p' : ℕ} (h : placeIn b Y p = placeIn b' Y p') : p = p' := by
  simp only [placeIn, Prod.mk.injEq] at h
  rw [← Nat.div_add_mod p Y, ← Nat.div_add_mod p' Y, h.2.1, h.2.2]

theorem placeLater_inj {L Y2 Y3 p p' : ℕ} (h : placeLater L Y2 Y3 p = placeLater L Y2 Y3 p') : p = p' := by
  unfold placeLater at h
  split_ifs at h with h1 h2 h2
  · exact placeIn_inj h
  · simp [placeIn] at h
  · simp [placeIn] at h
  · have := placeIn_inj h; omega

theorem placeLater_ge (L Y2 Y3 p : ℕ) : 2 ≤ (placeLater L Y2 Y3 p).1 := by
  unfold placeLater
  split_ifs <;> simp [placeIn]

theorem mem_inTurn {place : ℕ → ℕ × ℕ × ℕ} {a n : ℕ} {q : ℕ × ℕ × ℕ} :
    q ∈ inTurn place a n ↔ ∃ p, In p a n ∧ place p = q := by
  simp only [inTurn, List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, e⟩ => ⟨a + i, ⟨by omega, by omega⟩, e⟩,
    fun ⟨p, hp, e⟩ => ⟨p - a, by have := hp.1; have := hp.2; omega, by rw [Nat.add_sub_cancel' hp.1, e]⟩⟩

namespace Sizes

variable {z : Sizes P A} {s : Sid P A} {τ p : ℕ} {pr : Bool}

theorem nu_in {k i : ℕ} (hu : z.Live1 s τ pr (.nu k i)) (hp : In p (z.start1 s τ pr (.nu k i)) (z.e s)) :
    In p (z.own s τ + before (z.size1 s τ pr) k) (z.size1 s τ pr k) := by
  obtain ⟨-, hm, h1, h2⟩ := hu
  rw [size1, if_pos hm]
  exact turn_lt hp (by omega)

theorem mask1_in {k j n : ℕ} (hu : z.Live1 s τ pr (.mask k j n)) (hp : In p (z.start1 s τ pr (.mask k j n)) (z.e s)) :
    In p (z.own s τ + before (z.size1 s τ pr) k) (z.size1 s τ pr k) := by
  obtain ⟨-, hm, hpr, hj, hn⟩ := hu
  rw [size1, if_pos hm, if_pos hpr]
  exact turn_lt hp (Nat.add_lt_add_left (pair_lt (rank_lt hj) hn) _)

theorem coef_in {k g : ℕ} (hu : z.Live1 s τ pr (.coef k g)) (hp : In p (z.start1 s τ pr (.coef k g)) (z.clen k)) :
    In p (z.h0 s + (g - 1) * z.width s) (z.width s) := by
  have := before_le z.clen hu.2.1
  have h1 := hp.1
  have h2 := hp.2
  simp only [start1] at h1 h2
  exact ⟨by omega, by unfold width at *; omega⟩

theorem coef_all {k g : ℕ} (hu : z.Live1 s τ pr (.coef k g)) (hp : In p (z.start1 s τ pr (.coef k g)) (z.clen k)) :
    In p (z.h0 s) (s.d' * z.width s) := turn_lt (coef_in hu hp) (by have := hu.2.2.1; have := hu.2.2.2; omega)

theorem part1 {u : Use1} (hu : z.Live1 s τ pr u) (hp : In p (z.start1 s τ pr u) (z.count1 s u)) :
    match u with
    | .attemptNo _ => s.hd.kind = .sign ∧ p < z.own s τ
    | .head => s.hd.kind ≠ .sign ∧ p < z.h0 s ∧ p < z.own s τ
    | .coef .. => s.hd.kind ≠ .sign ∧ In p (z.h0 s) (s.d' * z.width s) ∧ p < z.own s τ
    | .bits => s.hd.kind ≠ .sign ∧ z.h0 s + s.d' * z.width s ≤ p ∧ p < z.own s τ
    | .nu k _ | .mask k .. => k < z.nsteps s ∧ In p (z.own s τ + before (z.size1 s τ pr) k) (z.size1 s τ pr k) := by
  cases u with
  | attemptNo r =>
    have := turn_lt (a := 0) (N := τ) (by simpa [start1, count1] using hp) hu.2
    exact ⟨hu.1, by rw [own, if_pos hu.1]; simpa using this.2⟩
  | head =>
    have := hp.2
    simp only [start1, count1] at this
    exact ⟨hu, by omega, by rw [own, if_neg hu]; omega⟩
  | coef k g =>
    have := coef_all hu hp
    exact ⟨hu.1, this, by rw [own, if_neg hu.1]; have := this.2; omega⟩
  | bits => exact ⟨hu, hp.1, by rw [own, if_neg hu]; exact hp.2⟩
  | nu k i => exact ⟨hu.1, nu_in hu hp⟩
  | mask k j n => exact ⟨hu.1, mask1_in hu hp⟩

theorem apart1 {u u' : Use1} (hu : z.Live1 s τ pr u) (hu' : z.Live1 s τ pr u')
    (hp : In p (z.start1 s τ pr u) (z.count1 s u)) (hp' : In p (z.start1 s τ pr u') (z.count1 s u')) : u = u' := by
  have h := part1 hu hp
  have h' := part1 hu' hp'
  cases u <;> cases u' <;> simp only [In] at h h' <;>
    first
    | rfl
    | exact absurd h.1 h'.1
    | exact absurd h'.1 h.1
    | (exfalso; omega)
    | skip
  · exact congrArg _ (turn_inj (a := 0) (by simpa [start1, count1] using hp) (by simpa [start1, count1] using hp'))
  · rename_i k g k' g'
    have hg := turn_inj (coef_in hu hp) (coef_in hu' hp')
    obtain rfl : g = g' := by have := hu.2.2.1; have := hu'.2.2.1; omega
    rw [before_inj hp hp']
  · obtain rfl := before_inj h.2 h'.2
    have := turn_inj hp hp'
    have := hu.2.2.1
    have := hu'.2.2.1
    congr 1
    omega
  · obtain rfl := before_inj h.2 h'.2
    have := turn_inj hp hp'
    have := hu.2.2.1
    have := hu.2.2.2
    omega
  · obtain rfl := before_inj h.2 h'.2
    have := turn_inj hp hp'
    have := hu'.2.2.1
    have := hu'.2.2.2
    omega
  · obtain rfl := before_inj h.2 h'.2
    obtain ⟨e1, rfl⟩ := pair_inj (Nat.add_left_cancel (turn_inj hp hp')) hu.2.2.2.2 hu'.2.2.2.2
    rw [rank_inj hu.2.2.2.1 e1]

theorem below1 {u : Use1} (hu : z.Live1 s τ pr u) (hp : In p (z.start1 s τ pr u) (z.count1 s u)) :
    p < z.need1 s τ pr := by
  have h := part1 hu hp
  unfold need1
  cases u <;> simp only [In] at h <;> first | omega | (have := before_le (z.size1 s τ pr) h.1; omega)

theorem need1_proved (z : Sizes P A) (s : Sid P A) (τ : ℕ) (pr : Bool) : z.need1 s τ pr ≤ z.need1 s τ true := by
  refine Nat.add_le_add_left (before_mono (fun k => ?_) _) _
  unfold size1
  cases pr <;> split_ifs <;> first | exact le_rfl | exact Nat.mul_le_mul_right _ (by omega) | simp at *

theorem allowed_yield {η : Shape} (h : Allowed s η) : 0 < s.t - s.f ∧ s.t - s.f ≤ η.eta := by
  obtain ⟨hf, x, hx, he, -⟩ := h
  have := (Finset.mem_Icc.1 (Finset.mem_product.1 hx).1).1
  omega

theorem one_fits {η : Shape} (h : Allowed s η) (hs : s.hd.kind = .sign) :
    z.need1 s 1 η.proved ≤ z.rows1 s * η.eta := by
  obtain ⟨h0, h1⟩ := allowed_yield h
  calc z.need1 s 1 η.proved ≤ z.need1 s 1 true := need1_proved ..
    _ ≤ cdiv (z.need1 s 1 true) (s.t - s.f) * (s.t - s.f) := le_cdiv_mul _ h0
    _ ≤ z.rows1 s * η.eta := Nat.mul_le_mul (by rw [rows1, if_pos hs]; exact le_max_right _ _) h1

theorem need1_le {η : Shape} (h : Allowed s η) : z.need1 s (z.tau s η) η.proved ≤ z.rows1 s * η.eta := by
  by_cases hs : s.hd.kind = .sign
  · rw [tau, if_pos ⟨hs, h⟩]
    exact Nat.findGreatest_spec (P := fun τ => z.need1 s τ η.proved ≤ z.rows1 s * η.eta) (by omega) (one_fits h hs)
  · obtain ⟨h0, h1⟩ := allowed_yield h
    rw [tau, if_neg fun h => hs h.1]
    calc z.need1 s 0 η.proved ≤ z.need1 s 0 true := need1_proved ..
      _ ≤ cdiv (z.need1 s 0 true) (s.t - s.f) * (s.t - s.f) := le_cdiv_mul _ h0
      _ ≤ z.rows1 s * η.eta := Nat.mul_le_mul (by rw [rows1, if_neg hs]) h1

theorem tau_le (z : Sizes P A) (s : Sid P A) (η : Shape) : z.tau s η ≤ z.tauMax s := by
  unfold tau
  split_ifs with h
  · obtain ⟨hs, -, x, hx, e1, e2⟩ := h
    rw [tauMax, if_pos hs, e1, e2]
    exact Finset.le_sup (f := fun x : ℕ × ℕ => z.most s (x.1 - s.f) (decide (x.2 ≤ 3 * s.f))) hx
  · exact Nat.zero_le _

theorem len_le_cM (z : Sizes P A) (s : Sid P A) (τ k : ℕ) :
    z.len s τ k ≤ 2 ^ (lg (z.cols s τ k) + lg (s.f + 1)) := by
  rw [pow_add]
  exact (le_cdiv_mul _ s.f.succ_pos).trans (Nat.mul_le_mul (le_two_pow_lg _) (le_two_pow_lg _))

def _root_.Gyre.Async.Plan.Use2.step : Use2 → ℕ
  | .zero k .. | .mu k .. | .mask k .. => k

theorem part2 {u : Use2} (hu : z.Live2 s τ u) (hp : In p (z.start2 s τ u) (z.count2 s u)) :
    match u with
    | .zero k .. => In p (before (z.size2 s τ) k) (s.f * s.f * z.cols s τ k)
    | .mu k .. | .mask k .. =>
      In p (before (z.size2 s τ) k + s.f * s.f * z.cols s τ k) (s.m * z.perMember s τ k * z.e s) := by
  cases u with
  | zero k u g i =>
    obtain ⟨-, -, hu, g1, g2, i1, i2⟩ := hu
    have := pair_lt (pair_lt (show g - 1 < s.f by omega) (show i - 1 < s.f by omega)) hu
    have h1 := hp.1
    have h2 := hp.2
    simp only [start2, count2] at h1 h2
    exact ⟨by omega, by omega⟩
  | mu k j g => exact turn_lt hp (pair_lt (rank_lt hu.2.2.1) (by have := hu.2.2.2; unfold perMember; omega))
  | mask k j n => exact turn_lt hp (pair_lt (rank_lt hu.2.2.1) (by have := hu.2.2.2; unfold perMember; omega))

theorem block2 {u : Use2} (hu : z.Live2 s τ u) (hp : In p (z.start2 s τ u) (z.count2 s u)) :
    u.step < z.nsteps s ∧ In p (0 + before (z.size2 s τ) u.step) (z.size2 s τ u.step) := by
  have h := part2 hu hp
  cases u <;> refine ⟨hu.1, ?_⟩ <;> simp only [Use2.step, size2.eq_1 z s τ, if_pos hu.2.1, In] at h ⊢ <;> omega

theorem apart2 {u u' : Use2} (hu : z.Live2 s τ u) (hu' : z.Live2 s τ u')
    (hp : In p (z.start2 s τ u) (z.count2 s u)) (hp' : In p (z.start2 s τ u') (z.count2 s u')) : u = u' := by
  have hk := before_inj (block2 hu hp).2 (block2 hu' hp').2
  have h := part2 hu hp
  have h' := part2 hu' hp'
  cases u <;> cases u' <;> simp only [Use2.step] at hk <;> subst hk <;> simp only [In] at h h' <;>
    first
    | (exfalso; omega)
    | skip
  · obtain ⟨-, -, hu, g1, g2, i1, i2⟩ := hu
    obtain ⟨-, -, hu', g1', g2', i1', i2'⟩ := hu'
    simp only [In, start2, count2] at hp hp'
    obtain ⟨e1, rfl⟩ := pair_inj (Nat.add_left_cancel (hp.1.antisymm (by omega) |>.trans
      (hp'.1.antisymm (by omega)).symm)) hu hu'
    obtain ⟨e2, e3⟩ := pair_inj e1 (by omega) (by omega)
    congr 1 <;> omega
  · obtain ⟨e1, rfl⟩ := pair_inj (turn_inj hp hp') (by have := hu.2.2.2; unfold perMember; omega)
      (by have := hu'.2.2.2; unfold perMember; omega)
    rw [rank_inj hu.2.2.1 e1]
  · have := (pair_inj (turn_inj hp hp') (by have := hu.2.2.2; unfold perMember; omega)
      (by have := hu'.2.2.2; unfold perMember; omega)).2
    have := hu.2.2.2
    omega
  · have := (pair_inj (turn_inj hp hp') (by have := hu.2.2.2; unfold perMember; omega)
      (by have := hu'.2.2.2; unfold perMember; omega)).2
    have := hu'.2.2.2
    omega
  · obtain ⟨e1, e2⟩ := pair_inj (turn_inj hp hp') (by have := hu.2.2.2; unfold perMember; omega)
      (by have := hu'.2.2.2; unfold perMember; omega)
    rw [rank_inj hu.2.2.1 e1, Nat.add_left_cancel e2]

theorem belowSalt {u : Use2} (hu : z.Live2 s τ u) (hp : In p (z.start2 s τ u) (z.count2 s u)) : p < z.saltAt s τ := by
  obtain ⟨h1, h2⟩ := block2 hu hp
  have := before_le (z.size2 s τ) h1
  have := h2.2
  unfold saltAt
  omega

theorem below2 {u : Use2} (hu : z.Live2 s τ u) (hp : In p (z.start2 s τ u) (z.count2 s u)) : p < z.need2 s τ :=
  (belowSalt hu hp).trans_le (Nat.le_add_right _ _)

theorem rest_le {y1 y2 : Shape} {Y : ℕ} (h0 : 0 < s.t - s.f) (hY : s.t - s.f ≤ Y) :
    z.need2 s (z.tau s y1) - z.rows2 s y1 * y2.eta ≤ z.rows3 s y1 y2 * Y :=
  (le_cdiv_mul _ h0).trans (Nat.mul_le_mul_left _ hY)

end Sizes

end Gyre.Async.Plan
