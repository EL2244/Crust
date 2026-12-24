import Refine.Gyre.Proof.Draws
/-! # The factors of the rounding, coefficient by coefficient -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (held twoBits cell)

section Coefficient
variable (d : Fq) (u b G : ℕ → Fq)
def cmpAt (f : ℕ → ℕ → Prop) (j : ℕ) : Fq := twoBits (f (cell d / 2 ^ (2 * j + 1) % 4)) (b (2 * j + 10)) (b (2 * j + 9)) (G (3 + j))
def sameAt (i : ℕ) : Fq := 1 - u i - b i + 2 • G (i - 1)
def signAt (i k : ℕ) : Fq := b i - u i + G k
def wrapAt (j k : ℕ) : Fq := cmpAt d b G (· < ·) j + G k
/-- The two factors of group `g`, from the products `G` of earlier groups. -/
def fac : ℕ → Fq × Fq
  | 10 => (cmpAt d b G (· = ·) 0, if cell d % 2 = 0 then 1 else b 8)
  | 11 => (cmpAt d b G (· = ·) 4, cmpAt d b G (· < ·) 3) | 12 => (cmpAt d b G (· = ·) 4, cmpAt d b G (· = ·) 3)
  | 13 => (cmpAt d b G (· = ·) 6, cmpAt d b G (· < ·) 5) | 14 => (cmpAt d b G (· = ·) 6, cmpAt d b G (· = ·) 5)
  | 15 => (sameAt u b G 1, b 0 - u 0)
  | 16 => (cmpAt d b G (· = ·) 1, wrapAt d b G 0 10) | 17 => (sameAt u b G 2, signAt u b G 1 15)
  | 18 => (cmpAt d b G (· = ·) 2, wrapAt d b G 1 16) | 19 => (sameAt u b G 3, signAt u b G 2 17)
  | 20 => (G 12, wrapAt d b G 2 18) | 21 => (signAt u b G 3 19, signAt u b G 3 19)
  | 22 => (G 14, wrapAt d b G 4 11 + G 20) | 23 => (1 - G 21, 1 - (wrapAt d b G 6 13 + G 22))
  | g => if g < 3 then (u (g + 1), b (g + 1)) else (b (2 * g + 4), b (2 * g + 3))
/-- The first group of the round that holds group `g`. -/
def start (g : ℕ) : ℕ := if g < 10 then 0 else if g < 16 then 10 else if g < 22 then g / 2 * 2 else g
end Coefficient

/-- What an attempt holds from round 4 on: the bits `β`, the kept slots, and the products of the first `g` groups. -/
structure Mid (s : circuit.Attempt) (β : ℕ → Fq) (slot : ℕ → ℕ) (ub : ℕ) (g : ℕ) (G : ℕ → ℕ → Fq) (d : ℕ → Fq) : Prop where
  at_u : s.at.u_bits.val = ub
  low : 65090 ≤ ub ∧ ub < 2 ^ 20
  bits : Reads s.bits.val (ub + 6144) β
  kept : ∃ L, Rust.nats s.kept.val = L ∧ 2816 ≤ L.length ∧ ∀ c < 2816, L.getD c 0 = 23 * slot c ∧ slot c < 2830
  groups : Has s.groups.val (g * 1536) fun j => G (j / 1536) (j % 1536)
  most : g ≤ 24
  d : 10 ≤ g → Has s.ready.d.val 1536 d
variable {s : circuit.Attempt} {β d : ℕ → Fq} {slot : ℕ → ℕ} {ub g : ℕ} {G : ℕ → ℕ → Fq} {c i j k : Usize}
/-- Bit `i` of `u` and of `R` at coefficient `c`. -/
abbrev uAt (β : ℕ → Fq) (ub c i : ℕ) : Fq := β (ub + 4 * c + i)
abbrev bAt (β : ℕ → Fq) (slot : ℕ → ℕ) (c i : ℕ) : Fq := β (23 * slot (1280 + c) + i)

theorem kept_spec {v : alloc.vec.Vec Usize} (h : ∃ L, Rust.nats v.val = L ∧ 2816 ≤ L.length ∧ ∀ c < 2816, L.getD c 0 = 23 * slot c ∧
    slot c < 2830) {k : ℕ} (e : c.val = k) (hc : k < 2816) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v c ⦃ x => x.val = 23 * slot k ∧ slot k < 2830 ⦄ := by
  obtain ⟨L, h1, h2, h3⟩ := h
  subst e
  exact spec_mono (read_index h1 (by omega)) fun x hx => ⟨hx.trans (h3 _ hc).1, (h3 _ hc).2⟩
theorem r_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) {n : ℕ} (e : i.val = n) (hi : n < 23) :
    circuit.Attempt.r s c i ⦃ x => Is x (bAt β slot c.val n) ⦄ := by
  unfold circuit.Attempt.r
  have := N1_val; have := h.low
  step as ⟨i1, e1⟩
  refine spec_bind (kept_spec h.kept (k := 1280 + c.val) (by omega) (by omega)) fun x hx => ?_
  step as ⟨i3, e3⟩
  exact read_vec h.bits (by omega) (by omega)
theorem u_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) {n : ℕ} (e : i.val = n) (hi : n < 4) :
    circuit.Attempt.u s c i ⦃ x => Is x (uAt β ub c.val n) ⦄ := by
  unfold circuit.Attempt.u
  have := h.at_u; have := h.low
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  exact read_vec h.bits (by omega) (by omega)
theorem group_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) {n : ℕ} (e : k.val = n) (hk : n < g) :
    circuit.Attempt.group s k c ⦃ x => Is x (G n c.val) ⦄ := by
  unfold circuit.Attempt.group
  have := N2_val; have := h.most
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_mono (read_vec h.groups.reads (k := n * 1536 + c.val) (by rw [e2, e1, e, N2_val]) (by nlinarith)) fun x hx => ?_
  rwa [show (n * 1536 + c.val) / 1536 = n by omega, show (n * 1536 + c.val) % 1536 = c.val by omega] at hx
theorem cell_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) (hg : 10 ≤ g) :
    circuit.Attempt.cell s c ⦃ x => x.val = cell (d c.val) ⦄ := by
  unfold circuit.Attempt.cell
  refine spec_bind (read_vec (h.d hg).reads rfl hc) fun x hx => ?_
  have := hx.1; have := Mldsa.Q_val
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e2, e1, cell, ← hx.val, Mldsa.Q_val]; rfl
theorem pair_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) (hg : 10 ≤ g) {n : ℕ} (e : j.val = n) (hj : n < 7) :
    circuit.Attempt.pair s j c ⦃ x y => Is x (cmpAt (d c.val) (bAt β slot c.val) (G · c.val) (· < ·) n) ∧
      Is y (cmpAt (d c.val) (bAt β slot c.val) (G · c.val) (· = ·) n) ⦄ := by
  unfold circuit.Attempt.pair
  refine spec_bind (cell_spec h hc hg) fun x hx => ?_
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3, _⟩
  step as ⟨w, ew⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  refine spec_bind (r_spec h hc (n := 2 * n + 10) (by omega) (by omega)) fun y hy => ?_
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  refine spec_bind (r_spec h hc (n := 2 * n + 9) (by omega) (by omega)) fun z hz => ?_
  step as ⟨i10, e10⟩
  refine spec_bind (group_spec h hc (n := 3 + n) (by omega) (by omega)) fun p hp => ?_
  have ed : w.val = cell (d c.val) / 2 ^ (2 * n + 1) % 4 := by
    rw [ew, e3, hx, Nat.shiftRight_eq_div_pow, show i2.val = 2 * n + 1 by omega]
  unfold cmpAt
  rw [← ed]
  exact compare_spec hy hz hp (by omega)
theorem same_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) (hg : 10 ≤ g) {n : ℕ} (e : i.val = n) (hi : 1 ≤ n ∧ n < 4) :
    circuit.Attempt.same s i c ⦃ x => Is x (sameAt (uAt β ub c.val) (bAt β slot c.val) (G · c.val) n) ⦄ := by
  unfold circuit.Attempt.same
  refine spec_bind (u_spec h hc e hi.2) fun _ h1 => spec_bind (sub_is is_one h1) fun _ h2 =>
    spec_bind (r_spec h hc e (by omega)) fun _ h3 => spec_bind (sub_is h2 h3) fun _ h4 => ?_
  step as ⟨i5, e5⟩
  exact spec_bind (group_spec h hc (n := n - 1) (by omega) (by omega)) fun _ h6 =>
    spec_bind (mul_is (is_nat 2#u32 2 rfl (by decide)) h6) fun _ h7 => spec_mono (add_is h4 h7) fun _ h8 =>
      h8.of_eq (by simp [sameAt])
theorem sign_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) {n m : ℕ} (e : i.val = n) (hi : n < 4) (e' : k.val = m) (hk : m < g) :
    circuit.Attempt.sign s i k c ⦃ x => Is x (signAt (uAt β ub c.val) (bAt β slot c.val) (G · c.val) n m) ⦄ := by
  unfold circuit.Attempt.sign
  exact spec_bind (r_spec h hc e (by omega)) fun _ h1 => spec_bind (u_spec h hc e hi) fun _ h2 => spec_bind (sub_is h1 h2) fun _ h3 =>
    spec_bind (group_spec h hc e' hk) fun _ h4 => add_is h3 h4
theorem wrap_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) (hg : 10 ≤ g) {n m : ℕ} (e : j.val = n) (hj : n < 7) (e' : k.val = m)
    (hk : m < g) : circuit.Attempt.wrap s j k c ⦃ x => Is x (wrapAt (d c.val) (bAt β slot c.val) (G · c.val) n m) ⦄ := by
  unfold circuit.Attempt.wrap
  refine spec_bind (pair_spec h hc hg e hj) ?_
  rintro ⟨x, y⟩ ⟨h1, -⟩
  exact spec_bind (group_spec h hc e' hk) fun _ h4 => add_is h1 h4
theorem factors_spec (h : Mid s β slot ub g G d) (hc : c.val < 1536) (hk : k.val < 24) (hg : start k.val ≤ g) :
    circuit.Attempt.factors s k c ⦃ x y => Is x (fac (d c.val) (uAt β ub c.val) (bAt β slot c.val) (G · c.val) k.val).1 ∧
      Is y (fac (d c.val) (uAt β ub c.val) (bAt β slot c.val) (G · c.val) k.val).2 ⦄ := by
  unfold circuit.Attempt.factors
  rw [if_pos (by scalar_tac)]
  split
  · have h2 : k.val ≤ 2 := by scalar_tac
    step as ⟨i, ei⟩
    refine spec_bind (u_spec h hc ei (by omega)) fun _ h1 => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (r_spec h hc e2 (by omega)) fun _ h3 => (spec_ok _).2 ?_
    generalize k.val = n at *
    interval_cases n <;> exact ⟨h1, h3⟩
  have h2 : 2 < k.val := by scalar_tac
  have P {j : Usize} {n : ℕ} (hg : 10 ≤ g) (e : j.val = n) (hj : n < 7) := pair_spec (j := j) h hc hg e hj
  split <;> rename_i e
  case h_15 =>
    have h9 : k.val < 10 := by
      by_contra h9
      clear P hg
      generalize k.val = n at *
      interval_cases n <;> simp_all
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    refine spec_bind (r_spec h hc (n := 2 * k.val + 4) (by omega) (by omega)) fun _ h1 => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (r_spec h hc (n := 2 * k.val + 3) (by omega) (by omega)) fun _ h3 => (spec_ok _).2 ?_
    generalize k.val = n at *
    interval_cases n <;> exact ⟨h1, h3⟩
  all_goals rw [e] at hg ⊢; simp only [start] at hg; norm_num at hg
  · refine spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨_, h1⟩ => spec_bind (cell_spec h hc hg) fun x hx => ?_
    step as ⟨w, ew⟩
    split
    · exact (spec_ok _).2 ⟨h1, is_one.of_eq (if_pos (by scalar_tac)).symm⟩
    · exact spec_bind (r_spec h hc rfl (by decide)) fun _ h3 => (spec_ok _).2 ⟨h1, h3.of_eq (if_neg (by scalar_tac)).symm⟩
  · exact spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨_, h1⟩ => spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨h3, _⟩ => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨_, h1⟩ => spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨_, h3⟩ => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨_, h1⟩ => spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨h3, _⟩ => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨_, h1⟩ => spec_bind (P hg rfl (by decide)) fun ⟨_, _⟩ ⟨_, h3⟩ => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (same_spec h hc hg rfl (by decide)) fun _ h1 => spec_bind (r_spec h hc rfl (by decide)) fun _ h3 =>
      spec_bind (u_spec h hc rfl (by decide)) fun _ h4 => spec_bind (sub_is h3 h4) fun _ h5 => (spec_ok _).2 ⟨h1, h5⟩
  · exact spec_bind (P (by omega) rfl (by decide)) fun ⟨_, _⟩ ⟨_, h1⟩ =>
      spec_bind (wrap_spec h hc (by omega) rfl (by decide) rfl (show 10 < g by omega)) fun _ h3 => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (same_spec h hc (by omega) rfl (by decide)) fun _ h1 =>
      spec_bind (sign_spec h hc rfl (by decide) rfl (show 15 < g by omega)) fun _ h3 => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (P (by omega) rfl (by decide)) fun ⟨_, _⟩ ⟨_, h1⟩ =>
      spec_bind (wrap_spec h hc (by omega) rfl (by decide) rfl (show 16 < g by omega)) fun _ h3 => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (same_spec h hc (by omega) rfl (by decide)) fun _ h1 =>
      spec_bind (sign_spec h hc rfl (by decide) rfl (show 17 < g by omega)) fun _ h3 => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (group_spec h hc rfl (show 12 < g by omega)) fun _ h1 =>
      spec_bind (wrap_spec h hc (by omega) rfl (by decide) rfl (show 18 < g by omega)) fun _ h3 => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (sign_spec h hc rfl (by decide) rfl (show 19 < g by omega)) fun _ h1 =>
      spec_bind (sign_spec h hc rfl (by decide) rfl (show 19 < g by omega)) fun _ h3 => (spec_ok _).2 ⟨h1, h3⟩
  · exact spec_bind (group_spec h hc rfl (show 14 < g by omega)) fun _ h1 =>
      spec_bind (wrap_spec h hc (by omega) rfl (by decide) rfl (show 11 < g by omega)) fun _ h3 =>
      spec_bind (group_spec h hc rfl (show 20 < g by omega)) fun _ h4 => spec_bind (add_is h3 h4) fun _ h5 => (spec_ok _).2 ⟨h1, h5⟩
  · exact spec_bind (group_spec h hc rfl (show 21 < g by omega)) fun _ h1 => spec_bind (sub_is is_one h1) fun _ h2 =>
      spec_bind (wrap_spec h hc (by omega) rfl (by decide) rfl (show 13 < g by omega)) fun _ h3 =>
      spec_bind (group_spec h hc rfl (show 22 < g by omega)) fun _ h4 => spec_bind (add_is h3 h4) fun _ h5 =>
      spec_bind (sub_is is_one h5) fun _ h6 => (spec_ok _).2 ⟨h2, h6⟩
end Refine.Gyre
