import Refine.Pingo.Proof.Squares.Words
import Pingo.Squares.Proof.Forms
/-! # Sixteen walks side by side -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open _root_.Pingo _root_.Pingo.Squares Rust.Scalar
namespace Sq
abbrev L32 := Std.Array I32 16#usize
theorem lanes : squares.LANES = 16#usize := by simp [squares.LANES]
/-- The values of m lie below 2^26. -/
def Small (m : L32) : Prop := ∀ l < 16, 0 ≤ (m.val[l]!).val ∧ (m.val[l]!).val < 2 ^ 26
/-- The bits of the root from bit k on. -/
def Part (M : ℤ) (k : ℕ) (v : ℤ) : Prop := 0 ≤ v ∧ (2 : ℤ) ^ k ∣ v ∧ v ≤ isqrt M ∧ isqrt M < v + 2 ^ k

theorem isqrt_sq (M : ℤ) (h : 0 ≤ M) : isqrt M ^ 2 ≤ M ∧ M < (isqrt M + 1) ^ 2 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  simp only [isqrt, Int.sqrt_natCast]
  exact ⟨by exact_mod_cast Nat.sqrt_le' n, by exact_mod_cast Nat.lt_succ_sqrt' n⟩
theorem le_isqrt {M t : ℤ} (h : 0 ≤ M) (ht : 0 ≤ t) : t ≤ isqrt M ↔ t * t ≤ M := by
  obtain ⟨a, b⟩ := isqrt_sq M h
  have := isqrt_nonneg M
  constructor
  · intro c; nlinarith
  · intro c; by_contra d; nlinarith
theorem isqrt_lt {M : ℤ} (h : 0 ≤ M) (h' : M < 2 ^ 26) : isqrt M < 2 ^ 13 := by
  by_contra d
  have := (le_isqrt (t := 2 ^ 13) h (by norm_num)).1 (by omega)
  omega

theorem root_spec (m : L32) (hm : Small m) :
    squares.arcs_loop0 ⟨⟨0#i32, 13#i32⟩⟩ m (Array.repeat 16#usize 0#i32) ⦃ v => ∀ l < 16, (v.val[l]!).val = isqrt (m.val[l]!).val ⦄ := by
  unfold squares.arcs_loop0
  refine down_loop _ (fun k v => ∀ l < 16, Part (m.val[l]!).val k (v.val[l]!).val) _ _ ?_ ?_ ?_
  · intro l hl
    rw [rep_get _ _ (by simpa using hl)]
    exact ⟨le_rfl, dvd_zero _, isqrt_nonneg _, by simpa using isqrt_lt (hm l hl).1 (hm l hl).2⟩
  · intro i k it it' v hi hk e hv
    have p : (2 : ℤ) ^ k ≤ 2 ^ 12 := pow_le_pow_right₀ (by norm_num) (by omega)
    have q : (0 : ℤ) < 2 ^ k := by positivity
    have sum : ∀ l < 16, ∀ w : I32, 0 ≤ w.val → w.val ≤ 2 ^ k → (v.val[l]! ||| w).val = (v.val[l]!).val + w.val := fun l hl w h0 h1 => by
      obtain ⟨a, b, c, _⟩ := hv l hl
      have := isqrt_lt (hm l hl).1 (hm l hl).2
      exact or_add _ _ (k + 1) a b h0 (by rw [pow_succ]; omega) (by omega)
    simp only [squares.arcs_loop0.body, e, bind_tc_ok, lanes]
    refine spec_bind (Pₘ := fun past : L32 => ∀ l < 16, (past.val[l]!).val =
      if isqrt (m.val[l]!).val < (v.val[l]!).val + 2 ^ k then -1 else 0) ?_ fun past hp => ?_
    · unfold squares.arcs_loop0_loop0
      refine spec_mono (fill_loop _ (fun l (x : I32) => x.val = if isqrt (m.val[l]!).val < (v.val[l]!).val + 2 ^ k then -1 else 0)
        _ _ _ (by simp) (by simp) ?_ ?_) fun r hr l hl => hr.1 l (by simp) (by simpa using hl)
      · intro l it it' x _ hl e _ _
        have hl : l.val < 16 := by simpa using hl
        simp only [squares.arcs_loop0_loop0.body, e, bind_tc_ok, lift]
        refine spec_bind (get_spec v l hl) ?_; rintro _ rfl
        refine spec_bind (bit32 i k hi hk) fun b hb => ?_
        refine spec_bind (get_spec m l hl) ?_; rintro _ rfl
        refine spec_bind (sign32 _) fun s hs => ?_
        refine spec_bind (upd_spec x l s hl) ?_; rintro _ rfl
        refine (spec_ok _).2 ⟨s, ?_, rfl⟩
        have t := sum _ hl b (by omega) (by omega)
        obtain ⟨a, _, c, _⟩ := hv _ hl
        obtain ⟨m0, m1⟩ := hm _ hl
        have := isqrt_lt m0 m1
        rw [hs, core.num.I32.wrapping_sub_val_eq, core.num.I32.wrapping_mul_val_eq, t, hb]
        have r := le_isqrt (t := (v.val[l.val]!).val + 2 ^ k) m0 (by omega)
        have : 0 ≤ (v.val[l.val]!).val + 2 ^ k ∧ (v.val[l.val]!).val + 2 ^ k ≤ 2 ^ 14 := by omega
        generalize (v.val[l.val]!).val + 2 ^ k = T at *
        have : 0 ≤ T * T ∧ T * T ≤ 2 ^ 28 := by constructor <;> nlinarith
        rw [b32 (x := T * T) (by omega) (by omega), b32 (by omega) (by omega)]
        exact if_congr (by omega) rfl rfl
      · intro it it' x e
        simp [squares.arcs_loop0_loop0.body, e]
    · simp only [pingo.core.hint.black_box, Boxed.box, bind_tc_ok]
      refine spec_bind (Pₘ := fun w : L32 => ∀ l < 16, Part (m.val[l]!).val k (w.val[l]!).val) ?_ fun w hw => (spec_ok _).2 ⟨w, rfl, hw⟩
      unfold squares.arcs_loop0_loop1
      refine spec_mono (fill_loop _ (fun l (x : I32) => Part (m.val[l]!).val k x.val) _ _ _ (by simp) (by simp) ?_ ?_)
        fun r hr l hl => hr.1 l (by simp) (by simpa using hl)
      · intro l it it' x _ hl e _ hx
        have hl : l.val < 16 := by simpa using hl
        simp only [squares.arcs_loop0_loop1.body, e, bind_tc_ok, lift]
        refine spec_bind (bit32 i k hi hk) fun b hb => ?_
        refine spec_bind (get_spec past l hl) ?_; rintro _ rfl
        refine spec_bind (get_spec x l hl) ?_; rintro _ rfl
        refine spec_bind (upd_spec x l _ hl) ?_; rintro _ rfl
        refine (spec_ok _).2 ⟨_, ?_, rfl⟩
        have w := (sign_and (sign_not (hp _ hl)) b).2
        rw [hx _ (.inr le_rfl), sum _ hl _ (by rw [w]; split <;> omega) (by rw [w]; split <;> omega), w, hb]
        obtain ⟨a, ⟨z, hz⟩, c, d⟩ := hv _ hl
        rw [pow_succ] at d
        have dv : (2 : ℤ) ^ k ∣ (v.val[l.val]!).val := ⟨2 * z, by rw [hz]; ring⟩
        split
        · exact ⟨by omega, dvd_add dv dvd_rfl, by omega, by omega⟩
        · exact ⟨by omega, by simpa using dv, by omega, by omega⟩
      · intro it it' x e
        simp [squares.arcs_loop0_loop1.body, e]
  · intro it it' v e hv
    simp only [squares.arcs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, fun l hl => by obtain ⟨_, _, c, d⟩ := hv l hl; omega⟩

/-- The walk on M after k steps. -/
def walked (M : ℤ) (k : ℕ) : ℤ × ℤ := (still M)^[k] (0, isqrt M)
theorem walked_succ (M : ℤ) (k : ℕ) : walked M (k + 1) = still M (walked M k) := Function.iterate_succ_apply' ..
theorem walked_bound (M : ℤ) (k : ℕ) : 0 ≤ (walked M k).1 ∧ (walked M k).1 ≤ k ∧ isqrt M - k ≤ (walked M k).2 ∧ (walked M k).2 ≤ isqrt M := by
  induction k with
  | zero => simp [walked]
  | succ k ih =>
    rw [walked, Function.iterate_succ_apply', ← walked, still]
    dsimp only; push_cast
    split_ifs <;> omega
/-- The three words of a lane after k steps. -/
def Lane (M : ℤ) (k : ℕ) (e up dn : I32) : Prop :=
  e.val = (walked M k).1 ^ 2 + (walked M k).2 ^ 2 - M ∧ up.val = 2 * (walked M k).1 + 1 ∧ dn.val = 1 - 2 * (walked M k).2
def Lanes' (m : L32) (k : ℕ → ℕ) (s : L32 × L32 × L32) : Prop :=
  ∀ l < 16, Lane (m.val[l]!).val (k l) s.1.val[l]! s.2.1.val[l]! s.2.2.val[l]!
theorem sq_bound {M : ℤ} {k : ℕ} (h : 0 ≤ M) (h' : M < 2 ^ 26) (hk : k ≤ 5501) :
    0 ≤ (walked M k).1 ^ 2 + (walked M k).2 ^ 2 ∧ (walked M k).1 ^ 2 + (walked M k).2 ^ 2 < 2 ^ 27 := by
  obtain ⟨a, b, c, d⟩ := walked_bound M k
  have := isqrt_lt h h'; have := isqrt_nonneg M
  have : (k : ℤ) ≤ 5501 := by exact_mod_cast hk
  constructor <;> nlinarith

theorem step_spec (m : L32) (hm : Small m) (k : ℕ) (hk : k ≤ 5500) (e up dn : L32) (h : Lanes' m (fun _ => k) (e, up, dn)) :
    squares.arcs_loop2_loop0 ⟨0#usize, 16#usize⟩ e up dn ⦃ Lanes' m fun _ => k + 1 ⦄ := by
  unfold squares.arcs_loop2_loop0
  refine index_loop _ (fun j => Lanes' m fun l => if l < j then k + 1 else k) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro l it it' ⟨e, up, dn⟩ hl ei h
    have hl : l.val < 16 := by simpa using hl
    obtain ⟨h1, h2, h3⟩ := h _ hl
    simp only [lt_irrefl, if_false] at h1 h2 h3
    obtain ⟨m0, m1⟩ := hm _ hl
    obtain ⟨a, b, c, d⟩ := walked_bound (m.val[l.val]!).val k
    obtain ⟨s0, s1⟩ := sq_bound m0 m1 (show k ≤ 5501 by omega)
    have := isqrt_lt m0 m1; have := isqrt_nonneg (m.val[l.val]!).val
    have : (k : ℤ) ≤ 5500 := by exact_mod_cast hk
    simp only [squares.arcs_loop2_loop0.body, ei, bind_tc_ok, lift]
    refine spec_bind (get_spec e l hl) ?_; rintro _ rfl
    refine spec_bind (sign32 _) fun ins hi => ?_
    refine spec_bind (get_spec e l hl) ?_; rintro _ rfl
    refine spec_bind (neg32 _ (by omega)) fun ng hn => ?_
    refine spec_bind (sign32 _) fun out ho => ?_
    refine spec_bind (get_spec e l hl) ?_; rintro _ rfl
    refine spec_bind (get_spec up l hl) ?_; rintro _ rfl
    refine spec_bind (get_spec dn l hl) ?_; rintro _ rfl
    refine spec_bind (upd_spec e l _ hl) ?_; rintro _ rfl
    refine spec_bind (get_spec up l hl) ?_; rintro _ rfl
    refine spec_bind (upd_spec up l _ hl) ?_; rintro _ rfl
    refine spec_bind (get_spec dn l hl) ?_; rintro _ rfl
    refine spec_bind (upd_spec dn l _ hl) ?_; rintro _ rfl
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    simp only [set_get (N := 16#usize) _ l _ _ hl]
    by_cases c : j = l.val
    · subst c
      simp only [if_true, Nat.lt_succ_self, Lane, core.num.I32.wrapping_add_val_eq, (sign_and hi _).1, (sign_and ho _).1, hn, h1, h2, h3,
        show (2#i32).val = 2 from rfl]
      rw [walked_succ, still]
      generalize walked (m.val[l.val]!).val k = p at *
      generalize (m.val[l.val]!).val = M at *
      dsimp only
      rcases lt_trichotomy (p.1 ^ 2 + p.2 ^ 2 - M) 0 with c | c | c
      · simp only [c, if_true, show ¬ -(p.1 ^ 2 + p.2 ^ 2 - M) < 0 by omega, if_false, show ¬ 0 < p.1 ^ 2 + p.2 ^ 2 - M by omega, add_zero]
        simp (disch := omega) only [b32]
        exact ⟨by ring, by ring, trivial⟩
      · simp only [show ¬ -(p.1 ^ 2 + p.2 ^ 2 - M) < 0 by omega, if_false, show ¬ 0 < p.1 ^ 2 + p.2 ^ 2 - M by omega,
          show ¬ p.1 ^ 2 + p.2 ^ 2 - M < 0 by omega, add_zero]
        simp (disch := omega) only [b32]
        exact ⟨trivial, trivial, trivial⟩
      · simp only [c, if_true, show -(p.1 ^ 2 + p.2 ^ 2 - M) < 0 by omega, if_false, show ¬ p.1 ^ 2 + p.2 ^ 2 - M < 0 by omega, add_zero]
        simp (disch := omega) only [b32]
        exact ⟨by ring, trivial, by ring⟩
    · simp only [c, if_false]
      have := h j hj
      dsimp only at this
      rwa [show (if j < l.val then k + 1 else k) = if j < l.val + 1 then k + 1 else k from if_congr (by omega) rfl rfl] at this
  · rintro it it' ⟨e, up, dn⟩ ei h
    simp only [squares.arcs_loop2_loop0.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by simpa [hl] using h l hl⟩

theorem start_spec (m v : L32) (hm : Small m) (hv : ∀ l < 16, (v.val[l]!).val = isqrt (m.val[l]!).val) (e dn : L32) :
    squares.arcs_loop1 ⟨0#usize, 16#usize⟩ m v e dn ⦃ e' dn' => Lanes' m (fun _ => 0) (e', Array.repeat 16#usize 1#i32, dn') ⦄ := by
  unfold squares.arcs_loop1
  refine index_loop _ (fun j s => ∀ l < j, Lane (m.val[l]!).val 0 s.1.val[l]! 1#i32 s.2.val[l]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' ⟨e, dn⟩ hl ei h
    have hl : l.val < 16 := by simpa using hl
    obtain ⟨m0, m1⟩ := hm _ hl
    have := isqrt_lt m0 m1; have := isqrt_nonneg (m.val[l.val]!).val
    have : 0 ≤ isqrt (m.val[l.val]!).val * isqrt (m.val[l.val]!).val ∧ isqrt (m.val[l.val]!).val * isqrt (m.val[l.val]!).val < 2 ^ 26 := by
      constructor <;> nlinarith
    simp only [squares.arcs_loop1.body, ei, bind_tc_ok, lift]
    refine spec_bind (get_spec v l hl) ?_; rintro _ rfl
    refine spec_bind (get_spec v l hl) ?_; rintro _ rfl
    refine spec_bind (get_spec m l hl) ?_; rintro _ rfl
    refine spec_bind (upd_spec e l _ hl) ?_; rintro _ rfl
    refine spec_bind (get_spec v l hl) ?_; rintro _ rfl
    refine spec_bind (get_spec v l hl) ?_; rintro _ rfl
    refine spec_bind (upd_spec dn l _ hl) ?_; rintro _ rfl
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    simp only [set_get (N := 16#usize) _ l _ _ hl]
    by_cases c : j = l.val
    · subst c
      simp only [if_true, Lane, walked, Function.iterate_zero, id, core.num.I32.wrapping_sub_val_eq, core.num.I32.wrapping_mul_val_eq,
        hv _ hl, show (1#i32).val = 1 from rfl]
      simp (disch := omega) only [b32]
      exact ⟨by ring, by ring, by ring⟩
    · simp only [c, if_false]; exact h j (by omega)
  · rintro it it' ⟨e, dn⟩ ei h
    simp only [squares.arcs_loop1.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by dsimp only; rw [rep_get _ _ (by simpa using hl)]; exact h l (by simpa using hl)⟩

/-- What a lane has found after k steps. -/
def Found (M : ℤ) (k : ℕ) (r : Std.Array L32 3#usize) (l : ℕ) : Prop := ((r.val[0]!).val[l]!).val = (walked M k).1 ∧
  ((r.val[1]!).val[l]!).val = (walked M k).2 ∧ ((r.val[2]!).val[l]!).val = if (walked M k).1 ^ 2 + (walked M k).2 ^ 2 = M then -1 else 0
theorem mut_spec (a : Std.Array L32 3#usize) (i : Usize) (h : i.val < 3) :
    Array.index_mut_usize a i ⦃ x back => x = a.val[i.val]! ∧ back = a.set i ⦄ :=
  spec_mono (Array.index_mut_usize_spec a i (by simpa using h)) fun _ e => ⟨e.1.trans (getElem!_pos _ _ _).symm, e.2⟩

theorem arcs_spec (m : L32) (hm : Small m) (n : Usize) (hn : n.val ≤ 5500) :
    squares.arcs m n ⦃ r => ∀ l < 16, Found (m.val[l]!).val n.val r l ⦄ := by
  unfold squares.arcs
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok, lanes]
  refine spec_bind (root_spec m hm) fun v hv => ?_
  refine spec_bind (start_spec m v hm hv _ _) ?_; rintro ⟨e, dn⟩ h0
  refine spec_bind (Pₘ := Lanes' m fun _ => n.val) ?_ ?_
  · unfold squares.arcs_loop2
    refine index_loop _ (fun j => Lanes' m fun _ => j) _ _ _ _ (by simp) h0 ?_ ?_
    · rintro i it it' ⟨e, up, dn⟩ hi ei h
      simp only [squares.arcs_loop2.body, ei, bind_tc_ok, lanes]
      refine spec_bind (step_spec m hm i.val (by omega) e up dn h) ?_; rintro ⟨e, up, dn⟩ h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro it it' ⟨e, up, dn⟩ ei h
      simp only [squares.arcs_loop2.body, ei, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨e, up, dn⟩ h
  unfold squares.arcs_loop3
  refine index_loop _ (fun j r => ∀ l < j, Found (m.val[l]!).val n.val r l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' out hl ei ho
    have hl : l.val < 16 := by simpa using hl
    obtain ⟨h1, h2, h3⟩ := h _ hl
    dsimp only at h1 h2 h3
    obtain ⟨m0, m1⟩ := hm _ hl
    obtain ⟨a, b, c, d⟩ := walked_bound (m.val[l.val]!).val n.val
    obtain ⟨s0, s1⟩ := sq_bound m0 m1 (show n.val ≤ 5501 by omega)
    have := isqrt_lt m0 m1; have := isqrt_nonneg (m.val[l.val]!).val
    simp only [squares.arcs_loop3.body, ei, bind_tc_ok, lift]
    refine spec_bind (get_spec up l hl) ?_; rintro _ rfl
    refine spec_bind (mut_spec out 0#usize (by simp)) ?_; rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (half32 _) fun x hx => ?_
    refine spec_bind (upd_spec _ l _ hl) ?_; rintro _ rfl
    refine spec_bind (get_spec dn l hl) ?_; rintro _ rfl
    refine spec_bind (mut_spec _ 1#usize (by simp)) ?_; rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (half32 _) fun y hy => ?_
    refine spec_bind (upd_spec _ l _ hl) ?_; rintro _ rfl
    refine spec_bind (get_spec e l hl) ?_; rintro _ rfl
    refine spec_bind (get_spec e l hl) ?_; rintro _ rfl
    refine spec_bind (neg32 _ (by omega)) fun ng hg => ?_
    refine spec_bind (sign32 _) fun z hz => ?_
    refine spec_bind (mut_spec _ 2#usize (by simp)) ?_; rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (upd_spec _ l _ hl) ?_; rintro _ rfl
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    simp only [Found, set_get (N := 3#usize) _ 0#usize _ _ (by simp), set_get (N := 3#usize) _ 1#usize _ _ (by simp),
      set_get (N := 3#usize) _ 2#usize _ _ (by simp), show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      zero_ne_one, one_ne_zero, if_false, set_get (N := 16#usize) _ l _ _ hl]
    by_cases c : j = l.val
    · subst c
      simp only [if_true, hx, hy, sign_not hz, or_neg, hg, h1, h2, h3, core.num.I32.wrapping_sub_val_eq, show (1#i32).val = 1 from rfl]
      rw [b32 (by omega) (by omega)]
      exact ⟨by omega, by omega, if_congr (by omega) rfl rfl⟩
    · simp only [c, if_false]; exact ho j (by omega)
  · intro it it' out ei ho
    simp only [squares.arcs_loop3.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => ho l (by simpa using hl)⟩
end Sq

end Refine.Pingo
