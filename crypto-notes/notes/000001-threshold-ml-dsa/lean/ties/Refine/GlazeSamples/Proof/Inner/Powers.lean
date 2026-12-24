import Refine.GlazeSamples.Proof.Inner.Base
/-! # Primes, powers and factors -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Finset
set_option exponentiation.threshold 400
set_option maxRecDepth 4000

theorem count_loop {σ β : Type} (body : σ × Usize → Result (ControlFlow (σ × Usize) β)) (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (s : σ) (k : Usize)
    (hk : k.val ≤ n) (h0 : I k.val s)
    (hs : ∀ s (k : Usize), k.val < n → I k.val s → body (s, k) ⦃ r => ∃ s' k', r = cont (s', k') ∧ k'.val = k.val + 1 ∧ I (k.val + 1) s' ⦄)
    (hd : ∀ s (k : Usize), k.val = n → I n s → body (s, k) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (s, k) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.2.val) (fun x => x.2.val ≤ n ∧ I x.2.val x.1) _ _ _ ?_ ⟨hk, h0⟩
  rintro ⟨s, k⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  rcases h1.lt_or_eq with c | c
  · refine spec_mono (hs s k c h2) ?_
    rintro r ⟨s', k', rfl, e, h⟩
    exact ⟨⟨by dsimp only; omega, by dsimp only; rw [e]; exact h⟩, by dsimp only; omega⟩
  · refine spec_mono (hd s k c (c ▸ h2)) ?_
    rintro r ⟨y, rfl, h⟩
    exact h
theorem at_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (a : α) : (l.set i a)[j]! = if j = i ∧ i < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; by_cases c : i < l.length <;> simp [c]
  · rw [if_neg h, if_neg (fun c => h c.1.symm)]

theorem no_factor : ∀ k : Fin 8, ∀ a < 116, ∀ b < 100, 2 ≤ 100 * a + b → P k % (100 * a + b) ≠ 0 := by decide +kernel
instance prime (k : Fin 8) : Fact (P k).Prime := ⟨Nat.prime_def_le_sqrt.2 ⟨by have := P_lt k; omega, fun m h1 h2 d => by
  have : m < 11586 := by
    have a := Nat.le_sqrt.1 h2; have := P_lt k
    by_contra c; have : 11586 * 11586 ≤ m * m := Nat.mul_le_mul (by omega) (by omega); omega
  have e : 100 * (m / 100) + m % 100 = m := by omega
  exact no_factor k (m / 100) (by omega) (m % 100) (by omega) (by omega) (by rw [e]; exact Nat.mod_eq_zero_of_dvd d)⟩⟩
theorem rho_half : rho ^ 256 = -1 := by
  have : ∀ k : Fin 8, (rootOf k ^ 256 + 1) % P k = 0 := by decide +kernel
  funext k
  have h := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero (this k))
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h
theorem below_ne (k : Fin 8) : ((256 * others k : ℕ) : ZMod (P k)) ≠ 0 := fun h => by
  have : ∀ k : Fin 8, 256 * others k % P k ≠ 0 := by decide +kernel
  exact this k (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h))
theorem scale_mul : scale * 256 * (fun k => (others k : ZMod (P k))) = 1 := by
  funext k
  have := inv_mul_cancel₀ (below_ne k)
  push_cast at this
  simp only [Pi.mul_apply, scale, Pi.ofNat_apply]
  push_cast
  rw [mul_assoc]; exact this

theorem prime_at (k : Usize) (h : k.val < 8) : Array.index_usize inner.primes.PRIMES k ⦃ r => r.val = P ⟨k.val, h⟩ ⦄ :=
  spec_mono (Array.index_usize_spec _ k (by simpa using h)) fun r e => by
    rw [← primes_at ⟨k.val, h⟩, e, getElem!_pos _ _ (by simpa using h)]
theorem wide_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by scalar_tac

theorem power_spec (x e p : U64) (h1 : 1 < p.val) (h2 : p.val < 2 ^ 27) : inner.primes.power x e p ⦃ r => r.val < p.val ∧ (r.val : ZMod p.val) = x.val ^ e.val ⦄ := by
  unfold inner.primes.power
  step as ⟨x1, e1⟩
  unfold inner.primes.power_loop
  refine loop.spec_decr_nat (fun s => s.1.val) (fun s => s.2.1.val < p.val ∧ s.2.2.val < p.val ∧
    (s.2.1.val : ZMod p.val) * s.2.2.val ^ s.1.val = x.val ^ e.val) _ _ _ ?_ ⟨by simpa using h1, by rw [e1]; exact Nat.mod_lt _ (by omega), by simp [e1]⟩
  rintro ⟨n, o, y⟩ ⟨ho, hy, inv⟩
  dsimp only at ho hy inv
  simp only [inner.primes.power_loop.body]
  have yy : y.val * y.val < 2 ^ 54 := by nlinarith
  have oy : o.val * y.val < 2 ^ 54 := by nlinarith
  split
  · rename_i pos
    have pos : 0 < n.val := by scalar_tac
    simp only [lift, bind_tc_ok]
    have odd : (n &&& 1#u64).val = n.val % 2 := by simp [Nat.and_one_is_mod]
    have : (if n &&& 1#u64 = 1#u64 then (do let i1 ← o * y; i1 % p) else ok o) ⦃ r => r.val < p.val ∧ (r.val : ZMod p.val) = o.val * y.val ^ (n.val % 2) ⦄ := by
      split
      · rename_i c
        have c : n.val % 2 = 1 := by rw [← odd, c]; rfl
        step as ⟨a, ea⟩
        step as ⟨b, eb⟩
        exact ⟨by rw [eb]; exact Nat.mod_lt _ (by omega), by rw [eb, ea, c]; simp⟩
      · rename_i c
        have c : n.val % 2 = 0 := by
          by_contra d; exact c (UScalar.eq_of_val_eq (by rw [odd]; simp; omega))
        exact (spec_ok _).2 ⟨ho, by rw [c]; simp⟩
    refine spec_bind this fun o' ⟨lo, eo⟩ => ?_
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨m, em⟩
    have em : m.val = n.val / 2 := by rw [em, Nat.shiftRight_eq_div_pow]
    refine ⟨lo, by rw [eb]; exact Nat.mod_lt _ (by omega), ?_, by omega⟩
    rw [← inv, eo, eb, ea, em, ZMod.natCast_mod]
    push_cast
    conv_rhs => rw [← Nat.mod_add_div n.val 2, pow_add, pow_mul]
    ring
  · rename_i z
    have z : n.val = 0 := by scalar_tac
    exact (spec_ok _).2 ⟨ho, by rw [← inv, z]; simp⟩

theorem factor_spec (w : Std.Array U64 8#usize) {u : W} (h : ∀ k : Fin 8, w.val[k.val]!.val < P k ∧ (w.val[k.val]!.val : ZMod (P k)) = u k) :
    inner.primes.factor w ⦃ r => IsFactor r u ⦄ := by
  unfold inner.primes.factor inner.primes.factor_loop
  refine spec_bind (count_loop _ 8 (fun n (s : Std.Array E 2#usize) => ∀ k : Fin 8, k.val < n → (s.val[0]!).val[k.val]!.val = w.val[k.val]!.val ∧
    (s.val[1]!).val[k.val]!.val = w.val[k.val]!.val * 2 ^ 32 / P k) (IsFactor · u) _ 0#usize (Nat.zero_le _) (fun k c => absurd c (Nat.not_lt_zero _)) ?_ ?_)
    fun r h => (spec_ok _).2 h
  · intro s k hk inv
    simp only [inner.primes.factor_loop.body, if_pos (show k < 8#usize by scalar_tac), lift, bind_tc_ok]
    obtain ⟨lt, -⟩ := h ⟨k.val, hk⟩
    have pl := P_lt ⟨k.val, hk⟩
    step as ⟨a, ea⟩
    rw [getElem!_pos _ _ (by simpa using hk)] at lt
    simp only [← ea] at lt
    step as ⟨a', ea'⟩
    obtain rfl : a' = a := ea'.trans ea.symm
    step as ⟨b, eb⟩
    have eb : b.val = a'.val * 2 ^ 32 := by rw [eb, Nat.shiftLeft_eq, U64.size_eq]; omega
    refine spec_bind (prime_at k hk) fun p ep => ?_
    have wp := wide_val p
    step as ⟨q, eq⟩
    have q32 : q.val < 2 ^ 32 := by rw [eq, eb, wp, ep]; exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right lt (by norm_num))
    have c1 : (UScalar.cast .U32 a').val = a'.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have c2 : (UScalar.cast .U32 q).val = q.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using q32)
    step as ⟨x, back, ex, eback⟩
    step as ⟨x1, ex1⟩
    step as ⟨y, back1, ey, eback1⟩
    step as ⟨y1, ey1⟩
    step as ⟨k1, ek⟩
    refine ⟨_, _, rfl, ek, fun j hj => ?_⟩
    have l2 : s.val.length = 2 := by simp
    have s0 : x = s.val[0]! := by rw [ex, getElem!_pos _ _ (by omega)]
    have s1 : y = s.val[1]! := by rw [ey, eback, getElem!_pos _ _ (by omega)]; simp
    have r0 : (back1 y1).val[0]! = x1 := by rw [eback1, eback]; simp
    have r1 : (back1 y1).val[1]! = y1 := by rw [eback1, eback]; simp
    rw [r0, r1, ex1, ey1]
    simp only [Array.set_val_eq, at_set]
    by_cases c : j.val = k.val
    · obtain rfl : j = ⟨k.val, hk⟩ := Fin.ext c
      rw [if_pos ⟨rfl, by simpa using hk⟩, if_pos ⟨rfl, by simpa using hk⟩, c1, c2, eq, eb, wp, ep, getElem!_pos _ _ (by simpa using hk), ← ea]
      exact ⟨rfl, rfl⟩
    · rw [if_neg (fun d => c d.1), if_neg (fun d => c d.1), s0, s1]
      exact inv j (by omega)
  · intro s k hk inv
    simp only [inner.primes.factor_loop.body, if_neg (show ¬ k < 8#usize by scalar_tac)]
    refine (spec_ok _).2 ⟨_, rfl, fun j => ?_⟩
    obtain ⟨a, b⟩ := inv j j.2
    rw [a, b]; exact ⟨(h j).1, (h j).2, rfl⟩

end Refine.GlazeSamples.Inner.Own
