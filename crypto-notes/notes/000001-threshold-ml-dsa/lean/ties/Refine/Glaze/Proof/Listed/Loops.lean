import Refine.Glaze.Proof.Listed.Program
/-! # Steps 2 to 5 of the check in integers -/
noncomputable section
namespace Refine.Glaze.Listed
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct par set_get read_spec)
open Nonce (fits128 wideOf adjoint wide_val wide_ext ofFn_get)
open KeyCheck (one_spec wide part Short K1 K3)

variable {ρ : Row} {f : ℕ → ℤ}
theorem squares_spec (g : Half) (n : Usize) (hn : n.val = 128) (hg : ∀ t < 128, (g.val[t]!).val = f t) (hf : ∀ t < 128, |f t| ≤ 2 ^ 54) :
    check.program_loop0 ⟨1#usize, n⟩ g 0#i128 ⦃ s => s.val = ∑ t ∈ Ico 1 128, f t ^ 2 ∧ 0 ≤ s.val ∧ s.val ≤ 2 ^ 115 ⦄ := by
  unfold check.program_loop0
  refine index_loop _ (fun u (s : I128) => 1 ≤ u ∧ s.val = ∑ t ∈ Ico 1 u, f t ^ 2 ∧ 0 ≤ s.val ∧ s.val ≤ u * 2 ^ 108) _ _ _ _
    (by simp [hn]) (by simp) ?_ ?_
  · rintro t it it' s ht e ⟨h0, h1, h2, h3⟩
    have ht : t.val < 128 := hn ▸ ht
    simp only [check.program_loop0.body, e, bind_tc_ok]
    step with read_spec g t ht as ⟨a, ea⟩
    step with read_spec g t ht as ⟨b, eb⟩
    obtain rfl : a = b := ea.trans eb.symm
    have ea : a.val = f t.val := by rw [ea, hg _ ht]
    have := KeyCheck.sq_bound (ea ▸ hf _ ht)
    step with times_spec a a (by rw [abs_lt]; omega) as ⟨w, ew⟩
    have := fits128 (x := s.val + w.val) (by rw [abs_lt]; omega)
    step as ⟨s', es⟩
    exact ⟨_, rfl, by omega, by rw [es, h1, ew, ea, sum_Ico_succ_top h0, _root_.sq], by omega, by push_cast; omega⟩
  · rintro it it' s e ⟨-, h1, h2, h3⟩
    simp only [check.program_loop0.body, e, bind_tc_ok]
    rw [hn] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, by omega⟩
theorem root_cast (x : U128) (n : ℤ) (h : (x.val : ℤ) = n) (r : U128) (e : r.val = Nat.sqrt x.val) : (UScalar.hcast .I128 r).val = n.sqrt := by
  have : r.val < 2 ^ 64 := by rw [e, Nat.sqrt_lt']; exact (Fx.lt128 x).trans_le (by norm_num)
  rw [Fx.hcastI, Fx.bmod128 (by rw [abs_lt]; omega), e, ← h, Int.sqrt, Int.toNat_natCast]
theorem targets_spec (h : ρ.In) (w : weight f ≤ 2 ^ 58) (n : Usize) (hn : n.val = 128) (S inv : I128) (hS : S.val = ρ.scale)
    (hi : inv.val = cover ρ) (a values : Half) (hv : ∀ z < 128, (values.val[z]!).val = atRoot f z) :
    check.program_loop1 ⟨0#usize, n⟩ S a inv values ⦃ r => ∀ z < 128, (r.val[z]!).val = target ρ f z ⦄ := by
  unfold check.program_loop1
  refine spec_mono (fill_loop _ (fun z (v : I128) => v.val = target ρ f z) _ _ _ (by simp) (by simp [hn]) ?_ ?_) ?_
  · intro z it it' y _ hz e _ _
    have hz : z.val < 128 := hn ▸ hz
    simp only [check.program_loop1.body, e, bind_tc_ok, lift]
    step with read_spec values z hz as ⟨v, ev⟩
    step with shr v 48#i32 48 rfl (by norm_num) as ⟨u, eu⟩
    rw [ev, hv _ hz] at eu
    have sq := square_le h w z.val
    have rt := root_le h w z.val
    rw [← eu, ← hi] at sq rt
    step with mul_spec' u inv (sq.trans_lt (by norm_num)) as ⟨m, em⟩
    step with shl 1#i128 44#i32 44 rfl (by norm_num) (by decide) as ⟨c, ec⟩
    have ec : c.val = 2 ^ 44 := ec
    step with larger_spec m c as ⟨q, eq⟩
    step with shr S 20#i32 20 rfl (by norm_num) as ⟨s, es⟩
    rw [← em, abs_le] at sq
    have q1 : ((IScalar.hcast .U128 q).val : ℤ) = q.val := by rw [Fx.hcastU]; omega
    step as ⟨p, ep⟩
    have ep : (p.val : ℤ) = q.val * 2 ^ 64 := by
      rw [ep, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
    step as ⟨r, er⟩
    have er := root_cast p _ ep r er
    have r0 := Int.sqrt_nonneg (q.val * 2 ^ 64)
    rw [← em, ← ec, ← eq, ← er] at rt
    rw [← er] at r0
    have := h.numbers
    have s1 : 0 ≤ s.val ∧ s.val ≤ 2 ^ 65 := by omega
    have := mul_le_mul s1.2 rt r0 (by norm_num)
    have := mul_nonneg s1.1 r0
    step with times_spec s (UScalar.hcast .I128 r) (by rw [abs_lt]; omega) as ⟨k, ek⟩
    step with shr k 76#i32 76 rfl (by norm_num) as ⟨t, et⟩
    step as ⟨y', ey⟩
    exact ⟨t, by rw [et, ek, er, eq, em, ec, es, eu, hS, hi, target], by rw [ey]⟩
  · intro it it' y e; simp [check.program_loop1.body, e]
  · exact fun r h z hz => h.1 z (Nat.zero_le _) (hn ▸ hz)
theorem neg_spec (x : I128) (h : |x.val| < 2 ^ 127) : (-. x : Result I128) ⦃ r => r.val = -x.val ⦄ := by
  have := abs_lt.1 h
  step as ⟨r, e⟩
  exact e
theorem cuts_spec (h : ρ.In) (w : weight f ≤ 2 ^ 58) (n : Usize) (hn : n.val = 128) (a k : Half) {c : Table} (hc : Waves c)
    (ha : ∀ z < 128, (a.val[z]!).val = target ρ f z) :
    check.program_loop2 ⟨0#usize, n⟩ a c k ⦃ r => ∀ t < 128, (r.val[t]!).val = cut ρ f t ⦄ := by
  unfold check.program_loop2
  refine spec_mono (fill_loop _ (fun t (v : I128) => v.val = cut ρ f t) _ _ _ (by simp) (by simp [hn]) ?_ ?_) ?_
  · intro t it it' y _ ht e _ _
    have ht : t.val < 128 := hn ▸ ht
    simp only [check.program_loop2.body, e, bind_tc_ok, lift]
    step with shl 1#i128 86#i32 86 rfl (by norm_num) (by decide) as ⟨s0, e0⟩
    have e0 : s0.val = 2 ^ 86 := e0
    step with half_spec as ⟨m, em⟩
    have inner : check.program_loop2_loop0 ⟨0#usize, m⟩ a c t s0 ⦃ s => s.val = 2 ^ 86 + ∑ z ∈ range 128, target ρ f z * cosine t.val z ⦄ := by
      unfold check.program_loop2_loop0
      refine index_loop _ (fun u (s : I128) => s.val = 2 ^ 86 + ∑ z ∈ range u, target ρ f z * cosine t.val z) _ _ _ _
        (by simp) (by simpa using e0) ?_ ?_
      · intro z it it' s hz e hs
        have hz : z.val < 128 := em ▸ hz
        simp only [check.program_loop2_loop0.body, e, bind_tc_ok]
        step with read_spec a z hz as ⟨x, ex⟩
        refine wave_spec hc t z ht hz _ _ fun v ev => ?_
        obtain ⟨t0, t1⟩ := target_le h w z.val
        have b := term_le (n := 51) (abs_le.2 ⟨by omega, t1⟩) t.val z.val
        rw [← ha _ hz, ← ex, ← ev] at b
        step with times_spec x v (b.trans_lt (by norm_num)) as ⟨u, eu⟩
        have sum : s.val + u.val = 2 ^ 86 + ∑ z ∈ range (z.val + 1), target ρ f z * cosine t.val z := by
          rw [hs, eu, ex, ha _ hz, ev, sum_range_succ, add_assoc]
        have := abs_le.1 (sum_le h w t.val (z.val + 1))
        have := fits128 (x := s.val + u.val) (by rw [sum, abs_lt]; omega)
        step as ⟨s', es⟩
        exact ⟨_, rfl, es.trans sum⟩
      · intro it it' s e hs
        simp only [check.program_loop2_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, em ▸ hs⟩
    step with inner as ⟨s, es⟩
    step with shr s 87#i32 87 rfl (by norm_num) as ⟨v, ev⟩
    have km : key.KAPPA_MAX ⦃ r => r.val = 364 ⦄ := by unfold key.KAPPA_MAX; step as ⟨x, ex⟩; step as ⟨y, ey⟩; rw [ey, ex]; rfl
    step with km as ⟨most, e1⟩
    have e1 : (IScalar.cast .I128 most).val = 364 := by rw [wide, e1]
    have vb := Fx.bnd s
    refine spec_bind (Pₘ := fun r : I128 => r.val = cut ρ f t.val) ?_ fun r er => ?_
    · rw [cut, ← es, ← ev]
      split <;> rename_i z
      · rw [if_pos (by rw [z]; rfl)]; exact (spec_ok _).2 rfl
      · rw [if_neg (show ¬ t.val = 0 from fun x => z (UScalar.eq_of_val_eq x))]
        step with neg_spec _ (by rw [e1]; norm_num) as ⟨x1, f1⟩
        step with larger_spec v x1 as ⟨x2, f2⟩
        step with neg_spec x2 (by rw [abs_lt]; omega) as ⟨x3, f3⟩
        step with neg_spec _ (by rw [e1]; norm_num) as ⟨x4, f4⟩
        step with larger_spec x3 x4 as ⟨x5, f5⟩
        exact spec_mono (neg_spec x5 (by rw [abs_lt]; omega)) fun r er => by omega
    · step as ⟨y', ey⟩
      exact ⟨r, er, by rw [ey]⟩
  · intro it it' y e; simp [check.program_loop2.body, e]
  · exact fun r h z hz => h.1 z (Nat.zero_le _) (hn ▸ hz)
theorem gap_spec (h : ρ.In) (w : weight f ≤ 2 ^ 58) (n : Usize) (hn : n.val = 128) (a values : Half) (g0 : I128) (h0 : g0.val = -2 ^ 127 + 1)
    (ha : ∀ z < 128, (a.val[z]!).val = target ρ f z) (hv : ∀ z < 128, (values.val[z]!).val = atRoot (cut ρ f) z) :
    check.program_loop3 ⟨0#usize, n⟩ a values g0 ⦃ r => |r.val| ≤ 2 ^ 72 ∧
      -r.val = (range 128).inf' (by simp) fun z => atRoot (cut ρ f) z - 2 ^ 16 * target ρ f z ⦄ := by
  unfold check.program_loop3
  have size (z) : |atRoot (cut ρ f) z - 2 ^ 16 * target ρ f z| ≤ 2 ^ 72 := by
    have := abs_le.1 (gap_le h w z); have := target_le h w z; rw [abs_le]; omega
  refine index_loop _ (fun u (r : I128) => (∀ z < u, -r.val ≤ atRoot (cut ρ f) z - 2 ^ 16 * target ρ f z) ∧
    (u = 0 ∧ r.val = -2 ^ 127 + 1 ∨ ∃ z < u, -r.val = atRoot (cut ρ f) z - 2 ^ 16 * target ρ f z)) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
  · rintro z it it' r hz e ⟨h1, h2⟩
    have hz : z.val < 128 := hn ▸ hz
    simp only [check.program_loop3.body, e, bind_tc_ok]
    step with read_spec a z hz as ⟨x, ex⟩
    have ex : x.val = target ρ f z.val := by rw [ex, ha _ hz]
    have := target_le h w z.val
    step with shl x 16#i32 16 rfl (by norm_num) (by rw [abs_lt]; omega) as ⟨u, eu⟩
    step with read_spec values z hz as ⟨v, ev⟩
    have ev : v.val = atRoot (cut ρ f) z.val := by rw [ev, hv _ hz]
    have := abs_le.1 (size z.val)
    have := fits128 (x := u.val - v.val) (by rw [abs_lt]; omega)
    step as ⟨d, ed⟩
    step with larger_spec r d as ⟨r', er⟩
    refine ⟨_, rfl, fun y hy => ?_, .inr ?_⟩
    · by_cases c : y = z.val
      · rw [c]; omega
      · have := h1 y (by omega); omega
    · by_cases c : r.val ≤ d.val
      · exact ⟨z.val, by omega, by omega⟩
      · obtain ⟨-, b⟩ | ⟨y, hy, b⟩ := h2
        · omega
        · exact ⟨y, by omega, by omega⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [check.program_loop3.body, e, bind_tc_ok]
    rw [hn] at h1 h2
    obtain ⟨y, hy, b⟩ := h2.resolve_left (by omega)
    exact (spec_ok _).2 ⟨_, rfl, by rw [← abs_neg, b]; exact size y,
      le_antisymm (le_inf' _ _ fun z hz => h1 z (mem_range.1 hz)) (b ▸ inf'_le _ (mem_range.2 hy))⟩
theorem narrow_spec (k : Half) (hk : ∀ t < 128, (k.val[t]!).val = f t) (hf : ∀ t < 128, |f t| < 2 ^ 62) :
    check.narrow k ⦃ r => ints r.val = (List.range 128).map f ⦄ := by
  unfold check.narrow
  step with half_spec as ⟨n, hn⟩
  unfold check.narrow_loop
  refine spec_mono (fill_loop _ (fun t (v : I64) => v.val = f t) _ _ _ (by simp) (by simp [hn]) ?_ ?_) ?_
  · intro t it it' y _ ht e _ _
    have ht : t.val < 128 := hn ▸ ht
    simp only [check.narrow_loop.body, e, bind_tc_ok, lift]
    step with read_spec k t ht as ⟨x, ex⟩
    step as ⟨y', ey⟩
    refine ⟨_, ?_, by rw [ey]⟩
    have := abs_lt.1 (hf _ ht)
    rw [IScalar.cast_val_eq, ex, hk _ ht]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits, min]; norm_num; omega) (by simp only [IScalarTy.numBits, min]; norm_num; omega)
  · intro it it' y e; simp [check.narrow_loop.body, e]
  · refine fun r h => List.ext_getElem (by simp) fun t h1 h2 => ?_
    have ht : t < 128 := by simpa using h2
    have := h.1 t (Nat.zero_le _) (hn ▸ ht)
    rw [getElem!_pos _ t (by simpa using ht)] at this
    simpa [ints] using this

end Refine.Glaze.Listed
