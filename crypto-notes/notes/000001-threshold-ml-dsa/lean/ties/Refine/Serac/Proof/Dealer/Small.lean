import Refine.Serac.Proof.Dealer.Calls
/-! # The key and its group -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)

/-- The first n polynomials hold the values x by place. -/
def Hold (v : List SignedPoly) (n : ℕ) (x : ℕ → ℤ) : Prop := v.length = n ∧ ∀ k < 256 * n, ((v[k / 256]!).val[k % 256]!).val = x k
theorem small_now {t : Tape} {i : ℕ} (h : (t i).val % 16 < 9) : small t i = some ((4 : ℤ) - ((t i).val % 16 : ℕ), i + 1) := by
  have e : ∃ k, (t (i + k)).val % 16 < 9 := ⟨0, h⟩
  rw [small, dif_pos e, (Nat.find_eq_zero e).2 h]; rfl
theorem small_later {t : Tape} {i : ℕ} (h : ¬ (t i).val % 16 < 9) : small t i = small t (i + 1) := by
  by_cases e : ∃ k, (t (i + 1 + k)).val % 16 < 9
  · have e' : ∃ k, (t (i + k)).val % 16 < 9 := let ⟨k, hk⟩ := e; ⟨k + 1, by rwa [show i + (k + 1) = i + 1 + k by omega]⟩
    have f : Nat.find e' = Nat.find e + 1 := (Nat.find_eq_iff e').2 ⟨by
      rw [show i + (Nat.find e + 1) = i + 1 + Nat.find e by omega]; exact Nat.find_spec e, fun n hn => by
      cases n with
      | zero => exact h
      | succ n => rw [show i + (n + 1) = i + 1 + n by omega]; exact Nat.find_min e (by omega)⟩
    rw [small, small, dif_pos e, dif_pos e', f, show i + (Nat.find e + 1) = i + 1 + Nat.find e by omega]
  · rw [small, small, dif_neg e, dif_neg]
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact h hk
    | succ k => exact e ⟨k, by rwa [show i + 1 + k = i + (k + 1) by omega]⟩
theorem small_far {t i x j} (e : small t i = some (x, j)) : |x| ≤ 4 ∧ i + 1 ≤ j := by
  unfold small at e
  split at e
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have := Nat.find_spec h
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, by omega⟩
  · cases e
theorem smalls_cons {t n i l j} (e : smalls t (n + 1) i = some (l, j)) :
    ∃ x k l', l = x :: l' ∧ small t i = some (x, k) ∧ smalls t n k = some (l', j) := by
  rw [smalls, Option.bind_eq_some_iff] at e
  obtain ⟨⟨x, k⟩, e1, e2⟩ := e
  obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  exact ⟨x, k, l', rfl, e1, e3⟩
theorem smalls_facts {t n i l j} (e : smalls t n i = some (l, j)) : l.length = n ∧ ∀ k : ℕ, |l[k]!| ≤ 4 := by
  induction n generalizing i l with
  | zero => obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); simp
  | succ n ih =>
    obtain ⟨x, k, l', rfl, e1, e2⟩ := smalls_cons e
    obtain ⟨h1, h2⟩ := ih e2
    refine ⟨by simp [h1], fun a => ?_⟩
    cases a with
    | zero => exact (small_far e1).1
    | succ a => exact h2 a
theorem smalls_split {t : Tape} (a b i : ℕ) {l j} (h : smalls t (a + b) i = some (l, j)) :
    ∃ k, smalls t a i = some (l.take a, k) ∧ smalls t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using h⟩
  | succ a ih =>
    rw [show a + 1 + b = a + b + 1 by omega] at h
    obtain ⟨x, k, l', rfl, e1, e2⟩ := smalls_cons h
    obtain ⟨m, h1, h2⟩ := ih _ e2
    exact ⟨m, by rw [smalls, e1, Option.bind_some, h1]; rfl, h2⟩
theorem small_bmod {x : ℤ} {m : ℕ} (hm : 2 ^ 32 ≤ m) (h : |x| < 2 ^ 31) : x.bmod m = x := by
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem low_four (v : U8) : (v &&& 15#u8).val = v.val % 16 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod v.val 4
theorem small_spec {t i x j} (s : mldsa.keccak.Stream) (h : Gives s t i) (e : small t i = some (x, j)) :
    dealer.small s ⦃ r s' => r.val = x ∧ Gives s' t j ⦄ := by
  unfold dealer.small dealer.small_loop
  refine spec_bind (ghost_loop _ (fun g (z : mldsa.keccak.Stream × Array U8 1#usize) =>
      if (z.2.val[0]!).val % 16 < 9 then g = 0 ∧ Gives z.1 t j ∧ 4 - ((z.2.val[0]!).val % 16 : ℕ) = x
      else ∃ a, g = j - a + 1 ∧ Gives z.1 t a ∧ small t a = some (x, j))
    (fun r => (r.2.val[0]!).val % 16 < 9 ∧ Gives r.1 t j ∧ 4 - ((r.2.val[0]!).val % 16 : ℕ) = x) ?_ (j - i + 1) _
    (by split; exacts [absurd ‹_› (show ¬ 15 % 16 < 9 by decide), ⟨i, rfl, h, e⟩])) ?_
  · rintro g ⟨s, b⟩ hI
    unfold dealer.small_loop.body
    dsimp only at hI
    step with Mldsa.read_spec b 0#usize (by decide) as ⟨v, hv⟩
    have lv := low_four v
    simp only [lift, bind_tc_ok, ct.open, decide_eq_true_eq, Array.to_slice_mut, uncurry_apply_pair]
    have hv : v = b.val[0]! := hv
    rw [← hv] at hI
    split
    · have c : v.val % 16 < 9 := by scalar_tac
      rw [if_pos c] at hI
      exact (spec_ok _).2 (.inr ⟨_, rfl, hv ▸ c, hI.2.1, hv ▸ hI.2.2⟩)
    · rw [if_neg (by scalar_tac)] at hI
      obtain ⟨a, rfl, h1, h2⟩ := hI
      step with squeeze_array s b h1 as ⟨s2, y, e1, g1⟩
      have eb : ((b.from_slice y).val[0]!).val = (t a).val := by
        generalize b.from_slice y = w at e1
        have lw : w.val.length = 1 := w.property
        obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 lw
        rw [hu] at e1 ⊢
        have : byte u = t a := by simpa [Mldsa.read] using e1
        rw [← this]; rfl
      have far := (small_far h2).2
      by_cases c : (t a).val % 16 < 9
      · rw [small_now c] at h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
        exact .inl ⟨_, 0, rfl, by omega, by dsimp only; rw [eb, if_pos c]; exact ⟨rfl, g1, rfl⟩⟩
      · rw [small_later c] at h2
        exact .inl ⟨_, j - (a + 1) + 1, rfl, by omega, by dsimp only; rw [eb, if_neg c]; exact ⟨a + 1, rfl, g1, h2⟩⟩
  · rintro ⟨s, b⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    simp only [uncurry_apply_pair]
    step with Mldsa.read_spec b 0#usize (by decide) as ⟨v, hv⟩
    have hv : v = b.val[0]! := hv
    rw [← hv, ← low_four] at h0 h2
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨?_, h1⟩
    generalize v &&& 15#u8 = u at h0 h2 ⊢
    have c : (UScalar.hcast .I32 u).val = u.val := by
      rw [UScalar.hcast_val_eq]; exact small_bmod (m := 2 ^ 32) (by norm_num) (by rw [abs_lt]; omega)
    rw [core.num.I32.wrapping_sub_val_eq, c, ← h2]
    exact small_bmod (m := 2 ^ 32) (by norm_num) (by show |4 - (u.val : ℤ)| < _; rw [abs_lt]; omega)
theorem smalls_spec (W : Words64) {t i l j} (s : mldsa.keccak.Stream) (out : Slice SignedPoly) (hl : out.val.length ≤ 6) (h : Gives s t i)
    (e : smalls t (256 * out.val.length) i = some (l, j)) :
    dealer.smalls s out ⦃ s' r => Hold r.val out.val.length (l[·]!) ∧ Gives s' t j ⦄ := by
  unfold dealer.smalls dealer.smalls_loop
  have := umax W
  step as ⟨n, hn⟩
  have hn : n.val = 256 * out.val.length := by simpa using hn
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × Slice SignedPoly) => x.2.val.length = out.val.length ∧
    (∀ a < k, ((x.2.val[a / 256]!).val[a % 256]!).val = l[a]!) ∧
    ∃ j', Gives x.1 t j' ∧ smalls t (n.val - k) j' = some (l.drop k, j)) _ _ _ _ (by simp)
    ⟨rfl, by simp, i, h, by simpa [hn] using e⟩ ?_ ?_
  · rintro k it it' ⟨st, x⟩ hk e' ⟨h1, h2, j', h3, h4⟩
    dsimp only at h1 h2 h3
    rw [show n.val - k.val = n.val - (k.val + 1) + 1 by omega] at h4
    obtain ⟨y, m, l', e1, e2, e3⟩ := smalls_cons h4
    simp only [dealer.smalls_loop.body, e', bind_tc_ok]
    step with small_spec st h3 e2 as ⟨v, st', hv, hs⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, back, hu, hback⟩
    step as ⟨u', hu'⟩
    have ey : l[k.val]! = y := by
      have := congrArg (·[0]!) e1
      simpa [List.getElem!_eq_getElem?_getD] using this
    refine ⟨_, rfl, by simp [hback, h1], fun c hc => ?_, m, hs, by rw [e3, ← List.drop_drop, e1]; rfl⟩
    dsimp only
    rw [hback, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i q
      rw [hu', Mldsa.set_get u b v _ (by scalar_tac)]
      split
      · rw [hv, show c = k.val by omega, ey]
      · rw [hu, ← h2 c (by omega), q, getElem!_pos x.val]
    · exact h2 c (by omega)
  · rintro it it' ⟨st, x⟩ e' ⟨h1, h2, j', h3, h4⟩
    dsimp only at h1 h2 h3
    simp only [dealer.smalls_loop.body, e', bind_tc_ok]
    rw [Nat.sub_self] at h4
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
    exact (spec_ok _).2 ⟨_, rfl, ⟨h1, hn ▸ h2⟩, h3⟩
theorem norm_small (u : SignedPoly) (h : ∀ j < 256, |(u.val[j]!).val| ≤ 4) : Mldsa.norm1 (Mldsa.si u) < Fips204.q := by
  refine lt_of_le_of_lt ((Mldsa.norm1_le _ 4).2 fun j => ?_) (by decide)
  have := abs_le.1 (h j j.isLt)
  simp only [Mldsa.si, Fin.getElem_fin, Vector.getElem_ofFn]
  omega
theorem lift_spec (a : Slice SignedPoly) (out : Slice Mldsa.Poly) {n x} (ha : Hold a.val n x) (ho : out.val.length = n) (hb : ∀ k, |x k| ≤ 4) :
    dealer.lift a out ⦃ r => r.val.length = n ∧ AllRed r.val n ∧ vq r.val n = byPlace n fun k => (x k : Fq) ⦄ := by
  unfold dealer.lift dealer.lift_loop
  obtain ⟨la, ha⟩ := ha
  have cell (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < 256) : ((a.val[i]!).val[j]!).val = x (256 * i + j) := by
    have := ha (256 * i + j) (by omega)
    rwa [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at this
  refine index_loop _ (fun k (r : Slice Mldsa.Poly) => r.val.length = n ∧
    ∀ i < k, Mldsa.Red r.val[i]! ∧ Mldsa.rq r.val[i]! = Fips204.toRq (Mldsa.si a.val[i]!)) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < n := by simpa [ho] using hk
    simp only [dealer.lift_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec a k (by omega) as ⟨u, hu⟩
    step with Mldsa.lifted_spec u (norm_small u fun j hj => by rw [hu, cell _ hk j hj]; exact hb _) as ⟨w, w1, w2⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, h1], fun i hi => ?_⟩
    rw [hr, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i q; rw [q, ← hu]; exact ⟨w1, w2⟩
    · exact h2 i (by omega)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [dealer.lift_loop.body, e, bind_tc_ok]
    have hn : (Slice.len out).val = n := by simp [ho]
    rw [hn] at h2
    refine (spec_ok _).2 ⟨_, rfl, h1, ⟨h1.ge, fun i hi => (h2 i hi).1⟩, Mldsa.vq_ext fun i hi => ?_⟩
    rw [(h2 i hi).2]
    refine Vector.ext fun j hj => ?_
    simp only [byPlace, Fips204.toRq, Mldsa.si, Vector.getElem_ofFn, Vector.getElem_map, cell i hi j hj]
theorem two_pow_zero (m n : ℕ) : ((2 ^ n : ℕ) : GR m n) = 0 := by
  rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
theorem low_bits (v : I32) (k : U64) (hk : k.val = 2 ^ 17 - 1) (m : ℕ) : (((IScalar.hcast .U64 v &&& k).val : ℕ) : GR m 17) = (v.val : GR m 17) := by
  have c : ((IScalar.hcast .U64 v).val : ℤ) = v.val % 2 ^ 64 := by
    rw [IScalar.hcast_val_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp))
  rw [UScalar.val_and, hk, Nat.and_two_pow_sub_one_eq_mod]
  generalize (IScalar.hcast .U64 v).val = z at c
  have e : v.val = ((z % 2 ^ 17 : ℕ) : ℤ) + (2 ^ 17 : ℕ) * (v.val / 2 ^ 17) := by omega
  rw [e, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, two_pow_zero, zero_mul, add_zero]
theorem plain_loop (first : Array SignedPoly 5#usize) (plain : alloc.vec.Vec U64) {x} (hx : Hold first.val 5 x) (hl : plain.val.length = 1280) :
    dealer.values_wide_loop0 ⟨0#usize, profile.NONCE⟩ first plain ⦃ r => r.val.length = 1280 ∧
      ∀ k < 1280, ∀ m, (((r.val[k]!).val : ℕ) : GR m 17) = (x k : GR m 17) ⦄ := by
  unfold dealer.values_wide_loop0
  have nv := nonce_val
  refine index_loop _ (fun n (r : alloc.vec.Vec U64) => r.val.length = 1280 ∧
    ∀ k < n, ∀ m, (((r.val[k]!).val : ℕ) : GR m 17) = (x k : GR m 17)) _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro l it it' r hk e ⟨h1, h2⟩
    simp only [dealer.values_wide_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with Mldsa.read_spec first a (by scalar_tac) as ⟨u, hu⟩
    step with Mldsa.read_spec u b (by scalar_tac) as ⟨v, hv⟩
    step with g_mask 17#usize (by decide) as ⟨k, hk'⟩
    step as ⟨y, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun c hc m => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i q
      rw [low_bits v k hk', hv, hu, ha, hb, hx.2 _ (by omega), q]
    · exact h2 c (by omega) m
  · rintro it it' r e ⟨h1, h2⟩
    simp only [dealer.values_wide_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, nv ▸ h2⟩
theorem high_loop (gamma : Array I64 128#usize) (high : alloc.vec.Vec U64) {g} (hg : IsHalf gamma g) (hb : ∀ i, |g i| ≤ 20480)
    (hl : high.val.length = 128) : dealer.values_wide_loop1 ⟨0#usize, deposits.GAMMA⟩ gamma high ⦃ r => r.val.length = 128 ∧
      ∀ i : Fin 256, i.val < 128 → IsP r.val[i.val]! (g i : Fp) ⦄ := by
  unfold dealer.values_wide_loop1
  have gv : deposits.GAMMA.val = 128 := by simp [deposits.GAMMA]
  refine index_loop _ (fun n (r : alloc.vec.Vec U64) => r.val.length = 128 ∧ ∀ i : Fin 256, i.val < n → IsP r.val[i.val]! (g i : Fp))
    _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro l it it' r hk e ⟨h1, h2⟩
    simp only [dealer.values_wide_loop1.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec gamma l (by scalar_tac) as ⟨u, hu⟩
    step with p_prime as ⟨P, hP⟩
    have eu : u.val = g ⟨l.val, by omega⟩ := hu ▸ hg ⟨l.val, by omega⟩ (by show l.val < 128; omega)
    have bu := abs_le.1 (eu ▸ hb ⟨l.val, by omega⟩)
    have wP : wideP = 362484545617921 := by decide
    have c1 : (UScalar.hcast .I64 P).val = wideP := by
      rw [UScalar.hcast_val_eq, hP, wP]; decide
    have c2 : (core.num.I64.wrapping_add u (UScalar.hcast .I64 P)).val = u.val + wideP := by
      rw [core.num.I64.wrapping_add_val_eq, c1, wP]
      exact Int.bmod_eq_of_le (m := 2 ^ 64) (by omega) (by omega)
    generalize core.num.I64.wrapping_add u (UScalar.hcast .I64 P) = w at c2
    have c3 : ((IScalar.hcast .U128 w).val : ℤ) = u.val + wideP := by
      rw [IScalar.hcast_val_eq, c2, wP]
      show ((((u.val + (362484545617921 : ℕ)) % (2 ^ 128 : ℤ)).toNat : ℕ) : ℤ) = _
      omega
    step with p_reduce (IScalar.hcast .U128 w) (by omega) as ⟨z, hz⟩
    step as ⟨y, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun c hc => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i q
      rw [show c = ⟨l.val, by omega⟩ from Fin.ext q]
      rwa [← Int.cast_natCast, c3, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, eu] at hz
    · exact h2 c (by omega)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [dealer.values_wide_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, gv ▸ h2⟩
theorem values_wide_spec (first : Array SignedPoly 5#usize) (gamma : Array I64 128#usize) {x g} (hx : Hold first.val 5 x) (hg : IsHalf gamma g)
    (hb : ∀ i, |g i| ≤ 20480) : dealer.values_wide first gamma ⦃ plain high => plain.val.length = 1280 ∧
      (∀ k < 1280, ∀ m, (((plain.val[k]!).val : ℕ) : GR m 17) = (x k : GR m 17)) ∧ high.val.length = 128 ∧
      ∀ i : Fin 256, i.val < 128 → IsP high.val[i.val]! (g i : Fp) ⦄ := by
  unfold dealer.values_wide
  have gv : deposits.GAMMA.val = 128 := by simp [deposits.GAMMA]
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 profile.NONCE rfl as ⟨plain, _, lp⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 deposits.GAMMA rfl as ⟨high, _, lh⟩
  step with plain_loop first plain hx (lp.trans nonce_val) as ⟨a, a1, a2⟩
  step with high_loop gamma high hg hb (lh.trans gv) as ⟨b, b1, b2⟩
  exact ⟨a1, a2, b1, b2⟩
theorem add_loop (a t : Array Mldsa.Poly 6#usize) (ha : AllRed a.val 6) (ht : AllRed t.val 6) :
    dealer.group_of_loop ⟨0#usize, 6#usize⟩ a t ⦃ r => AllRed r.val 6 ∧ vq r.val 6 = Fips204.add (vq t.val 6) (vq a.val 6) ⦄ := by
  unfold dealer.group_of_loop
  refine index_loop _ (fun k (x : Array Mldsa.Poly 6#usize) => (∀ i < k, Mldsa.Red x.val[i]! ∧
    Mldsa.rq x.val[i]! = Vector.zipWith (· + ·) (Mldsa.rq t.val[i]!) (Mldsa.rq a.val[i]!)) ∧ ∀ i, k ≤ i → x.val[i]! = t.val[i]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < 6 := by simpa using hi
    simp only [dealer.group_of_loop.body, e, bind_tc_ok, ct.open_slice, lift]
    step as ⟨u, back, hu, hb⟩
    step with Mldsa.read_spec as ⟨v, hv⟩
    obtain rfl : u = t.val[i.val]! := by rw [← h2 _ le_rfl, hu, getElem!_pos]
    have := ht.2 _ hi
    have : Mldsa.Red v := hv ▸ ha.2 _ hi
    step as ⟨w, w1, w2⟩
    have g (j : ℕ) : (back w).val[j]! = if j = i.val then w else x.val[j]! := by rw [hb]; exact Mldsa.set_get x i w j hi
    step with Mldsa.read_spec as ⟨y1, hy1⟩
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · rw [g]
      split
      · rename_i c; exact ⟨w1, by rw [c, w2, hv]⟩
      · exact h1 j (by omega)
    · rw [g, if_neg (by omega)]; exact h2 j (by omega)
  · rintro it it' x e ⟨h1, -⟩
    simp only [dealer.group_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨by simp, fun j hj => (h1 j hj).1⟩, Mldsa.vq_ext fun j hj => ?_⟩
    rw [(h1 j hj).2, Fips204.add, Vector.getElem_zipWith, Mldsa.vq_getElem, Mldsa.vq_getElem]
theorem group_of_spec (p : Profile) (holders setup : Array U8 64#usize) (s1 : Array Mldsa.Poly 5#usize) (s2 : Array Mldsa.Poly 6#usize)
    (s : mldsa.keccak.Stream) {t i} (h : Row p) (h1 : AllRed s1.val 5) (h2 : AllRed s2.val 6) (hs : Gives s t i) :
    dealer.group_of p holders setup s1 s2 s ⦃ r s' => match r with
    | .Ok g => expandA ml65 real used (read t i 32) ≠ none ∧ FitGroup g ∧ g.profile = p ∧ g.holders = holders ∧ g.setup = setup ∧
        bytes g.kid.val = read t (i + 32) 64 ∧ rho g = read t i 32 ∧ Gives s' t (i + 96) ∧
        tOf g = Fips204.add ((matrixVectorNTT (matrixOf ml65 real used (rho g)) ((vq s1.val 5).map ntt)).map intt) (vq s2.val 6)
    | .Err e => e = .Test ∧ expandA ml65 real used (read t i 32) = none ⦄ := by
  unfold dealer.group_of
  simp only [lift, bind_tc_ok, ct.open, Array.to_slice_mut, uncurry_apply_pair]
  step with squeeze_array s _ hs as ⟨st, y, hy, hs1⟩
  generalize (Array.repeat 32#usize 0#u8).from_slice y = ρ at *
  have hy : bytes ρ.val = read t i 32 := hy
  step with Mldsa.try_expand_a_exact .MlDsa65 ρ as ⟨m, whole, hm, _, hw⟩
  have hw : whole = (expandA ml65 real used (read t i 32)).isSome := hy ▸ hw
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, Option.not_isSome_iff_eq_none.1 (hw ▸ ‹¬ whole = true›)⟩
  have some' : expandA ml65 real used (read t i 32) ≠ none := Option.isSome_iff_ne_none.1 (hw ▸ ‹whole = true›)
  step with Mldsa.times_spec m _ s1.to_slice (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice hm
    (by rw [to_slice_val]; exact h1) (by rw [to_slice_val, Array.repeat_val, List.length_replicate]; exact le_rfl) as ⟨u, u1, u2, u3⟩
  have lu : u.val.length = 6 := by simpa using u3.1
  have fu := Array.from_slice_val (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) u lu
  step with add_loop s2 _ h2 (by rw [fu]; exact u1) as ⟨w, w1, w2⟩
  step with squeeze_array st _ hs1 as ⟨st2, z, hz, hs2⟩
  generalize (Array.repeat 64#usize 0#u8).from_slice z = salt at *
  step with group_new_spec p _ ρ w h w1 as ⟨o, ho⟩
  cases o with
  | none => exact absurd (hy ▸ ho) some'
  | some g =>
    obtain ⟨fit, g1, g2, g3, g4⟩ := ho
    obtain ⟨e1, e2, e3⟩ : g.holders = holders ∧ g.setup = setup ∧ g.kid = salt := by simpa [Array.make] using g2
    simp only [core.option.Option.ok_or, bind_tc_ok, spec_ok]
    refine ⟨some', fit, g1, e1, e2, e3 ▸ hz, g3.trans hy, hs2, ?_⟩
    rw [to_slice_val] at u2
    rw [tOf, g4, w2, fu, g3]
    exact congrArg (fun y : Vector Rq 6 => Fips204.add y (vq s2.val 6)) u2

end Refine.Serac.Proof.Dealer
