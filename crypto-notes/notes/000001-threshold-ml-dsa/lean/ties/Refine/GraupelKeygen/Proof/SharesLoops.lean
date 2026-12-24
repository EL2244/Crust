import Refine.GraupelKeygen.Proof.Base
import Refine.GraupelKeygen.Proof.SharesPoly
import Refine.GraupelReshare.Proof.Poly
import Refine.Graupel.Proof.Gauss
/-! # src/claims.rs: sums modulo a prime of Q -/
noncomputable section
namespace Refine.GraupelKeygen.Shares
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
open Refine.GraupelReshare (lagrange_any)
open Refine.GraupelReshare.Values (prodOff weight_any)
open Refine.GraupelReshare.Poly (push_loop)

theorem get_nats {ty} {l : List (UScalar ty)} {n} {f : ℕ → ℕ} (h : nats l = upTo n f) {i} (hi : i < l.length) : l[i].val = f i := by
  have := congrArg (·[i]?) h
  have hn : i < n := by have := congrArg List.length h; simp at this; omega
  simpa [nats, upTo, hi, hn] using this
theorem len_nats {ty} {l : List (UScalar ty)} {n} {f : ℕ → ℕ} (h : nats l = upTo n f) : l.length = n := by
  simpa using congrArg List.length h
theorem nats_of {ty} {l : List (UScalar ty)} {n} {f : ℕ → ℕ} (hl : l.length = n) (h : ∀ j (h : j < l.length), l[j].val = f j) :
    nats l = upTo n f := List.ext_getElem (by simpa) fun i h1 _ => by simpa [nats] using h i (by simpa using h1)
theorem prime_at (i : Usize) (hi : i.val < 6) :
    Array.index_usize graupel_fhe.opening.PRIMES i ⦃ p => p.val = GraupelFhe.prime i.val ⦄ := by
  have e := (Refine.Graupel.primes_val i hi).1
  rw [getElem!_pos _ _ (by scalar_tac)] at e
  step as ⟨p, hp⟩
  exact hp ▸ e

theorem dot_spec (a b : Slice U64) (p : U64) (n : ℕ) (f g : ℕ → ℕ) (ha : nats a.val = upTo n f) (hb : nats b.val = upTo n g)
    (hp : 0 < p.val ∧ p.val < 2 ^ 30) (hf : ∀ i < n, f i < p.val) (hg : ∀ i < n, g i < p.val) :
    claims.dot a b p ⦃ r => r.val < p.val ∧ (r.val : ZMod p.val) = ∑ i ∈ Finset.range n, (f i : ZMod p.val) * g i ⦄ := by
  have la := len_nats ha; have lb := len_nats hb
  unfold claims.dot claims.dot_loop
  refine index_loop _ (fun k (r : U64) => r.val < p.val ∧ (r.val : ZMod p.val) = ∑ i ∈ Finset.range k, (f i : ZMod p.val) * g i)
    _ _ _ _ (by simp) (by simpa using hp.1) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < n := by simpa [la] using hi
    simp only [claims.dot_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : x.val = f i := hx ▸ get_nats ha _
    have ey : y.val = g i := hy ▸ get_nats hb _
    have := hf i hi; have := hg i hi
    have : f i * g i < 2 ^ 60 := by nlinarith [hp.2]
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by rw [hu]; exact Nat.mod_lt _ hp.1, ?_⟩
    rw [hu, ZMod.natCast_mod, hw, hz, Finset.sum_range_succ, ← h2, ex, ey]; push_cast; rfl
  · rintro it it' s e h
    simp only [claims.dot_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [la] using h⟩

theorem rem_spec (x y : I64) (h : 0 < y.val) : core.num.I64.rem_euclid x y ⦃ r => r.val = x.val % y.val ⦄ := by
  unfold core.num.I64.rem_euclid
  rw [if_neg (by omega)]
  have h0 := Int.emod_nonneg x.val h.ne'; have h1 := Int.emod_lt_of_pos x.val h
  have : y.val < 2 ^ 63 := by scalar_tac
  have := IScalar.tryMk_eq .I64 (x.val % y.val)
  cases e : IScalar.tryMk .I64 (x.val % y.val) <;> rw [e] at this <;> simp_all [IScalar.inBounds]; omega

theorem reduced_spec (x : Slice I64) (p : U64) (n : ℕ) (f : ℕ → ℤ) (hx : ints x.val = upTo n f) (hp : 0 < p.val ∧ p.val < 2 ^ 30) :
    claims.reduced x p ⦃ v => nats v.val = upTo n fun i => (f i : ZMod p.val).val ⦄ := by
  have lx : x.val.length = n := by simpa using congrArg List.length hx
  have := usize_big
  unfold claims.reduced claims.reduced_loop
  refine spec_mono (push_loop _ (fun j (y : U64) => y.val = (f j : ZMod p.val).val) _ _ rfl ?_ ?_) fun v h =>
    nats_of (by simpa [lx] using h.1) h.2
  · intro i it it' v hi e hv
    have hi : i.val < n := by simpa [lx] using hi
    simp only [claims.reduced_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨a, ha⟩
    have ea : a.val = f i := by
      have := congrArg (·[i.val]?) hx
      simpa [ints, upTo, hi, lx, ha] using this
    have ep : (UScalar.hcast .I64 p).val = p.val := Refine.Graupel.Sampler.hcast_small p (by omega)
    step with rem_spec a (UScalar.hcast .I64 p) (by omega) as ⟨r, hr⟩
    have h0 := Int.emod_nonneg a.val (show (p.val : ℤ) ≠ 0 by omega); have h1 := Int.emod_lt_of_pos a.val (show (0 : ℤ) < p.val by omega)
    have er : ((IScalar.hcast .U64 r).val : ℤ) = r.val := by
      rw [ep] at hr
      rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp)), Int.emod_eq_of_lt (by omega) (by simp only [UScalarTy.numBits]; omega)]
    have : v.val.length < Usize.max := by have := x.property; omega
    step as ⟨v', hv'⟩
    refine ⟨_, _, rfl, hv', ?_⟩
    have : NeZero p.val := ⟨by omega⟩
    exact Int.ofNat_inj.1 (er.trans (by rw [hr, ep, ea, ZMod.val_intCast]))
  · intro it it' v e
    simp [claims.reduced_loop.body, e]

theorem lagrange_field (points : Slice U8) (x a : U8) : graupel.sharing.lagrange points x a ⦃ k => ∀ i < 6, k.val[i]!.val < GraupelFhe.prime i ∧
    (k.val[i]!.val : ZMod (GraupelFhe.prime i)) = prodOff _ (nats points.val) x.val a.val * (prodOff _ (nats points.val) a.val a.val)⁻¹ ⦄ := by
  unfold graupel.sharing.lagrange graupel.sharing.lagrange_loop graupel_fhe.opening.LIMBS
  refine spec_mono (fill_loop _ (fun i (y : U64) => y.val < GraupelFhe.prime i ∧ (y.val : ZMod (GraupelFhe.prime i)) =
      prodOff _ (nats points.val) x.val a.val * (prodOff _ (nats points.val) a.val a.val)⁻¹) _ _ _ (by simp) (by simp)
    ?_ ?_) fun r hr i hi => hr.1 i (by simp) (by simpa using hi)
  · rintro i it it' y - hi en - -
    have hi' : i.val < 6 := by scalar_tac
    obtain ⟨-, e2, e3⟩ := Refine.Graupel.primes_val i hi'
    unfold graupel.sharing.lagrange_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step with prime_at i hi' as ⟨p, e⟩
    step with weight_any points x a p (e ▸ Refine.Graupel.six_prime hi') (by omega) (by omega) as ⟨w, lw, hw⟩
    step as ⟨y', hy'⟩
    rw [e] at hw lw
    exact ⟨w, lw, hw, by rw [hy']⟩
  · rintro it it' y en
    simp only []
    unfold graupel.sharing.lagrange_loop.body
    simp [en]

/-- The weights, each under a property P of its call. -/
theorem weights_at_any (points : Slice U8) (x : Usize) (P : U8 → Array U64 6#usize → Prop)
    (h : ∀ a ∈ points.val, graupel.sharing.lagrange points (UScalar.cast .U8 x) a ⦃ P a ⦄) :
    claims.weights_at points x ⦃ w => w.val.length = points.val.length ∧ ∀ j (h : j < w.val.length), P points.val[j]! w.val[j] ⦄ := by
  unfold claims.weights_at claims.weights_at_loop
  refine spec_mono (push_loop _ (fun j y => P points.val[j]! y) _ _ rfl ?_ ?_) fun v h => ⟨by simpa using h.1, h.2⟩
  · intro i it it' v hi e hv
    have hi : i.val < points.val.length := by simpa using hi
    simp only [claims.weights_at_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨a, ha⟩
    step with h a (ha ▸ List.getElem_mem _) as ⟨k, hk⟩
    have : v.val.length < Usize.max := by have := points.property; omega
    step as ⟨v', hv'⟩
    exact ⟨_, _, rfl, hv', by rwa [getElem!_pos points.val i.val hi, ← ha]⟩
  · intro it it' v e
    simp [claims.weights_at_loop.body, e]

/-- The lists hold 60 values for each party, each below the prime of its claim. -/
theorem fit_at_spec (points : Slice U8) (x : Usize) (lists due : Slice U64) (T N : ℕ) (y : ℕ → ℕ → ℕ) (d : ℕ → ℕ)
    (hp : nats points.val = List.range' 1 T) (hT : T ≤ N) (hN : N ≤ 128) (hx : x.val ≤ 128)
    (hl : nats lists.val = upTo (60 * N) fun n => y (n / 60 + 1) (n % 60)) (hy : ∀ i, ∀ k < 60, y i k < GraupelFhe.prime (k / 10))
    (hd : nats due.val = upTo 60 d) (sd : ∀ k < 60, d k < GraupelFhe.prime (k / 10)) :
    claims.fit_at points x lists due ⦃ b => b ↔ ∀ k < 60, through (GraupelFhe.prime (k / 10)) T (fun i => y i k) x.val = d k ⦄ := by
  have lp : points.val.length = T := by simpa using congrArg List.length hp
  have ll := len_nats hl; have ld := len_nats hd
  have ex : (UScalar.cast .U8 x).val = x.val := by scalar_tac
  unfold claims.fit_at
  step with weights_at_any points x _ (fun a _ => lagrange_field points _ a) as ⟨w, lw, hw⟩
  step as ⟨c, hc⟩
  unfold claims.fit_at_loop0
  refine spec_mono (all_loop _ (fun k => through (GraupelFhe.prime (k / 10)) T (fun i => y i k) x.val = d k) _ _ _ (by simp) ?_ ?_)
    fun b hb => by simpa [hc] using hb
  · intro k it it' b _ hk e
    have hk : k.val < 60 := by omega
    simp only [claims.fit_at_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have ten : claims.ON_SHARES_EACH.val = 10 := by simp [claims.ON_SHARES_EACH]
    step as ⟨l, hl'⟩
    have el : l.val = k.val / 10 := by rw [hl', ten]
    have l6 : l.val < 6 := by omega
    obtain ⟨-, e2, e3⟩ := Refine.Graupel.primes_val l l6
    have inner : claims.fit_at_loop0_loop0 ⟨0#usize, points.len⟩ lists w k l 0#u64 ⦃ r => r.val < GraupelFhe.prime l.val ∧
        (r.val : ZMod (GraupelFhe.prime l.val)) = through (GraupelFhe.prime l.val) T (fun i => y i k) x.val ⦄ := by
      unfold claims.fit_at_loop0_loop0
      refine index_loop _ (fun j (r : U64) => r.val < GraupelFhe.prime l.val ∧ (r.val : ZMod (GraupelFhe.prime l.val)) =
        ∑ i ∈ Finset.range j, wt (GraupelFhe.prime l.val) T x.val (i + 1) * y (i + 1) k) _ _ _ _ (by simp) (by simp; omega) ?_ ?_
      · rintro i it it' s hi e ⟨h1, h2⟩
        have hi : i.val < T := by simpa [lp] using hi
        simp only [claims.fit_at_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        step as ⟨a, ha⟩
        step as ⟨u, hu⟩
        step as ⟨c', hc'⟩
        step as ⟨j, hj⟩
        step as ⟨j', hj'⟩
        step as ⟨z, hz⟩
        have ez : z.val = y (i.val + 1) k.val := by
          rw [hz, get_nats hl, hj', hj, hc']
          congr 1 <;> omega
        obtain ⟨lu, eu⟩ := hw i.val (by omega) l.val l6
        have ep : points.val[i.val]!.val = i.val + 1 := by
          have := congrArg (·[i.val]?) hp
          rw [getElem!_pos _ _ (by omega)]
          simpa [nats, hi, lp, add_comm] using this
        rw [← ha, getElem!_pos _ _ (by scalar_tac), ← hu] at lu eu
        rw [hp, ex, ep] at eu
        have := hy (i.val + 1) k hk
        rw [← el] at this
        have : u.val * z.val < 2 ^ 56 := by nlinarith
        step as ⟨m, hm⟩
        step as ⟨t, ht⟩
        step with prime_at l l6 as ⟨p, e'⟩
        step as ⟨r, hr⟩
        refine ⟨_, rfl, by rw [hr, e']; exact Nat.mod_lt _ (by omega), ?_⟩
        rw [hr, e', ZMod.natCast_mod, ht, hm, Finset.sum_range_succ, ← h2, wt, ← eu, ez]; push_cast; rfl
      · rintro it it' s e h
        simp only [claims.fit_at_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, by simpa [lp, through] using h⟩
    step with inner as ⟨r, lr, hr⟩
    split
    · step as ⟨z, hz⟩
      have ez : z.val = d k := hz ▸ get_nats hd _
      refine ⟨_, rfl, ?_⟩
      have := sd k hk
      rw [← el] at this ⊢
      simp only [decide_eq_true_eq, ‹b = true›, true_and]
      rw [← hr, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt lr, Nat.mod_eq_of_lt this, ← ez]
      exact ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
    · simp [*]
  · intro it it' b e
    simp [claims.fit_at_loop0.body, e]
end Refine.GraupelKeygen.Shares
