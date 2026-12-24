import Refine.GraupelKeygen.Proof.Digits
import Refine.GraupelKeygen.Proof.SharesLoops
/-! # src/claims.rs: the lists on shares and K5 -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
variable {v : Public}
namespace Shares
omit X in theorem target_shares : ∀ k < 60, target (188 + k) = .shares (.ofNat 6 (k / 10)) := by
  intro k hk
  have : ∀ k : Fin 60, (match target (188 + k) with | .shares l => l.val | _ => 6) = k.val / 10 := by decide +kernel
  have := this ⟨k, hk⟩
  dsimp only at this
  split at this
  · rename_i l e; rw [e]; congr 1; exact Fin.ext (by simp; omega)
  · omega
omit X in theorem limb_prime {k : ℕ} (hk : k < 60) : primeQ (.ofNat 6 (k / 10)) = GraupelFhe.prime (k / 10) := by
  rw [primeQ_eq]; congr 1; simp; omega
omit X in theorem six_tens {α : Type} (f : Fin 6 → ℕ → α) :
    (List.ofFn fun l => upTo 10 (f l)).flatten = upTo 60 fun k => f (.ofNat 6 (k / 10)) (k % 10) := by
  simp [List.ofFn_succ, upTo, List.range_succ]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
omit X in theorem flat_lists {α : Type} (g : ℕ → ℕ → α) : ∀ N, (List.range N).flatMap (fun i => upTo 60 (g i)) = upTo (60 * N) fun n => g (n / 60) (n % 60)
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.flatMap_append, flat_lists g N, Nat.mul_succ, upTo_add, List.flatMap_singleton]
    congr 1
    exact upTo_congr fun i hi => by congr 1 <;> omega

omit X in
/-- A run of 32 products stays below 2^62. -/
theorem run_spec (beta : alloc.vec.Vec U64) (point : Slice U32) (a b : Usize) (s : U64) (β w : ℕ → ℕ) (hb : b.val = a.val + 32) (hl : b.val ≤ 15360)
    (hβ : nats beta.val = upTo 15360 β) (lw : 15360 ≤ point.val.length) (hw : ∀ i (h : i < point.val.length), i < 15360 → point.val[i].val = w i)
    (small : ∀ i < 15360, β i < 2 ^ 28 ∧ w i < 2 ^ 28) (hs : s.val < 2 ^ 28) :
    claims.listed_loop0_loop0_loop0 ⟨a, b⟩ beta point s ⦃ r => r.val < 2 ^ 62 ∧
      r.val + ∑ i ∈ Finset.range a.val, β i * w i = s.val + ∑ i ∈ Finset.range b.val, β i * w i ⦄ := by
  have lβ := len_nats hβ
  unfold claims.listed_loop0_loop0_loop0
  refine index_loop _ (fun k (r : U64) => a.val ≤ k ∧ r.val ≤ s.val + (k - a.val) * 2 ^ 56 ∧
    r.val + ∑ i ∈ Finset.range a.val, β i * w i = s.val + ∑ i ∈ Finset.range k, β i * w i) _ _ _ _ (by omega) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h0, h1, h2⟩
    simp only [claims.listed_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : x.val = β i := hx ▸ get_nats hβ _
    have ey : (UScalar.cast .U64 y).val = w i := by rw [← hw i (by omega) (by omega), ← hy]; scalar_tac
    obtain ⟨s1, s2⟩ := small i (by omega)
    have : β i * w i < 2 ^ 56 := by nlinarith
    have em : (core.num.U64.wrapping_mul x (UScalar.cast .U64 y)).val = β i * w i := by
      rw [core.num.U64.wrapping_mul_val_eq, ex, ey, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
    have ea : (core.num.U64.wrapping_add r (core.num.U64.wrapping_mul x (UScalar.cast .U64 y))).val = r.val + β i * w i := by
      rw [core.num.U64.wrapping_add_val_eq, em, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
    exact ⟨_, rfl, by omega, by rw [ea]; omega, by rw [ea, Finset.sum_range_succ]; omega⟩
  · rintro it it' r e ⟨_, h1, h2⟩
    simp only [claims.listed_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by omega, h2⟩

omit X in
theorem runs_spec (beta : alloc.vec.Vec U64) (point : Slice U32) (l n : Usize) (s : U64) (β w : ℕ → ℕ) (hn : n.val = 480) (l6 : l.val < 6)
    (hβ : nats beta.val = upTo 15360 β) (lw : 15360 ≤ point.val.length) (hw : ∀ i (h : i < point.val.length), i < 15360 → point.val[i].val = w i)
    (small : ∀ i < 15360, β i < 2 ^ 28 ∧ w i < 2 ^ 28) (hs : s.val < GraupelFhe.prime l.val) :
    claims.listed_loop0_loop0 ⟨0#usize, n⟩ beta l point s ⦃ r => r.val < GraupelFhe.prime l.val ∧
      (r.val : ZMod (GraupelFhe.prime l.val)) = s.val + ∑ i ∈ Finset.range 15360, (β i : ZMod (GraupelFhe.prime l.val)) * w i ⦄ := by
  obtain ⟨-, e2, e3⟩ := Refine.Graupel.primes_val l l6
  unfold claims.listed_loop0_loop0
  refine index_loop _ (fun k (r : U64) => r.val < GraupelFhe.prime l.val ∧ (r.val : ZMod (GraupelFhe.prime l.val)) =
    s.val + ∑ i ∈ Finset.range (32 * k), (β i : ZMod (GraupelFhe.prime l.val)) * w i) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    simp only [claims.listed_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    step with run_spec beta point a b r β w (by omega) (by omega) hβ lw hw small (by omega) as ⟨t, lt, ht⟩
    have et : (UScalar.hcast .I64 t).val = t.val := Refine.Graupel.Sampler.hcast_small t (by omega)
    step with prime_at l l6 as ⟨p, ep⟩
    step with residues_spec (Array.make 1#usize [UScalar.hcast .I64 t]).to_slice p (by omega) (fun a ha => by
      rw [show a = UScalar.hcast .I64 t by simpa using ha, et, abs_of_nonneg (by positivity)]; exact_mod_cast lt) as ⟨z, hz⟩
    simp only [Refine.Graupel.Residues.zz_get, bind_tc_ok]
    have hz : nats z.val.val = upTo 1 fun _ => (t.val : ZMod p.val).val := by simpa [ints, upTo, et] using hz
    have := len_nats hz
    step as ⟨u, hu⟩
    have eu : (UScalar.cast .U64 u).val = (t.val : ZMod p.val).val := by rw [← get_nats hz (i := 0) (by omega), hu]; scalar_tac
    have : NeZero (GraupelFhe.prime l.val) := ⟨by omega⟩
    rw [ep] at eu
    refine ⟨_, rfl, by rw [eu]; exact ZMod.val_lt _, ?_⟩
    have := congrArg (Nat.cast (R := ZMod (GraupelFhe.prime l.val))) ht
    push_cast at this
    rw [eu, ZMod.natCast_zmod_val, ← hj, ← hb]
    rw [← ha] at h2
    linear_combination this + h2
  · rintro it it' r e h
    simp only [claims.listed_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [hn] using h⟩
end Shares
open Shares

omit X in theorem weights_at_spec (points : Slice U8) (x : Usize) (hp : points.val.Nodup) (hl : ∀ y ∈ points.val, y.val ≤ 128) (hx : x.val ≤ 128) :
    claims.weights_at points x ⦃ w => List.Forall₂ (fun k (a : U8) => Refine.GraupelFhe.Scalar k
      (Graupel.Reshare.basis (fun n : ℕ => (n : ZQ)) (nats points.val).toFinset x.val a.val)) w.val points.val ⦄ := by
  have ex : (UScalar.cast .U8 x).val = x.val := by scalar_tac
  refine spec_mono (weights_at_any points x (fun a k => Refine.GraupelFhe.Scalar k
    (Graupel.Reshare.basis (fun n : ℕ => (n : ZQ)) (nats points.val).toFinset x.val a.val)) fun a ha =>
      ex ▸ Refine.GraupelReshare.lagrange_any points _ a hp hl (by omega) ha) fun w ⟨lw, hw⟩ => ?_
  refine List.forall₂_iff_get.2 ⟨lw, fun i h1 h2 => ?_⟩
  have := hw i h1
  rwa [getElem!_pos points.val i h2] at this
theorem listed_spec (h : Lawful U) (sid) (coin : Slice U64) (points : Slice U32) (x : ℕ → ZQ) (hs : bytes sid.val = v.sid)
    (hc : Holding coin.val (v.coin 2)) (hl : (v.coin 2).length = 12) (hx : Limbs 15420 points.val x) :
    claims.listed sid coin points ⦃ y => nats y.val = (List.ofFn fun l : Fin 6 => upTo 10 fun k => (v.listed U x l k).val).flatten ⦄ := by
  obtain ⟨w, -, hh, -, hf⟩ := h
  have := usize_big
  unfold claims.listed
  step with claims_spec hf as ⟨all, hall⟩
  have la : all.val.length = 248 := by simpa using hall.length_eq
  step as ⟨c, hc1⟩
  step as ⟨a, ha⟩
  step as ⟨c2, hc2⟩
  step as ⟨n, hn⟩
  unfold claims.listed_loop0
  rw [six_tens]
  refine spec_mono (Refine.GraupelReshare.Poly.push_loop _ (fun k (y : U64) => y.val = (v.listed U x (.ofNat 6 (k / 10)) (k % 10)).val) _ _ rfl ?_ ?_)
    fun r hr => nats_of (by simpa [hn] using hr.1) hr.2
  · intro k it it' out hk e ho
    have hk : k.val < 60 := by omega
    have op : draws.places.OPENING.val = 15360 := by simp [draws.places.OPENING]
    simp only [claims.listed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with on_shares_spec hh sid coin _ hc hl a k (by scalar_tac) hk as ⟨beta, l, el, hβ⟩
    have l6 : l.val < 6 := by omega
    obtain ⟨-, e2, e3⟩ := Refine.Graupel.primes_val l l6
    have lx := hx.1
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    have e2' : i2.val = 15420 * l.val := by rw [h2, h1, h0, op]; ring
    have e6 : i6.val = 15420 * l.val + 15420 := by rw [h6, h5, h4, h3, op]; ring
    step as ⟨point, hp, lp⟩
    have lp : point.val.length = 15420 := by scalar_tac
    have at' (i : ℕ) (h : i < point.val.length) : point.val[i].val = (x i).val % GraupelFhe.prime l.val := by
      rw [← hx.2 l l6 i (by omega), getElem!_pos points.val _ (by omega)]
      simp [hp, List.slice, e2']
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    have es : (UScalar.cast .U64 i8).val = (x (15360 + k.val)).val % GraupelFhe.prime l.val := by
      rw [← op, ← h7, ← at' _ (by omega), ← h8]; scalar_tac
    have ep : primeQ (.ofNat 6 (k.val / 10)) = GraupelFhe.prime l.val := by rw [limb_prime hk, el]
    step with runs_spec beta point l i9 _ _ (fun i => (x i).val % GraupelFhe.prime l.val) (by rw [h9, op]) l6 hβ (by omega)
      (fun i h _ => at' i h) (fun i _ => ⟨(ZMod.val_lt _).trans (by omega), (Nat.mod_lt _ (by omega)).trans e3⟩)
      (by rw [es]; exact Nat.mod_lt _ (by omega)) as ⟨r, lr, hr⟩
    step as ⟨out', ho'⟩
    refine ⟨_, _, rfl, ho', ?_⟩
    rw [← ep] at lr hr es
    rw [← ZMod.val_cast_of_lt lr, hr, es, Public.listed, Public.drawn, hs]
    have e1 : 188 + 10 * (Fin.ofNat 6 (k.val / 10)).val + k.val % 10 = 188 + k.val := by simp; omega
    have e2 : 15360 + 10 * (Fin.ofNat 6 (k.val / 10)).val + k.val % 10 = 15360 + k.val := by simp; omega
    simp only [e1, e2, ZMod.natCast_mod, ZMod.natCast_zmod_val, add_comm]
  · intro it it' out e
    simp [claims.listed_loop0.body, e]
theorem shares_fit_spec (h : Lawful U) (sid) (coin sums : Slice U64) (opened : Slice I64) (lists : Slice U64) (t : Usize) (N : ℕ) (J : List Fp)
    (y : ℕ → Fin 6 → ℕ → ℕ) (hs : bytes sid.val = v.sid) (hc : Holding coin.val (v.coin 2)) (hl : (v.coin 2).length = 12)
    (hJ : Holding sums.val J) (lJ : J.length = 4364) (ho : ints opened.val = upTo 15360 fun j => v.opened (At.ok + j))
    (hN : 2 ≤ t.val ∧ t.val ≤ N ∧ N ≤ 128) (hy : ∀ i l k, y i l k < primeQ l)
    (hlists : nats lists.val = (List.range N).flatMap fun i => (List.ofFn fun l : Fin 6 => upTo 10 (y (i + 1) l)).flatten) :
    claims.shares_fit sid coin sums opened lists t ⦃ b => b ↔ v.K5 U t.val N J fun i l k => y i l k ⦄ := by
  obtain ⟨w, -, hh, -, hf⟩ := h
  have := usize_big
  have hlists : nats lists.val = upTo (60 * N) fun n => y (n / 60 + 1) (.ofNat 6 (n % 60 / 10)) (n % 60 % 10) := by
    simp only [hlists, six_tens]
    exact flat_lists (fun i k => y (i + 1) (.ofNat 6 (k / 10)) (k % 10)) N
  have ll := len_nats hlists
  have ls : sums.val.length = 4364 := by simpa [lJ] using congrArg List.length hJ
  have hy' (i k : ℕ) (hk : k < 60) : y i (.ofNat 6 (k / 10)) (k % 10) < GraupelFhe.prime (k / 10) := limb_prime hk ▸ hy ..
  let d (k : ℕ) : ZMod (primeQ (.ofNat 6 (k / 10))) :=
    Public.joinedAt J (188 + k) - ∑ j ∈ Finset.range 15360, v.drawn U (188 + k) (primeQ (.ofNat 6 (k / 10))) j * v.opened (At.ok + j)
  unfold claims.shares_fit
  step with claims_spec hf as ⟨all, hall⟩
  have la : all.val.length = 248 := by simpa using hall.length_eq
  have claim (c : ℕ) (h : c < all.val.length) : ClaimIs all.val[c] c := by simpa using (List.forall₂_iff_get.1 hall).2 c h (by simpa [la] using h)
  step as ⟨c1, hc1⟩
  step as ⟨n, hn⟩
  have en : n.val = N := by rw [hn, hc1]; simp [ll]
  step as ⟨points, hp⟩
  rw [Nat.mod_eq_of_lt (by omega)] at hp
  step as ⟨c2, hc2⟩
  step as ⟨a, ha⟩
  have ea : a.val = 188 := by scalar_tac
  step as ⟨last, hlast⟩
  step with digits_of_spec last 188 60 (by
    rw [hlast, ea, show List.range' 188 60 = (List.range 248).drop 188 by decide +kernel]; exact List.forall₂_drop 188 hall) le_rfl as ⟨m, hm⟩
  rw [firstDigit_end.1, firstDigit_end.2] at hm
  step as ⟨at', hat⟩
  step as ⟨c3, hc3⟩
  step as ⟨c4, hc4⟩
  have dues : claims.shares_fit_loop0 ⟨0#usize, c4⟩ sid coin sums opened all a at' (alloc.vec.Vec.with_capacity U64 c3) ⦃ due =>
      nats due.val = upTo 60 fun k => (d k).val ⦄ := by
    unfold claims.shares_fit_loop0
    refine index_loop _ (fun k (s : Usize × alloc.vec.Vec U64) => s.1.val = firstDigit (188 + k) ∧ nats s.2.val = upTo k fun k => (d k).val)
      _ _ _ _ (by simp) ⟨by simp [firstDigit_end.1]; scalar_tac, rfl⟩ ?_ ?_
    · rintro k it it' ⟨i, due⟩ hk e ⟨hi, hd⟩
      have hk : k.val < 60 := by omega
      dsimp only at hi hd
      simp only [claims.shares_fit_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨c, hc'⟩
      step as ⟨x, hx⟩
      have ec : c.val = 188 + k.val := by omega
      have hx' : ClaimIs x (188 + k.val) := by rw [hx, ← ec]; exact claim _ _
      have ep : x.prime.val = primeQ (.ofNat 6 (k.val / 10)) := by rw [hx'.1, target_shares _ hk]
      have ed : x.digits.val = 18 := hx'.2.1.trans ((target_fine _ (by omega)).2.2.2 (by omega))
      obtain ⟨-, e2, e3⟩ := Refine.Graupel.primes_val (k.val / 10) (by omega)
      rw [← limb_prime hk, ← ep] at e2 e3
      have next : firstDigit (188 + (k.val + 1)) = firstDigit (188 + k.val) + 18 := by
        rw [← add_assoc, firstDigit, Finset.sum_range_succ, ← firstDigit, ← hx'.2.1, ed]
      have top : firstDigit (188 + (k.val + 1)) ≤ 4364 := by
        rw [← firstDigit_end.2]; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      step with on_shares_spec hh sid coin _ hc hl a k ea hk as ⟨beta, l, _, hβ⟩
      step with reduced_spec opened x.prime _ _ ho (by omega) as ⟨o, ho'⟩
      have : NeZero x.prime.val := ⟨by omega⟩
      step with dot_spec beta.deref o.deref x.prime 15360 _ _ (by simpa using hβ) (by simpa using ho') (by omega)
        (fun _ _ => (ZMod.val_lt _).trans_eq ep.symm) (fun _ _ => ZMod.val_lt _) as ⟨s, ls', hs'⟩
      step as ⟨j, hj⟩
      step as ⟨part, hpart, _⟩
      step with claim_joined_spec x _ hx' (by omega) part J lJ (by
        have := congrArg (fun l => (l.drop i.val).take 18) hJ
        simpa [Holding, hpart, nats, List.slice, List.map_take, List.map_drop, hj, ed, hi, ← hx'.2.1] using this) as ⟨u, hu⟩
      have eu : u.val = ((Public.joinedAt J (188 + k.val) : ℤ) : ZMod x.prime.val).val := by rw [hu, hx'.1]
      have lu : u.val < x.prime.val := eu ▸ ZMod.val_lt _
      step as ⟨s1, h1⟩
      step as ⟨s2, h2⟩
      step as ⟨s3, h3⟩
      have := len_nats hd
      step as ⟨due', hdue⟩
      step as ⟨i', hi'⟩
      refine ⟨_, rfl, by simp only; omega, ?_⟩
      rw [hdue, nats_append, hd, upTo_succ]
      congr 1
      have e : (s3.val : ZMod x.prime.val) = Public.joinedAt J (188 + k.val) - ∑ j ∈ Finset.range 15360,
          ((U.claim (bytes sid.val) (v.coin 2) (188 + k.val) (primeQ (.ofNat 6 (k.val / 10))) j).val : ZMod x.prime.val) * v.opened (At.ok + j) := by
        rw [h3, ZMod.natCast_mod, h2, Nat.cast_sub (by omega), h1, hs', eu]
        simp
      have l3 : s3.val < x.prime.val := by rw [h3]; exact Nat.mod_lt _ (by omega)
      rw [ep] at e l3
      simp only [ZMod.natCast_zmod_val, hs] at e
      exact congrArg ([·]) ((ZMod.val_cast_of_lt l3).symm.trans (congrArg ZMod.val e))
    · rintro it it' ⟨i, due⟩ e ⟨-, hd⟩
      simp only [claims.shares_fit_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [hc4] using hd⟩
  step with dues as ⟨due, hdue⟩
  let Y (i k : ℕ) := y i (.ofNat 6 (k / 10)) (k % 10)
  step with fit_at_spec points.deref 0#usize lists due.deref t N Y (fun k => (d k).val) (by simpa using hp) hN.2.1 hN.2.2 (by simp) hlists hy'
    (by rw [Rust.deref_val]; exact hdue) (fun k hk => (ZMod.val_lt _).trans_eq (limb_prime hk)) as ⟨b, hb⟩
  unfold claims.shares_fit_loop1
  refine spec_mono (all_loop _ (fun x => ∀ k < 60, through (GraupelFhe.prime (k / 10)) t (fun i => Y i k) (x + 1) = Y (x + 1) k) _ _ _
    (by omega) ?_ ?_) fun r hr => ?_
  · intro x it it' b _ hx e
    simp only [claims.shares_fit_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step as ⟨i0, h0⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨part, hpart, lp⟩
      have lp : part.val.length = 60 := by scalar_tac
      step with fit_at_spec points.deref i0 lists part t N Y (Y (x.val + 1)) (by simpa using hp) hN.2.1 hN.2.2 (by omega) hlists hy'
        (nats_of lp fun j hj => by
          have := get_nats hlists (i := x.val * 60 + j) (by omega)
          rw [show (x.val * 60 + j) / 60 = x.val by omega, show (x.val * 60 + j) % 60 = j by omega] at this
          refine Eq.trans ?_ this
          simp [hpart, List.slice, h2, h1]) (hy' _) as ⟨b', hb'⟩
      exact ⟨_, rfl, by simp only [hb', h0, ‹b = true›, true_and, Y]⟩
    · simp [*]
  · intro it it' b e
    simp [claims.shares_fit_loop1.body, e]
  · rw [hr, hb, en]
    have one (l : Fin 6) (k : ℕ) (hk : k < 10) : Fin.ofNat 6 ((10 * l.val + k) / 10) = l := Fin.ext (by simp; omega)
    have iff (k : ℕ) (hk : k < 60) : Graupel.Keygen.Checks.OnPoly t (Finset.Icc 1 N) (d k) (fun i => Y i k) ↔
        through (GraupelFhe.prime (k / 10)) t (fun i => Y i k) 0 = (d k).val ∧
        ∀ x, t.val ≤ x → x < N → through (GraupelFhe.prime (k / 10)) t (fun i => Y i k) (x + 1) = Y (x + 1) k := by
      have : Fact (primeQ (.ofNat 6 (k / 10))).Prime := ⟨limb_prime hk ▸ Refine.Graupel.six_prime (by omega)⟩
      have := (Refine.Graupel.primes_val (k / 10) (by omega)).2.1
      rw [← limb_prime hk] at this ⊢
      rw [onPoly_iff _ _ (by omega) hN.2.1 hN.2.2, ZMod.natCast_zmod_val]
    have all60 : v.K5 U t.val N J (fun i l k => y i l k) ↔
        ∀ k < 60, Graupel.Keygen.Checks.OnPoly t (Finset.Icc 1 N) (d k) fun i => Y i k := by
      refine ⟨fun h k hk => ?_, fun h l k hk => ?_⟩
      · have := h (.ofNat 6 (k / 10)) (k % 10) (by omega)
        rwa [show 188 + 10 * (Fin.ofNat 6 (k / 10)).val + k % 10 = 188 + k by simp; omega] at this
      · have := h (10 * l.val + k) (by omega)
        simp only [d, Y, show (10 * l.val + k) % 10 = k by omega, ← add_assoc] at this
        rwa [one l k hk] at this
    rw [all60]
    exact ⟨fun h k hk => (iff k hk).2 ⟨h.1 k hk, fun x h1 h2 => h.2 x h1 h2 k hk⟩,
      fun h => ⟨fun k hk => ((iff k hk).1 (h k hk)).1, fun x h1 h2 k hk => ((iff k hk).1 (h k hk)).2 x h1 h2⟩⟩
end Refine.GraupelKeygen
