import Refine.GyreHelped.Proof.Completes
import Refine.GyreHelped.Proof.Verifies
import Refine.GyreHelped.Proof.Game
/-! # The coordinator's sums under any pads that cancel -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
attribute [-simp] List.ofFn_succ

variable {O : Oracles} {P : Setting} {n : Name} {S : List (Fin P.N)} {d : Vec 6 Fq} {own : Share P.N} {sh : Fin P.N → Share P.N}
  {mu ch : Bytes} (nd : S.Nodup) (hT : S.length = P.T)
include nd hT

theorem sum_first {E e0 psi0} (hE : own.2.2.1 + ∑ j ∈ S.toFinset, (sh j).2.2.1 = E) {p : Fin P.N → Fin 308 → Fq}
    (hp : ∑ j ∈ S.toFinset, p j = 0) : Session.sumOne (P := P) ⟨⟨n, S, d, own⟩, mu, ch, e0, psi0⟩
      (S.map fun j => wire (ofFn (send1 (sh j) (p j)))) = .ok E := by
  rw [Session.sumOne, sum_wire nd hT (by norm_num) fun _ => List.length_ofFn]
  refine congrArg Except.ok (funext fun k => ?_)
  have h1 := congrFun hE k
  have h2 := congrFun hp k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at h1 h2
  simp only [Pi.add_apply, getD_fin, send1, sum_add_distrib, h2, add_zero, ← h1]
  exact add_comm _ _

variable {s : Pair} {K : Fin P.N → Fin 284 → F11} {c1 : Fin (P.T - 1) → Vec 5 Fq} {cσ : Fin P.N → Fin (P.T - 1) → Fin 256 → F11}
  {xi : Vec 5 Fq} {y : Vec 6 Fq} {E : Fin 308 → Fq} (ht : P.t = image P.a.2 s)
include ht

theorem sum_second {psi0} (hxi : own.1 + ∑ j ∈ S.toFinset, (sh j).1 = xi) (hy : own.2.1 + ∑ j ∈ S.toFinset, (sh j).2.1 = y)
    {p : Fin P.N → Vec 5 Fq × Vec 6 Fq} (hp : ∑ j ∈ S.toFinset, p j = 0) :
    let c := Wrapped.chal H mu (Layer.highOfPacked d E)
    let o := GyreHelped.Witness.second lock P.T P.a.2 s K S.toFinset sh c1 cσ p c
    Session.sumTwo (P := P) ⟨⟨n, S, d, own⟩, mu, ch, some E, psi0⟩ (S.map fun j => wire (ofFn (o j).1 ++ ofFn (o j).2)) =
      .ok (xi + 8 • scale c (modq s.1), y - 16 • scale c (modq s.2)) := by
  intro c o
  have hN := P.signers
  have open2 := GyreHelped.Witness.opens_round2 lock P.T P.a.2 s K S.toFinset xi y sh own c1 cσ (by unfold q; omega) hN.1
    ((List.toFinset_card_of_nodup nd).trans hT) (by rw [add_comm]; exact hxi) (by rw [add_comm]; exact hy) p hp c
  simp only [Session.sumTwo]
  rw [sum_wire nd hT (by norm_num) fun _ => by simp, Session.c]
  refine congrArg Except.ok (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · have := congrFun (congrArg Prod.fst open2) i
    simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply] at this
    simp only [Pi.add_apply, two_left]
    exact this
  · have := congrFun (congrArg Prod.snd open2) i
    have r (j) := two_right (o j).1 (o j).2 i
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply] at this
    simp only [Pi.add_apply, Pi.sub_apply, ht]
    rw [sub_eq_iff_eq_add]
    exact (congrArg (· + own.2.1 i) (sum_congr rfl fun j _ => r j)).trans this

omit ht in
theorem sum_third {v} (o : Fin P.N → Third P.N) : ∃ z, Session.locks (P := P) ⟨⟨n, S, d, own⟩, mu, ch, some E, some v⟩
      (S.map fun j => wire (Third.flat S (o j))) = .ok z ∧ z.1 = ∑ j ∈ S.toFinset, (o j).1 + own.2.2.2.1 ∧
      ∀ i ∈ S, z.2 i = ∑ j ∈ S.toFinset, (o j).2 i + own.2.2.2.2 i := by
  have := P.signers
  simp only [Session.locks, reduceCtorEq, if_false]
  rw [sum_wire nd hT (by omega) fun _ => by rw [third_length, hT]]
  refine ⟨_, rfl, ?_, fun i hi => ?_⟩
  · rw [third_of_sum, Prod.fst_add, Prod.fst_sum]
    exact congrArg (· + _) (sum_congr rfl fun j _ => (third_of_flat _).1)
  · rw [third_of_sum, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    exact congrArg (· + _) (sum_congr rfl fun j _ => (third_of_flat _).2 i hi)

omit nd hT ht in
/-- With `ξ = 8 · 523776` and no mask, the attempt passes the test under every key, opened value and challenge. -/
theorem passes_middle (A : Mat) {s : Pair} (hs : Gyre.Online.Short s) (D : Vec 6 Fq) (o : Out) :
    Passes D (image A s) (sampleInBall o) (viewOf A s (image A 0) D (fun _ => 4190208) 0 (sampleInBall o)) := by
  have v : (4190208 : Fq).val = 4190208 := rfl
  have y : scaled A (fun _ => 4190208) (image A 0) 0 = fun _ => 4190208 := by
    funext k
    have z : (fun _ : Fin (5 * 256) => (((4190208 : Fq).val / 8 : ℕ) : Fq) - 523776) = 0 := by funext i; rw [v]; norm_num
    have a : A.app 0 = 0 := by funext k; simp [Mat.app, ringMul]
    have m {n : ℕ} : modq (0 : Vec n ℤ) = 0 := by funext k; simp [modq]
    have b : image A 0 = 0 := by simp [Common.image, m, a]
    simp only [scaled, z, a, b, Pi.zero_apply, ZMod.val_zero]; norm_num
  have off (k) : -511 ≤ offset (D k) ∧ offset (D k) ≤ 512 := by rw [offset_eq]; split_ifs <;> omega
  have w : rounded D (fun _ => 4190208) 0 = 0 := by
    funext k
    have := off k
    have : GyreHelped.lift (D k) 4190208 = 4190208 := lift_eq (by norm_num) (by omega) (by unfold q; omega)
    simp only [rounded, Pi.zero_apply, this]; decide
  have near {m : ℕ} (a : ℕ) (x : Vec m ℤ) (hx : size x ≤ 4) (ha : a ≤ 16) (i) (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
      ∃ r : ℤ, |r| ≤ a * 196 ∧ (((4190208 : Fq) + sg * (a • scale (sampleInBall o) (modq x)) i).val : ℤ) = 4190208 + r := by
    have b := size_le_iff.1 (size_ball o hx) i
    refine ⟨sg * (a * scale (sampleInBall o) x i), ?_, ?_⟩
    · rw [abs_mul, abs_mul, show |sg| = 1 by rcases hsg with rfl | rfl <;> rfl, one_mul, Nat.abs_cast, Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
    · have e : (4190208 : Fq) + sg * (a • scale (sampleInBall o) (modq x)) i =
          ((4190208 + sg * (a * scale (sampleInBall o) x i) : ℤ) : Fq) := by
        rw [modq_scale]; simp [modq]
      have : |(a : ℤ) * scale (sampleInBall o) x i| ≤ 16 * 196 := by
        rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs]
        exact mul_le_mul (by exact_mod_cast ha) (by omega) (Int.natCast_nonneg _) (by norm_num)
      rw [e, ZMod.val_intCast, Int.emod_eq_of_lt]
      · rcases hsg with rfl | rfl <;> (have := abs_le.1 this; omega)
      · rcases hsg with rfl | rfl <;> (have := abs_le.1 this; unfold q; omega)
  have small (k) : |scale (sampleInBall o) (low (image A s)) k| ≤ 200704 := by
    have := size_le_iff.1 (size_ball o (low_size (image A s))) k
    rw [Int.abs_eq_natAbs]; omega
  have one (i) := near 8 s.1 hs.1 (by norm_num) i 1 (Or.inl (Eq.refl _))
  have two (k) := near 16 s.2 hs.2 (le_refl _) k (-1) (Or.inr (Eq.refl _))
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at one two
  simp only [Passes, viewOf, y, w, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, ZMod.val_zero, add_zero]
  refine ⟨fun k => ?_, fun k => ?_, ?_, fun i => ?_⟩
  · obtain ⟨r, h1, h2⟩ := two k
    have := off k
    have := abs_le.1 h1
    rw [h2]; unfold q; omega
  · obtain ⟨r, h1, h2⟩ := two k
    have := abs_le.1 h1
    omega
  · rw [Finset.filter_false_of_mem, card_empty]
    · omega
    · intro k _
      obtain ⟨r, h1, h2⟩ := two k
      have := abs_le.1 h1
      have := abs_le.1 (small k)
      omega
  · obtain ⟨r, h1, h2⟩ := one i
    have := abs_le.1 h1
    unfold q; omega

omit nd hT ht in
/-- What the coordinator's last step gives, both verifiers accept. -/
theorem signature_verifies [Wide] {p} (hp : IsPublic p P) {msg b : Bytes} {v : Gyre.Online.View} {m : Vec 5 Fq}
    (hb : P.signature (take 48 (H (P.mu msg ++ w1Encode v.1))) v m = .ok b) :
    ∃ σ : Sig, b = Fips204.sigEncode Fips204.ml65 σ.ct (rows (centred σ.z)) (rows σ.h) ∧
      accepts W.hash 55 P.pk msg σ = pure True ∧
      ((Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome → ∀ u v : Slice U8, bytes u.val = msg → bytes v.val = b →
        mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) := by
  obtain ⟨σ, g1, g2⟩ := signature_accepted hb
  refine ⟨σ, g1, (accepts_fixed _ _ _).trans (congrArg pure (eq_true g2)), fun whole u v hu hv => ?_⟩
  obtain ⟨A, a1, _, a3⟩ := hp.matrix
  have lc : σ.ct.length = 48 := by rw [g2.1.2, take, List.length_take, List.length_ofFn]; rfl
  have trip := Fips204.sig_trip (p := Fips204.ml65) (.inr (.inl rfl)) σ.ct (rows (centred σ.z)) (rows σ.h) lc
    (by rw [Fips204.norm_eq_size, ← Fips204.toVec_eq, toVec_rows]; exact g2.1.1.trans (by decide))
    (by change Fips204.weight _ ≤ 55; rw [← Fips204.weight_toVec, toVec_rows]; exact g2.2)
  rw [← g1] at trip
  obtain ⟨l, d⟩ := decode_of P.a P.t
  have := (Fips204.agrees Fips204.real Mldsa.used P.pk.encode msg b A le_rfl l
    (by rw [Setting.pk, d]; exact a1) (by rw [trip.2]; exact whole)).2 ⟨trip.1, _, _, _, trip.2, by
      rw [Setting.pk, toPK_of P.a P.t a3, Fips204.toSig, toVec_rows, toVec_rows, Common.modq_centred, Fips204.fixed_accepts,
        Fips204.pure_eq_true]
      exact g2⟩
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (Mldsa.verify_internal_spec .MlDsa65 p.pk.deref u v)
  rw [e, hr.2 (by rw [deref_val, hp.pk, hu, hv]; exact this)]
end Refine.GyreHelped.Witness
