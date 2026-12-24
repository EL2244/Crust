import Refine.Nilas.Proof.Blame
import Refine.Nilas.Proof.Assemble
import Refine.Nilas.Proof.Replies
import Refine.Nilas.Proof.PublicKey
import Refine.Mldsa.Proof.Verify
import Common.Ladder.Proof.Ring
/-! # The coordinator's combine -/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry Finset Classical

@[step] theorem add_response_spec (s : Std.Array Words 5#usize) (z : IntsL) (hs : Within q 5 s.val) (hz : Small q 5 z.val) :
    coordinator.add_response s z ⦃ r => Within q 5 r.val ∧ modQ 5 r.val = modQ 5 s.val + modq (intVec 5 z.val) ⦄ := by
  rw [Flurry.small_iff] at hz
  rw [within_iff] at hs
  unfold coordinator.add_response coordinator.add_response_loop
  rw [L_val]
  refine spec_mono (fill_loop _ (fun i w => Within q 1 [w] ∧
    modQ 1 [w] = modQ 1 [s.val[i]!] + modq (intVec 1 [z.val[i]!])) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi e _ h2
    have hi' : i.val < 5 := by simpa using hi
    simp only [coordinator.add_response_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ea, eb⟩
    have ea' : a = s.val[i.val]! := by rw [ea, ← h2 _ (.inr le_rfl), getElem!_pos]
    step with read_spec as ⟨p, ep⟩
    step with Flurry.lifted_spec p (ep ▸ hz _ hi') as ⟨w, w1, w2⟩
    step with Flurry.add_assign_spec a w (ea' ▸ hs _ hi') w1 as ⟨y, y1, y2⟩
    exact ⟨y, y1, by rw [y2, w2, ea', ep], by rw [eb]⟩
  · intro it it' x e
    simp [coordinator.add_response_loop.body, e]
  refine ⟨within_iff.2 fun j hj => (hr.1 j (by simp) (by simpa using hj)).1, polyOf_ext fun k => ?_⟩
  rw [polyOf_add, polyOf_modQ, polyOf_modQ, polyOf_modq, polyOf_intVec]
  exact (hr.1 k (by simp) k.isLt).2

theorem deref_val' {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem dec_cast {b b' : ℕ} (h : b = b') (v : List Words) : ShortLived.dec (modB b 6 v) = ShortLived.dec (modB b' 6 v) := by
  subst h; rfl

/-- One response, read from its bytes. -/
theorem summed_response_spec (x : Slice U8) (b : U32) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 23) (hl : 160 * b.val ≤ x.val.length) :
    vector.get_response x b ⦃ z => Small (2 ^ 22 + 1) 5 z.val ∧ intVec 5 z.val = responseOf b.val (bytes x.val) ⦄ :=
  spec_mono (get_response_spec x b h1 h2 hl) fun _ h =>
    ⟨h.1.wider (Nat.succ_le_succ (Nat.pow_le_pow_right (by norm_num) (by omega))), funext fun i => h.2 i i.isLt⟩

theorem combine_loop_spec (b : U32) (v : Slice (alloc.vec.Vec U8)) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 23)
    (hl : ∀ x ∈ v.val, x.val.length = 160 * b.val) :
    coordinator.Key.combine_loop ⟨0#usize, v.len⟩ b v (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)) ⦃ z =>
      Within q 5 z.val ∧ modQ 5 z.val = modq ((replies v).map (responseOf b.val)).sum ⦄ := by
  have zero : ∀ i < 256 * 5, nat (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).val i = 0 := fun i hi => by
    have a : i / 256 < 5 := by omega
    have c : i % 256 < 256 := by omega
    simp only [nat, Array.repeat_val]
    rw [getElem!_pos (List.replicate _ _) (i / 256) (by simpa using a), List.getElem_replicate, Array.repeat_val,
      getElem!_pos (List.replicate _ _) (i % 256) (by rw [List.length_replicate]; exact c), List.getElem_replicate]; rfl
  unfold coordinator.Key.combine_loop
  refine index_loop _ (fun k (z : Std.Array Words 5#usize) => Within q 5 z.val ∧
    modQ 5 z.val = modq (((replies v).take k).map (responseOf b.val)).sum) _ _ _ _ (by simp)
    ⟨fun i hi => by rw [zero i hi]; decide, funext fun i => by rw [modQ, zero i i.isLt]; simp [modq]⟩ ?_ ?_
  · rintro k it it' z hk e ⟨z1, z2⟩
    replace hk : k.val < v.val.length := by simpa using hk
    simp only [coordinator.Key.combine_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step with summed_response_spec x.deref b h1 h2 (by rw [deref_val', hl x (ex ▸ List.getElem_mem _)]) as ⟨a, a1, a2⟩
    step with add_response_spec z a z1 (a1.wider (by decide)) as ⟨y, y1, y2⟩
    refine ⟨_, rfl, y1, ?_⟩
    rw [y2, z2, a2, List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), List.map_append, List.sum_append]
    funext i
    simp [modq, replies, ex]
  · rintro it it' z e ⟨z1, z2⟩
    simp only [coordinator.Key.combine_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, z1, by rw [z2, List.take_of_length_le (by simp)]⟩

/-- The words of a challenge read as its signs. -/
theorem signs_ball {c : Words} {o : Out} (h : ∀ k, (coeffs c k : ℤ) = sampleInBall o k % q) : signs c = sampleInBall o := by
  funext k
  have a := h k
  have b := Ladder.natAbs_sampleInBall_le o k
  simp only [signs, q] at a ⊢
  split_ifs <;> omega
theorem cast_ball {c : Words} {s : Fin 256 → ℤ} (h : ∀ k, (coeffs c k : ℤ) = s k % q) (k) : (coeffs c k : Fq) = s k := by
  rw [← Int.cast_natCast, h, ZMod.intCast_mod]

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes}

theorem culprit_spec (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState) (y : coordinator.Asked)
    (a : Nilas.Asked P.b) (zs : Slice (alloc.vec.Vec U8)) (hG : GroupIs O grp P L set) (hK : HoldsKey O set P L x k)
    (hA : HoldsAsked O P y a) (hn : zs.val.length = k.S.length) (hl : ∀ v ∈ zs.val, v.val.length = 160 * grp.row.z_bits.val) :
    coordinator.Key.culprit x grp y zs ⦃ r => r.map (·.val) =
      Nilas.firstBad k.S ((replies zs).map (responseOf grp.row.z_bits.val)) fun j z =>
        Nilas.Plausible (boundsOf grp.row) a.c z (Nilas.gap (aOf O).2 (ShortLived.dec ((a.opened[j]?).getD 0))
          (Nilas.turn a.g j) a.c ((k.shares[j]?).getD 0) z) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, gb, -, ⟨w1, w2, z1, z2, -⟩, -, gm, -⟩ := hG
  obtain ⟨kT, -, ks, kS, -, -, -, kl, kv, -⟩ := hK
  obtain ⟨aT, sT, ac, ol, ov, sv, -, -, -, -, cw, cv⟩ := hA
  have sg : signs y.challenge.c = a.c := by rw [ac] at cv ⊢; exact signs_ball cv
  have light : ∑ i, (signs y.challenge.c i).natAbs ≤ 49 := by rw [sg, ac]; exact Ladder.sum_natAbs_sampleInBall _
  have nS : x.signers.val.length = k.S.length := by rw [← kS, nats_length]
  rw [firstBad_eq _ _ _ (by simp [hn])]
  unfold coordinator.Key.culprit coordinator.Key.culprit_loop
  refine index_loop _ (fun n (b : Option U8) => b.map (·.val) = firstAt k.S (fun j =>
    Nilas.Plausible (boundsOf grp.row) a.c ((replies zs).map (responseOf grp.row.z_bits.val))[j]!
      (Nilas.gap (aOf O).2 (ShortLived.dec ((a.opened[j]?).getD 0)) (Nilas.turn a.g j) a.c ((k.shares[j]?).getD 0)
        ((replies zs).map (responseOf grp.row.z_bits.val))[j]!)) n) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' b hj e hI
    replace hj : j.val < k.S.length := by rw [← nS]; simpa using hj
    simp only [coordinator.Key.culprit_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    step with summed_response_spec v.deref _ z1 z2 (by rw [deref_val', hl v (ev ▸ List.getElem_mem _)]) as ⟨z, zs1, zs2⟩
    step as ⟨o, eo⟩
    have ho := ov j.val (by omega)
    rw [getElem!_pos y.opened.val _ (by omega), ← eo] at ho
    step with dec_vector_spec o _ w2 (gb ▸ ho.1) as ⟨w, hw1, hw2⟩
    step as ⟨g, eg⟩
    have hg := sv j.val (by omega)
    rw [getElem!_pos y.spins.val _ (by omega), ← eg] at hg
    step as ⟨t, et⟩
    have ht := kv j.val (by omega)
    rw [getElem!_pos x.shares.val _ (by omega), ← et] at ht
    step with gap_spec _ _ w t g _ a.c z gm hw1 ht.1 hg.1 cw (cast_ball cv) (zs1.wider (by decide)) as ⟨d, ed⟩
    have small : Small (2 ^ 22) 6 d.val := fun i hi => by
      have := congrFun ed ⟨i, hi⟩
      rw [intVec, Nilas.gap, centred] at this
      rw [this]
      exact (ZMod.natAbs_valMinAbs_le _).trans_lt (by decide)
    step with plausible_spec grp.row _ z d light (zs1.wider (by decide)) small as ⟨ok', hok⟩
    step as ⟨p, ep⟩
    refine spec_bind (first_spec ok' p hI ?_ (by rw [← kS, nats_at _ (by omega), ep])) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    have e1 : ((replies zs).map (responseOf grp.row.z_bits.val))[j.val]! = intVec 5 z.val := by
      rw [getElem!_pos (List.map _ _) j.val (by simp; omega), zs2, ev]; simp [replies]
    have e2 : ShortLived.dec ((a.opened[j.val]?).getD 0) = modQ 6 w.val := by
      rw [hw2, List.getElem?_eq_getElem (by omega), Option.getD_some, ← getElem!_pos a.opened _ (by omega), ← ho.2,
        dec_cast gb]
    have e3 : (k.shares[j.val]?).getD 0 = modQ 6 t.val := by
      rw [ht.2, List.getElem?_eq_getElem (by omega), Option.getD_some, getElem!_pos k.shares _ (by omega)]
    rw [hok, sg, e1, e2, e3, ← hg.2, ed]
  · intro it it' b e hI
    simp only [coordinator.Key.culprit_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [← nS]; simpa using hI⟩

/-- Adding one at place κ of the first polynomial adds X^κ. -/
theorem add_unit (z : Std.Array Words 5#usize) (κ : Fin 16) (i : Usize) (hi : i.val = κ.val) (v : U32) (hz : Within q 5 z.val)
    (hv : v.val < q) (ev : (v.val : Fq) = ((z.val[0]!).val[i.val]!).val + 1) :
    let z' := z.set 0#usize ((z.val[0]!).set i v)
    Within q 5 z'.val ∧ modQ 5 z'.val = modQ 5 z.val + modq (Nilas.unit κ) := by
  intro z'
  have hκ := κ.isLt
  have e : ∀ j < 256 * 5, nat z'.val j = if j = κ.val then v.val else nat z.val j := fun j hj => by
    simp only [nat, z']
    rw [Refine.Mldsa.set_get z 0#usize _ _ (by decide)]
    by_cases c : j / 256 = 0
    · rw [if_pos (by simpa using c), Refine.Mldsa.set_get _ i _ _ (by simp; omega), c]
      by_cases d : j = κ.val
      · rw [if_pos (by omega), if_pos d]
      · rw [if_neg (by omega), if_neg d]
    · rw [if_neg (by simpa using c), if_neg (by omega)]
  refine ⟨fun j hj => by rw [e j hj]; split; exacts [hv, hz j hj], funext fun j => ?_⟩
  have u : j = finProdFinEquiv ((0 : Fin 5), (⟨κ.val, by omega⟩ : Fin 256)) ↔ j.val = κ.val := by
    rw [Fin.ext_iff, finProdFinEquiv_apply_val]; rfl
  simp only [modQ, Pi.add_apply, modq, Nilas.unit, u, e j j.isLt]
  split
  · next d => rw [ev, nat, d, hi, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
  · simp

theorem set_65 {key : mldsa.verify.PublicKey} {pk : Bytes} (h : Refine.Mldsa.IsPublic key pk) (l : pk.length = 1952) :
    key.set = .MlDsa65 := by
  have := h.1
  rw [l] at this
  cases e : key.set <;> rw [e] at this <;> first | rfl | exact absurd this (by decide)

theorem combine_budget (a : Rho × Mat) (Bd : Nilas.Bounds) (k : Nilas.KeyState) (y : Nilas.Asked P.b) (zs : List (Vec 5 ℤ))
    (hn : zs.length = k.S.length) (h : ¬ ∀ j, k.ledger j + ShortLived.charge y.c j ≤ P.B * 2 ^ 32) :
    Nilas.KeyState.combine P a Bd k y zs = (k, .error (Nilas.unblamed .budget)) := by
  unfold Nilas.KeyState.combine
  rw [if_neg (not_not.2 hn), if_pos h]
theorem combine_on (a : Rho × Mat) (Bd : Nilas.Bounds) (k : Nilas.KeyState) (y : Nilas.Asked P.b) (zs : List (Vec 5 ℤ))
    (hn : zs.length = k.S.length) (h : ∀ j, k.ledger j + ShortLived.charge y.c j ≤ P.B * 2 ^ 32) {z w} {hint : Vec 6 Bool}
    (ez : z = modq (zs.sum + Nilas.unit y.kappa)) (ew : w = a.2.app z - scale y.c (scaleUp (high k.t)))
    (eh : hint = Nilas.hintsFor w y.w1) :
    Nilas.KeyState.combine P a Bd k y zs = ({ k with ledger := fun j => k.ledger j + ShortLived.charge y.c j },
      if (∀ i, useHint (hint i) (w i) = y.w1 i) ∧ size (centred z) < 524288 - 196 ∧ weight hint ≤ 55
      then .ok (some ⟨y.ct, z, hint⟩) else
        match Nilas.firstBad k.S zs fun j x => Nilas.Plausible Bd y.c x (Nilas.gap a.2
          (ShortLived.dec ((y.opened[j]?).getD 0)) (Nilas.turn y.g j) y.c ((k.shares[j]?).getD 0) x) with
        | some p => .error (Nilas.blame p .response)
        | none => .ok none) := by
  subst eh ew ez
  unfold Nilas.KeyState.combine
  rw [if_neg (not_not.2 hn), if_neg (not_not.2 h)]
  exact (apply_ite (Prod.mk _) _ _ _).symm

theorem combine_count (a : Rho × Mat) (Bd : Nilas.Bounds) (k : Nilas.KeyState) (y : Nilas.Asked P.b) (zs : List (Vec 5 ℤ))
    (hn : zs.length ≠ k.S.length) : Nilas.KeyState.combine P a Bd k y zs = (k, .error (Nilas.unblamed .malformed)) := by
  unfold Nilas.KeyState.combine
  rw [if_pos hn]

/-- The head of combine: the test of the count, the charge and the test of the lengths. -/
theorem after_charge {β : Type} {grp : list.Group} {x : coordinator.Key} {k : Nilas.KeyState} {y : coordinator.Asked}
    {a : Nilas.Asked P.b} (zs : Slice (alloc.vec.Vec U8)) (hG : GroupIs O grp P L set) (hK : HoldsKey O set P L x k)
    (hA : HoldsAsked O P y a) (stop : Result β)
    (f : Bool → ledger.Ledger →
      core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible coordinator.Fault) Usize → Result β)
    (post : β → Prop)
    (count : lengthsOf k.S (replies zs) (160 * grp.row.z_bits.val) = .error (Nilas.unblamed .malformed) →
      HoldsKey O set P L x (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a
        ((replies zs).map (responseOf grp.row.z_bits.val))).1 → stop ⦃ post ⦄)
    (bad : ∀ b l e g, lengthsOf k.S (replies zs) (160 * grp.row.z_bits.val) = .error g → FaultIs e g →
      HoldsKey O set P L { x with ledger := l } (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a
        ((replies zs).map (responseOf grp.row.z_bits.val))).1 → f b l (.Break (.Err e)) ⦃ post ⦄)
    (good : ∀ b l n, lengthsOf k.S (replies zs) (160 * grp.row.z_bits.val) = .ok () → zs.val.length = k.S.length →
      (∀ v ∈ zs.val, v.val.length = 160 * grp.row.z_bits.val) →
      (b = true ↔ ∀ j, k.ledger j + ShortLived.charge a.c j ≤ P.B * 2 ^ 32) →
      HoldsKey O set P L { x with ledger := l } (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a
        ((replies zs).map (responseOf grp.row.z_bits.val))).1 → f b l (.Continue n) ⦃ post ⦄) :
    (if zs.len != x.signers.len then stop else do
      let (b, l) ← ledger.Ledger.spend x.ledger y.challenge.c 0#u32 grp.row.budget
      let n ← vector.packed_len suite.L grp.row.z_bits
      let r ← coordinator.lengths x.signers.deref zs n
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      f b l cf) ⦃ post ⦄ := by
  have hG' := hG; have hK' := hK; have hA' := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, gB, -, -, ⟨-, -, z1, z2, bB, -⟩, -⟩ := hG'
  obtain ⟨k1, k2, k3, kS, k5, k6, k7, k8, k9, k10, kp, kx, kl, kb, home⟩ := hK'
  obtain ⟨-, -, ac, -, -, -, -, -, -, -, -, cv⟩ := hA'
  have sg : signs y.challenge.c = a.c := by rw [ac] at cv ⊢; exact signs_ball cv
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have eS : nats x.signers.deref.val = k.S := by rw [deref_val', kS]
  have nS : x.signers.val.length = k.S.length := by rw [← kS, nats_length]
  split
  · have hn : zs.val.length ≠ k.S.length := by rw [← nS]; scalar_tac
    refine count ?_ ?_
    · unfold lengthsOf; rw [if_pos (by simpa [replies] using hn)]
    · rw [combine_count _ _ k a _ (by simpa [replies] using hn)]; exact hK
  have hn : zs.val.length = k.S.length := by rw [← nS]; scalar_tac
  have hm : ((replies zs).map (responseOf grp.row.z_bits.val)).length = k.S.length := by simp [hn]
  step with spend_spec x.ledger y.challenge.c 0#u32 _ bB (by decide) (by rw [kl, ← gB]; exact kb) as ⟨b, l, fit, el⟩
  have fit' : b = true ↔ ∀ j, k.ledger j + ShortLived.charge a.c j ≤ P.B * 2 ^ 32 := by
    rw [fit, fits_iff, kl, sg, ← gB]; simp
  have held : HoldsKey O set P L { x with ledger := l } (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a
      ((replies zs).map (responseOf grp.row.z_bits.val))).1 := by
    by_cases c : b = true
    · rw [combine_on (aOf O) (boundsOf grp.row) k a _ hm (fit'.1 c) rfl rfl rfl]
      rw [if_pos c, kl, sg, charge_eq] at el
      exact ⟨k1, k2, k3, kS, k5, k6, k7, k8, k9, k10, kp, kx, el, fit'.1 c, home⟩
    · rw [combine_budget _ _ k a _ hm fun h => c (fit'.2 h)]
      rw [if_neg c] at el
      exact ⟨k1, k2, k3, kS, k5, k6, k7, k8, k9, k10, kp, kx, el.trans kl, kb, home⟩
  rw [L_val]
  step with packed_len_spec 5#usize _ z1 (by simp; omega) as ⟨n, en⟩
  have en' : n.val = 160 * grp.row.z_bits.val := by rw [en]
  refine after_lengths _ zs n _ _ (fun e g he hf => ?_) fun he _ hl => ?_
  · rw [eS, en'] at he
    exact bad b l e g he hf held
  rw [eS, en'] at he
  rw [en'] at hl
  exact good b l _ he hn hl fit' held

theorem name_second {α β : Type} {p : α × β} {a : α} {b : β} (h : p = (a, b)) : ∃ r, p = (a, r) ∧ r = b := ⟨b, h, rfl⟩

theorem coordinatorCombines (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) :
    CoordinatorCombines O set P L := by
  intro grp x k y a zs hH hR hb hG hK hA hkid
  have hG' := hG; have hK' := hK; have hA' := hA; have same := hK.same hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, gB, -, -, ⟨-, -, z1, z2, bB, -⟩, -⟩ := hG'
  obtain ⟨k1, k2, k3, kS, k5, k6, k7, k8, k9, k10, kp, kx, kl, kb, home⟩ := hK'
  obtain ⟨-, -, ac, -, -, -, aκ, w16, aw, act, -, cv⟩ := hA'
  have sg : signs y.challenge.c = a.c := by rw [ac] at cv ⊢; exact signs_ball cv
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold coordinator.Key.combine
  rw [same, bind_tc_ok, if_neg Bool.false_ne_true, array_ne, hkid]
  simp only [ne_eq, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
  refine after_charge zs hG hK hA _ _ _ (fun he held => ?_) (fun b1 l e g he hf held => ?_) fun b1 l n he hn hl fit' hK2 => ?_
  · simp only [own_eq, bind_tc_ok, spec_ok, he]
    exact ⟨⟨_, rfl, rfl, rfl⟩, held⟩
  · simp only [residual_eq, bind_tc_ok, spec_ok, he]
    exact ⟨⟨_, rfl, hf⟩, held⟩
  rw [he]
  have hm : ((replies zs).map (responseOf grp.row.z_bits.val)).length = k.S.length := by simp [hn]
  dsimp only
  split
  case isFalse c =>
    simp only [combine_budget _ _ k a _ hm fun h => c (fit'.2 h)] at hK2 ⊢
    simp only [own_eq, bind_tc_ok, spec_ok]
    exact ⟨hK2, rfl, rfl⟩
  case isTrue c =>
  obtain ⟨R, hR', eR⟩ := name_second (combine_on (aOf O) (boundsOf grp.row) k a _ hm (fit'.1 c) rfl rfl rfl)
  simp only [hR'] at hK2 ⊢
  step with combine_loop_spec _ zs z1 z2 hl as ⟨z, zw, zv⟩
  step as ⟨κ, eκ⟩
  have vκ : κ.val = a.kappa.val := by rw [eκ, ← aκ]; simp
  have lκ := a.kappa.isLt
  step with read_spec as ⟨p, ep⟩
  step with read_spec p κ (by simp; omega) as ⟨u, eu⟩
  have pw := within_one.1 (within_iff.1 zw 0 (by decide))
  step with Refine.Mldsa.add_spec u 1#u32 (by rw [eu, ep]; exact pw _ (by omega)) (by decide) as ⟨v, v1, v2⟩
  step as ⟨p2, back, ep2, eb⟩
  have ep2' : p2 = z.val[0]! := by rw [ep2, getElem!_pos]
  step as ⟨p3, ep3⟩
  apply spec_bind (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 suite.SIG_LEN rfl)
  rintro sig ⟨-, hsig⟩
  have hS : suite.SIG_LEN.val = 3309 := by simp [suite.SIG_LEN]
  have ls : sig.slice.val.length = 3309 := by rw [← hS, ← hsig]; rfl
  obtain ⟨uw, uv⟩ := add_unit z a.kappa κ vκ v zw v1 (by rw [v2, eu, ep]; simp)
  have ez : back p3 = z.set 0#usize ((z.val[0]!).set κ v) := by rw [eb, ep3, ep2']
  rw [← ez] at uw uv
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have s65 := set_65 kx (by rw [kp, encode_length])
  have spec := Refine.Mldsa.assemble_spec x.expanded y.challenge.c_tilde.to_slice (back p3).to_slice y.challenge.w1.to_slice
    sig.slice kx (by rw [s65]; exact allRed_of_within (n := 5) (by simp) (by simpa using uw))
    (by rw [s65]; simp [Refine.Mldsa.par])
  have ex := kx.2.1
  rw [s65] at spec ex
  obtain ⟨A, eA, -⟩ := ex
  have lct : y.challenge.c_tilde.val.length = 48 := y.challenge.c_tilde.property
  have model := assemble_model hH hR hb k.t (by rw [← kp]; exact Option.isSome_of_mem eA)
    (Refine.Mldsa.vq (back p3).val 5) (Refine.Mldsa.vi y.challenge.w1.val 6) a.w1 fun i => by
      rw [← aw, ZMod.val_natCast, Nat.mod_eq_of_lt (w16 i i.isLt)]
      simp only [Fips204.flat, Refine.Mldsa.vi, Refine.Mldsa.ri, nat, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat,
        Fin.coe_modNat]
  have zz : modQ 5 (back p3).val = modq (((replies zs).map (responseOf grp.row.z_bits.val)).sum + Nilas.unit a.kappa) := by
    rw [uv, zv]; funext i; simp [modq]
  rw [flat_vq, zz, ← ac, ← kp] at model
  dsimp only at model
  have tk : (bytes y.challenge.c_tilde.to_slice.val).take ((Refine.Mldsa.par .MlDsa65).lambda / 4) = a.ct := by
    rw [← act, List.take_of_length_le (by simp [Refine.Mldsa.par, lct])]; simp
  refine spec_bind spec ?_
  rintro ⟨b2, s5⟩ ⟨h1, -, h3⟩
  have e5 : Fips204.assemble (Refine.Mldsa.par .MlDsa65) Fips204.real Refine.Mldsa.used (bytes x.pk.val) a.ct
      (Refine.Mldsa.vq (back p3).val _) (Refine.Mldsa.vi y.challenge.w1.val _) = _ := model
  have t1 : (back p3).to_slice.val = (back p3).val := by simp
  have t2 : y.challenge.w1.to_slice.val = y.challenge.w1.val := by simp
  rw [tk, t1, t2, e5] at h1 h3
  show (if b2 = true then _ else _) ⦃ _ ⦄
  split
  · next t =>
    have := h3 t
    split at this
    · next good =>
      rw [if_pos good] at eR
      subst eR
      exact (spec_ok _).2 ⟨hK2, (Option.some.inj this).symm⟩
    · cases this
  · next t =>
    split at h1
    · exact absurd (h1.2 ⟨by simp [Refine.Mldsa.par, lct], ls, rfl⟩) t
    rename_i bad
    rw [if_neg bad] at eR
    refine spec_bind (culprit_spec grp _ _ y a zs hG hK2 hA hn hl) fun o ho => ?_
    dsimp only at ho
    rw [← ho] at eR
    rcases o with _ | party <;> subst eR
    · exact (spec_ok _).2 ⟨hK2, trivial⟩
    · simp only [blame_eq, bind_tc_ok, spec_ok]
      exact ⟨hK2, rfl, rfl⟩

end Refine.Nilas
