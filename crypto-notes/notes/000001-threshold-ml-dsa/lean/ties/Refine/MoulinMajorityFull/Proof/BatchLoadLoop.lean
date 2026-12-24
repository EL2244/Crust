import Refine.MoulinMajorityFull.Proof.AuditField
import Refine.MoulinMajorityFull.Proof.BatchAttempts
open Common Refine.MoulinMajorityFull.Online
open moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ IsZ)
variable [X : MoulinMajority.Rust.Ext]

def numAt (e : Option (Usize × alloc.vec.Vec field.Fp × Attempt)) : ℕ := (e.map (·.1.val)).getD 0

omit X in
theorem rise_lt {l : List (Option (Usize × alloc.vec.Vec field.Fp × Attempt))} (h : (l.map numAt).Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) : numAt l[i] < numAt l[j] := by
  have := List.pairwise_iff_getElem.1 h i j (by simpa using hi) (by simpa using hj) hij
  simpa using this

def lenAfter (l : List (Option (Usize × alloc.vec.Vec field.Fp × Attempt))) (c : ℕ) : ℕ :=
  if c = 0 then 0 else numAt (l.getD (c - 1) none) + 1

omit X in
theorem load_loop0_rising {key : fips.PublicKey} {rho : Shared.Gauss.Key} {A : Mat} {T : Vec 6 Fq} (hk : PublicKeyIs key rho A T)
    {cl : params.Params} {k : Moulin.Proof.Class} (hcl : Audit.ClassIs cl k)
    {made : alloc.vec.Vec (Option (Usize × alloc.vec.Vec field.Fp × Attempt))} {xs : ℕ → ℕ → Moulin.Fp} {wd dz : ℕ → ℕ → Fq} {zn : ℕ} (hzn : zn ≤ 1280)
    (hM : ∀ j (hj : j < made.val.length), ∃ τ shown tr, made.val[j] = some (τ, shown, tr) ∧
      Audit.Tab IsP shown.val 2816 (xs τ.val) ∧ Audit.Tab IsQ tr.image.val 1536 (wd τ.val) ∧ Audit.Tab IsQ tr.z.val zn (dz τ.val))
    (hrise : (made.val.map numAt).Pairwise (· < ·))
    (hnum : ∀ j (hj : j < made.val.length), numAt made.val[j] < 2 ^ 16) :
    batch.load_loop0 ⟨0#usize, made.len⟩ key cl made (alloc.vec.Vec.new _) ⦃ r =>
      (∀ j (hj : j < made.val.length) τ shown tr, made.val[j] = some (τ, shown, tr) →
        ∃ tr', r.val[τ.val]? = some (some tr') ∧ LoadedIs A k.row xs wd dz zn τ.val tr tr') ∧
      (∀ n, (∀ j (hj : j < made.val.length), numAt made.val[j] ≠ n) → r.val[n]? = none ∨ r.val[n]? = some none) ∧
      r.val.length = lenAfter made.val made.val.length ⦄ := by
  have hlen : made.len.val = made.val.length := by simp [alloc.vec.Vec.len]
  unfold batch.load_loop0
  refine Fips.range_loop _ made.val.length (fun c (st : alloc.vec.Vec (Option (Usize × alloc.vec.Vec field.Fp × Attempt)) ×
      alloc.vec.Vec (Option Attempt)) =>
    st.1.val.length = made.val.length ∧ (∀ j, c ≤ j → st.1.val[j]? = made.val[j]?) ∧
    st.2.val.length = lenAfter made.val c ∧
    (∀ j (hj : j < made.val.length), j < c → ∀ τ shown tr, made.val[j] = some (τ, shown, tr) →
      ∃ tr', st.2.val[τ.val]? = some (some tr') ∧ LoadedIs A k.row xs wd dz zn τ.val tr tr') ∧
    (∀ n < st.2.val.length, (∀ j (hj : j < made.val.length), j < c → numAt made.val[j] ≠ n) → st.2.val[n]? = some none))
    _ _ _ hlen (by simp)
    ⟨rfl, fun _ _ => rfl, by simp [lenAfter], fun _ _ h => absurd h (Nat.not_lt_zero _), fun n h => by simp at h⟩ ?_ ?_
  · rintro c it it' ⟨md, trs⟩ hc en ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [batch.load_loop0.body, en, bind_tc_ok]
    have hcm : c.val < md.val.length := by rw [h1]; exact hc
    step as ⟨o1, back, ho1, hback⟩
    have ho1' : o1 = made.val[c.val] := by
      rw [ho1, ← Option.some_inj, ← List.getElem?_eq_getElem hcm, h2 c.val le_rfl, List.getElem?_eq_getElem hc]
    have hsetl : (back none).val.length = made.val.length := by rw [hback]; simp [h1]
    have hset : ∀ j, c.val + 1 ≤ j → (back none).val[j]? = made.val[j]? := by
      intro j hj; rw [hback]; simp only [alloc.vec.Vec.set_val_eq]
      rw [List.getElem?_set_ne (by omega), h2 j (by omega)]
    obtain ⟨τ, shown, tr, hmc, hsx, him, hz⟩ := hM c.val hc
    rw [ho1', hmc]
    have hnc : numAt made.val[c.val] = τ.val := by rw [hmc]; rfl
    have hbefore : ∀ j (hj : j < made.val.length), j < c.val → numAt made.val[j] < τ.val := fun j hj hjc => by
      rw [← hnc]; exact rise_lt (by simpa using hrise) hj hc hjc
    have htl : trs.val.length ≤ τ.val := by
      rw [h3, lenAfter]
      split_ifs with c0
      · omega
      · have := hbefore (c.val - 1) (by omega) (by omega)
        rw [List.getD_eq_getElem _ _ (by omega)]; omega
    step as ⟨v0, hv0⟩
    have hco : dist.COORDINATES.val = 2816 := Audit.coordinates
    have hx : Audit.Tab IsP (alloc.vec.Vec.deref shown).val 2816 (xs τ.val) := by rw [Audit.deref_val]; exact hsx
    have hd : Audit.Tab IsZ (alloc.vec.Vec.deref v0).val 2816 (fun _ => 0) := by
      rw [Audit.deref_val, hv0, hco]
      refine ⟨List.length_replicate, fun i hi => ?_⟩
      rw [List.getElem_replicate]; rfl
    refine spec_bind (Audit.rounded_spec hcl _ _ hx hd fun _ _ => by norm_num) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step as ⟨v1, hv1⟩
    subst hv1
    refine spec_bind (image_spec hk (x := alloc.vec.Vec.deref v1) (by rw [Audit.deref_val]; exact hy)) fun s4 hs4 => ?_
    step as ⟨v2, hv2⟩
    subst hv2
    have him' : Audit.Tab IsQ tr.image.slice.val tr.image.slice.val.length (wd τ.val) := by
      have : tr.image.slice.val = tr.image.val := rfl
      rw [this, him.1]; exact him
    have hs4' : Audit.Tab IsQ (alloc.vec.Vec.deref v2).val (alloc.vec.Vec.deref v2).val.length
        (nth (MoulinMajority.imageOf A fun g => Audit.roundedAt k.row (xs τ.val) (fun _ => 0) g)) := by
      rw [Audit.deref_val, hs4.1]; exact hs4
    refine spec_bind (add_into_spec him' hs4') fun s6 hs6 => ?_
    step as ⟨v3, hv3⟩
    subst hv3
    have hz' : Audit.Tab IsQ tr.z.slice.val tr.z.slice.val.length (dz τ.val) := by
      have : tr.z.slice.val = tr.z.val := rfl
      rw [this, hz.1]; exact hz
    have hy' : Audit.Tab IsQ (alloc.vec.Vec.deref v3).val (alloc.vec.Vec.deref v3).val.length
        (fun g => Audit.roundedAt k.row (xs τ.val) (fun _ => 0) g) := by
      rw [Audit.deref_val, hy.1]; exact hy
    refine spec_bind (add_into_spec hz' hy') fun s9 hs9 => ?_
    refine spec_bind (truncate_id trs τ htl) fun t1 ht1 => ?_
    refine spec_bind (pad_spec t1 τ (by rw [ht1]; exact htl)) fun t2 ht2 => ?_
    have ht2l : t2.val.length = τ.val := by rw [ht2, ht1]; simp; omega
    have hτs : τ.val < 2 ^ 16 := by have := hnum c.val hc; rwa [hnc] at this
    have hpl : t2.val.length < Usize.max := by rw [ht2l]; scalar_tac
    step as ⟨t3, ht3⟩
    have ht3v : t3.val = trs.val ++ List.replicate (τ.val - trs.val.length) none ++
        [some { image := { slice := s6 }, z := { slice := s9 }, gate := tr.gate, coin := tr.coin, mq := tr.mq }] := by
      rw [ht3, ht2, ht1]
    have hlen3 : t3.val.length = τ.val + 1 := by rw [ht3v]; simp; omega
    refine ⟨(back none, t3), rfl, hsetl, hset, ?_, ?_, ?_⟩
    · rw [hlen3, lenAfter, if_neg (by omega), Nat.add_sub_cancel, List.getD_eq_getElem _ _ hc, hnc]
    · intro j hj hjc τ' shown' tr' hmj
      by_cases e : j = c.val
      · subst e
        rw [hmc] at hmj
        simp only [Option.some.injEq, Prod.mk.injEq] at hmj
        obtain ⟨rfl, rfl, rfl⟩ := hmj
        refine ⟨{ image := { slice := s6 }, z := { slice := s9 }, gate := tr.gate, coin := tr.coin, mq := tr.mq }, ?_, rfl, ?_, ?_⟩
        · have hl0 : (trs.val ++ List.replicate (τ.val - trs.val.length) none).length = τ.val := by simp; omega
          rw [ht3v, List.getElem?_append_right (by rw [hl0]), hl0, Nat.sub_self]
          rfl
        · show Audit.Tab IsQ s6.val 1536 _
          have l6 : s6.val.length = 1536 := by rw [hs6.1]; exact him.1
          refine ⟨l6, fun m hm => ?_⟩
          have := hs6.2 m hm
          dsimp only at this ⊢
          rwa [if_pos (by simp only [show tr.image.slice.val = tr.image.val from rfl, him.1, Audit.deref_val, hs4.1]; omega)] at this
        · show Audit.Tab IsQ s9.val zn _
          have l9 : s9.val.length = zn := by rw [hs9.1]; exact hz.1
          refine ⟨l9, fun m hm => ?_⟩
          have := hs9.2 m hm
          dsimp only at this ⊢
          rwa [if_pos (by simp only [show tr.z.slice.val = tr.z.val from rfl, hz.1, Audit.deref_val, hy.1]; omega)] at this
      · have hjc' : j < c.val := by omega
        obtain ⟨tr'', h1', h2'⟩ := h4 j hj hjc' τ' shown' tr' hmj
        have hτ' : τ'.val < trs.val.length := by
          by_contra cc; rw [List.getElem?_eq_none (by omega)] at h1'; cases h1'
        refine ⟨tr'', ?_, h2'⟩
        rw [ht3v, List.append_assoc, List.getElem?_append_left hτ']; exact h1'
    · intro n hn hno
      rw [hlen3] at hn
      have hnτ : n ≠ τ.val := fun e => hno c.val hc (by omega) (by rw [hnc, e])
      rw [ht3v, List.append_assoc]
      by_cases hl : n < trs.val.length
      · rw [List.getElem?_append_left hl]
        exact h5 n hl fun j hj hjc => hno j hj (by omega)
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
          if_pos (by omega)]
  · rintro it ⟨md, trs⟩ en ⟨h1, h2, h3, h4, h5⟩
    simp only [batch.load_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨trs, rfl, fun j hj τ shown tr hmj => h4 j hj hj τ shown tr hmj, fun n hno => ?_, h3⟩
    by_cases hl : n < trs.val.length
    · right; exact h5 n hl fun j hj _ => hno j hj
    · left; exact List.getElem?_eq_none (by omega)

end Refine.MoulinMajorityFull.Batch
