import Refine.Pingo.Proof.Steps.Roots.Kappa
import Refine.PingoHelped.Proof.Steps.Roots.Open
/-! # The masked kappa of each turn -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes kappaWidths)
open ControlFlow
variable {Γ : Family} {σ β γ : Type}

/-- The masked kappa of turn n. -/
def maskedKappa (K : Signer Γ) (pid : Bytes) (n : ℕ) (x : Fin 128 → ℤ) (t : Fin 128) : ℤ := x t + value (without K.j (K.kappaPieces pid n K.j t))
def ownKappa (K : Signer Γ) (pid : Bytes) (n : ℕ) : List ℤ :=
  if K.Active n K.j then (K.part n).elim [] fun x => List.ofFn (maskedKappa K pid n x.2) else []

theorem kappa_half_spec (t : glaze_helped.key.Turn) (x : Fin 128 → ℤ) (h : IntsAre t.shape.kappa.val (Relation.whole x)) :
    glaze_helped.key.Turn.kappa_half t ⦃ r => IntsAre r.val x ⦄ := by
  unfold glaze_helped.key.Turn.kappa_half
  have k := KAPPA_val
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, h1, h2⟩
  have l : s.val.length = 128 := by rw [hs]; simp
  step as ⟨s2, h3⟩
  have e : (back s2).val = s1.val := by
    rw [hb, h3]; simp only [Array.from_slice]; rw [dif_pos (by scalar_tac)]; simp
  unfold IntsAre at h ⊢
  rw [e, h1, k]
  refine List.ext_getElem (by rw [List.length_ofFn]; simp [List.slice]) fun i h1 h2 => ?_
  have hi : i < 128 := by rwa [List.length_ofFn] at h2
  have := List.getElem_of_eq h (i := i) (by simp; omega)
  simp only [ints, List.getElem_map, List.getElem_ofFn, Relation.whole, hi, dif_pos] at this ⊢
  simpa [List.slice] using this

variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem kappa_widths : widths names.KAPPA_SIZES.to_slice.val key.group.val.d.extra = kappaWidths Γ := by
  rw [to_slice_val, names.KAPPA_SIZES, Array.repeat_val, widths, nats, List.map_replicate, List.map_replicate, tabled.2.2.1, c.row.1.extra]; rfl
theorem kappa_sizes : nats names.KAPPA_SIZES.to_slice.val = List.replicate 128 Relation.kappaSize := by
  rw [to_slice_val]; exact tabled.2.2.2.2.2.2.2
theorem kappa_known_spec (pid : Digest) (n : Usize) :
    glaze_helped.session.kappa_known key pid n ⦃ KnownIs K "pingo/kappa" (input (bytes pid.val) [n.val, K.party K.j]) (.replicate 128 Relation.kappaSize) 0 ⦄ := by
  unfold glaze_helped.session.kappa_known
  step with (Ctx.party_spec c) as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (input_spec c.words pid _ (by simp)) fun u hu => ?_
  have eu : bytes u.val = input (bytes pid.val) [n.val, K.party K.j] := by rw [hu, ← hi]; simp [nats]
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  have := known_is c (l := "pingo/kappa") (t := glaze_helped.session.KAPPA_MASK) (by unfold glaze_helped.session.KAPPA_MASK; exact named' _ (by simp))
    (alloc.vec.Vec.deref u) names.KAPPA_SIZES.to_slice 0#usize (by simp [lu]) (fun k hk => by
      have : k.val ∈ nats names.KAPPA_SIZES.to_slice.val := List.mem_map_of_mem hk
      rw [kappa_sizes c] at this
      rw [List.eq_of_mem_replicate this]; decide) (by simp) (by simp)
  rwa [deref_val, eu, kappa_sizes c] at this

theorem mask_kappa_spec {p : glaze_helped.session.Pool} (hk : p.key.val = key) (pid : Digest) (n : Usize) (hn : n.val < K.turns) (out : alloc.vec.Vec U8)
    (ho : out.length < 2 ^ 61) : glaze_helped.session.Pool.mask_kappa p pid n out ⦃ r o => match K.part n.val with
      | none => r = .Err .Refused
      | some x => let v := List.ofFn (maskedKappa K (bytes pid.val) n.val x.2)
        if ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (maskedKappa K (bytes pid.val) n.val x.2 t) then
          ∃ u, r = .Ok u ∧ Holds u.val (kappaPoints K (bytes pid.val) n.val K.j v) ∧ bytes o.val = bytes out.val ++ putSigned (kappaWidths Γ) v
        else r = .Err .Own ⦄ := by
  unfold glaze_helped.session.Pool.mask_kappa glaze_helped.session.own_kappa
  simp only [arc_deref, bind_tc_ok, hk, bind_assoc]
  step with kappa_known_spec c pid n as ⟨mask, hm⟩
  obtain ⟨hm1, -, hm3, -⟩ := hm
  step with turn_of_spec c n as ⟨r, hr⟩
  have ik := c.isKey.turns.2 _ hn
  rw [turn_of_lt hn] at hr
  rcases hp : K.part n.val with _ | x <;> rw [hp] at hr ik <;> rcases r with t | a <;> first | exact hr.elim | skip
  · cases (show a = .Refused from hr)
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  have ht : key.turns.val[n.val]! = some t := by
    have : key.turns.val[n.val]? = some (some t) := hr
    simp [this]
  rw [ht] at ik
  obtain ⟨-, -, -, kw, kb⟩ := ik
  simp only [branch_ok, bind_tc_ok, bind_assoc]
  step with kappa_half_spec t x.2 kw as ⟨own, hown⟩
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
  set y := List.ofFn (maskedKappa K (bytes pid.val) n.val x.2) with hy
  have ly : y.length = 128 := List.length_ofFn
  have lm : mask.ints.val.length = 128 := by
    have := congrArg List.length hm1
    rwa [ints_length, List.length_map, List.length_range, List.length_replicate] at this
  have big := @usize_big
  have len : own.to_slice.len.val = 128 := by simp
  refine spec_bind (Pₘ := fun r : seeds.Known × zeroize.Zeroizing (alloc.vec.Vec I128) => r.1 = mask ∧ ints r.2.val.val = y) ?_ ?_
  · unfold glaze_helped.session.Pool.mask_kappa_loop0
    refine index_loop _ (fun k (v : zeroize.Zeroizing (alloc.vec.Vec I128)) => ints v.val.val = y.take k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e hv
      rw [len] at hi
      have vl : v.val.val.length = i.val := by simpa [ly, hi.le] using congrArg List.length hv
      have g1 := List.getElem_of_eq hm1 (i := i.val) (by rw [ints_length, lm]; exact hi)
      have g0 := List.getElem_of_eq hown (i := i.val) (by simp [hi])
      simp only [ints, List.getElem_map, List.getElem_range, List.getElem_ofFn] at g1 g0
      have g2 := abs_lt.1 (mask_small c "pingo/kappa" (input (bytes pid.val) [n.val, K.party K.j]) (.replicate 128 Relation.kappaSize)
        (fun k h => by rw [List.eq_of_mem_replicate h]; decide) i.val (by rwa [List.length_replicate]))
      have g3 := abs_le.1 (kb ⟨i.val, hi⟩)
      rw [← g1] at g2
      rw [← g0] at g3
      simp only [glaze_helped.session.Pool.mask_kappa_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a, ha⟩
      step as ⟨q, hq⟩
      have eq : q.val = a.val := by rw [hq]; simp
      step as ⟨w, hw⟩
      step as ⟨t, ht⟩
      step as ⟨v1, hv1⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), ← hv, hv1]
      simp only [hy, List.getElem_ofFn, maskedKappa]
      unfold Refine.Pingo.Signer.kappaPieces
      rw [← g1, ← g0]
      simp [ints, ht, eq, ha, hw]
    · intro it it' v e hv
      simp only [glaze_helped.session.Pool.mask_kappa_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, rfl, by rwa [len, List.take_of_length_le ly.le] at hv⟩
  rintro ⟨m', v⟩ ⟨e1, hv⟩
  dsimp only at e1 hv
  subst m'
  have vl : v.val.val.length = 128 := by simpa [ly] using congrArg List.length hv
  have ex := c.row.bounds.extra
  have nw : Narrow names.KAPPA_SIZES.to_slice.val key.group.val.d.extra := fun k h => by
    rw [kappa_widths c] at h
    rw [List.eq_of_mem_replicate h, Relation.kappaSize]; omega
  have same : (∀ i < names.KAPPA_SIZES.to_slice.length, Relation.Fits (widths names.KAPPA_SIZES.to_slice.val key.group.val.d.extra)[i]!
      (ints (alloc.vec.Vec.deref v.val).val)[i]!) ↔
      ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (maskedKappa K (bytes pid.val) n.val x.2 t) := by
    rw [kappa_widths c, deref_val, hv]
    have w (i) (hi : i < 128) : (kappaWidths Γ)[i]! = Relation.kappaSize + Γ.row.extra ∧ y[i]! = maskedKappa K (bytes pid.val) n.val x.2 ⟨i, hi⟩ := by
      rw [getElem!_pos _ _ (by rwa [kappaWidths, List.length_replicate]), getElem!_pos _ _ (by omega)]
      exact ⟨List.getElem_replicate _, List.getElem_ofFn _⟩
    exact ⟨fun h t => by have := h t.val (by simp); rwa [(w _ t.2).1, (w _ t.2).2] at this,
      fun h i hi => by have hi : i < 128 := by simpa using hi
                       rw [(w i hi).1, (w i hi).2]; exact h _⟩
  simp only [uncurry_apply_pair]
  step with masked_fit_spec (alloc.vec.Vec.deref v.val) _ _ nw (by simp [vl]) as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  subst b1
  rw [same] at hb
  by_cases q : ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (maskedKappa K (bytes pid.val) n.val x.2 t)
  swap
  · rw [if_neg (mt hb.1 q)]
    simp only [spec_ok, if_neg q]; rfl
  rw [if_pos (hb.2 q)]
  step
  step with pack_masked_spec c.words (alloc.vec.Vec.deref v.val) _ _ out (by simp) nw (by simp [vl]) (same.2 q) (by omega) as ⟨o, ho'⟩
  rw [kappa_widths c, deref_val, hv] at ho'
  set z := kappaPoints K (bytes pid.val) n.val K.j y with hz
  have lz : z.length = 128 := by rw [hz, kappaPoints, List.length_map, List.length_range]
  have lp : mask.points.ints.val.length = 128 := by rw [hm3.length, intPoints, List.length_map, List.length_range, List.length_replicate]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec field.Fe => Holds r.val z) ?_ fun u hu => ?_
  · unfold glaze_helped.session.Pool.mask_kappa_loop1
    refine index_loop _ (fun k (u : alloc.vec.Vec field.Fe) => Holds u.val (z.take k)) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
    · intro i it it' u hi e hu
      rw [len] at hi
      have ul : u.val.length = i.val := by simpa [lz, hi.le] using hu.length
      simp only [glaze_helped.session.Pool.mask_kappa_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a, ha⟩
      step as ⟨f, hf⟩
      step as ⟨g, hg⟩
      have g1 := hm3.get i.val (by omega)
      rw [← hg] at g1
      step with sub_is hf g1 as ⟨d, hd⟩
      step as ⟨u1, hu1⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), hu1]
      refine hu.snoc ?_
      have e1 : y[i.val]! = a.val := by rw [← hv, ha, getElem!_pos _ _ (by simp; omega)]; simp [ints]
      have e2 : z[i.val] = (a.val : F) - (intPoints K K.j "pingo/kappa" (input (bytes pid.val) [n.val, K.party K.j])
          (.replicate 128 Relation.kappaSize))[i.val]! := by
        rw [getElem!_pos _ _ (by rwa [intPoints, List.length_map, List.length_range, List.length_replicate])]
        simp only [hz, kappaPoints, intPoints, List.getElem_map, List.getElem_range, e1, Signer.kappaPieces]
      exact (congrArg (Is d) e2).mpr hd
    · intro it it' u e hu
      simp only [glaze_helped.session.Pool.mask_kappa_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [len, List.take_of_length_le lz.le] at hu⟩
  simp only [spec_ok, if_pos q]
  exact ⟨u, rfl, hu, ho'⟩

omit c in
/-- The bytes and the values of the first k turns. -/
def Masked' (K : Signer Γ) (pid : Bytes) (k : ℕ) (ys : List Bytes) (kappa : List (alloc.vec.Vec (alloc.vec.Vec field.Fe))) : Prop :=
  ys = (List.range k).map (fun n => if K.Active n K.j then putSigned (kappaWidths Γ) (ownKappa K pid n) else []) ∧
  kappa.length = min K.blocks K.turns ∧ (∀ v ∈ kappa, v.length = Γ.row.active) ∧
  ∀ n < k, (K.Active n K.j → KappaFits Γ (ownKappa K pid n)) ∧ ∀ a : Slot Γ, K.seat n a = K.j → ∀ v ∈ kappa[n]?, ∀ u ∈ v.val[a.val]?,
    Holds u.val (kappaPoints K pid n K.j (ownKappa K pid n))

theorem mask_all_runs {p : glaze_helped.session.Pool} (hk : p.key.val = key) (pid : Digest) (kappa : Slice (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
    (h0 : Masked' K (bytes pid.val) 0 [] kappa.val) (out : alloc.vec.Vec U8) (ho : out.val = []) (m : Bytes) :
    Runs (glaze_helped.session.Pool.mask_all p pid kappa out) ((List.range (min K.blocks K.turns)).mapM (fun n => if K.Active n K.j then (do
      let part ← orElse .Refused (K.part n)
      let v (t : Fin 128) := part.2 t + value (without K.j (K.kappaPieces (bytes pid.val) n K.j t))
      need (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (v t)) .Own
      pure (putSigned (kappaWidths Γ) (List.ofFn v)) : P Bytes) else pure []) m).run fun r y => match y with
        | .ok v => r.1 = .Ok () ∧ v.2 = m ∧ bytes r.2.2.val = v.1.flatten ∧ r.2.2.length ≤ 2 ^ 16 ∧
            Masked' K (bytes pid.val) (min K.blocks K.turns) v.1 r.2.1.val
        | .error e => r.1 = .Err e := by
  unfold glaze_helped.session.Pool.mask_all glaze_helped.session.Pool.mask_all_loop
  have len : kappa.len.val = min K.blocks K.turns := by simpa using h0.2.1
  have tn := c.turns
  have ex := c.row.bounds.extra
  rw [← len]
  refine mapM_loop _ _ (fun ys s (x : Slice (alloc.vec.Vec (alloc.vec.Vec field.Fe)) × alloc.vec.Vec U8) => s = m ∧ bytes x.2.val = ys.flatten ∧
    x.2.length ≤ 2 ^ 11 * ys.length ∧ Masked' K (bytes pid.val) ys.length ys x.1.val) _ _ _ _ ⟨rfl, by simp [ho], by simp [ho], h0⟩ ?_ ?_
  · rintro k it it' ⟨ka, o⟩ ys s hk' e yl ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h4 h5 h6
    have kt : k.val < K.turns := by omega
    simp only [glaze_helped.session.Pool.mask_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, arc_deref, hk]
    refine Runs.step (spec_mono (c.own_slot k) fun sl hs => ?_)
    have act := c.slot_some k.val
    have more : ∀ (b : Bytes) (ka' : List (alloc.vec.Vec (alloc.vec.Vec field.Fe))),
        b = (if K.Active k.val K.j then putSigned (kappaWidths Γ) (ownKappa K (bytes pid.val) k.val) else []) → ka'.length = ka.val.length →
        (∀ v ∈ ka', v.length = Γ.row.active) → (∀ n < k.val, ka'[n]? = ka.val[n]?) →
        ((K.Active k.val K.j → KappaFits Γ (ownKappa K (bytes pid.val) k.val)) ∧ ∀ a : Slot Γ, K.seat k.val a = K.j → ∀ v ∈ ka'[k.val]?,
          ∀ u ∈ v.val[a.val]?, Holds u.val (kappaPoints K (bytes pid.val) k.val K.j (ownKappa K (bytes pid.val) k.val))) →
        Masked' K (bytes pid.val) (ys ++ [b]).length (ys ++ [b]) ka' := fun b ka' e1 e2 e3 e4 e5 => by
      rw [List.length_append, List.length_singleton, yl]
      refine ⟨by rw [List.range_succ, List.map_append, ← yl, ← h3, e1, yl]; rfl, e2.trans h4, e3, fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · rw [e4 n hn]; exact h6 n (yl ▸ hn)
      · exact e5
    rcases ha : K.slot k.val with _ | a <;> rw [ha] at hs act <;> rcases sl with _ | sl <;> first | cases hs | skip
    · have na : ¬ K.Active k.val K.j := fun h => by simpa using act.2 h
      rw [if_neg na, run_pure]
      refine Runs.ok ⟨_, rfl, rfl, by simpa using h1,
        by rw [List.length_append]; exact h2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)), more _ _ (if_neg na).symm rfl h5 (fun _ _ => rfl) ⟨fun h => (na h).elim, ?_⟩⟩
      exact fun a h => (na ⟨a, h⟩).elim
    have es : sl.val = a.val := Option.some.inj hs
    have ya : K.Active k.val K.j := act.1 rfl
    rw [if_pos ya, run_bind, run_orElse]
    refine Runs.step (spec_mono (mask_kappa_spec c hk pid k kt o (by omega)) ?_)
    rintro ⟨r, o'⟩ hr
    rcases hp : K.part k.val with _ | x <;> simp only [hp, uncurry'] at hr
    · subst hr
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨_, rfl, rfl⟩
    simp only [Option.elim_some, Option.bind_eq_bind, Option.bind_some, run_bind, run_need]
    by_cases q : ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (maskedKappa K (bytes pid.val) k.val x.2 t)
    swap
    · rw [if_neg q] at hr
      subst hr
      rw [if_neg (show ¬ ∀ t, Relation.Fits _ (x.2 t + _) from q)]
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨_, rfl, rfl⟩
    rw [if_pos q] at hr
    obtain ⟨u, rfl, hu, ho'⟩ := hr
    rw [if_pos (show ∀ t, Relation.Fits _ (x.2 t + _) from q)]
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure]
    have own : ownKappa K (bytes pid.val) k.val = List.ofFn (maskedKappa K (bytes pid.val) k.val x.2) := by rw [ownKappa, if_pos ya, hp]; rfl
    have kl : k.val < ka.val.length := by omega
    have al := h5 _ (List.getElem_mem kl)
    have := a.2
    refine Runs.some ?_
    step as ⟨v, back, hv, hb⟩
    step as ⟨w, back1, hw, hb1⟩
    have wl : (putSigned (kappaWidths Γ) (List.ofFn (maskedKappa K (bytes pid.val) k.val x.2))).length ≤ 2 ^ 11 := by
      rw [putSigned_length, kappaWidths, List.sum_replicate, Relation.kappaSize, smul_eq_mul]; omega
    have lo := congrArg List.length ho'
    rw [List.length_append, bytes_length, bytes_length] at lo
    refine ⟨_, rfl, by rw [ho', h1, List.flatten_append]; simp only [List.flatten_singleton]; rfl, by
      rw [List.length_append, List.length_singleton]
      have : o.val.length ≤ 2 ^ 11 * ys.length := h2
      show o'.val.length ≤ _
      omega, more _ _ (by rw [if_pos ya, own]; rfl) (by simp [hb]) ?_ ?_ ⟨fun _ => ?_, ?_⟩⟩
    · intro z hz
      rw [hb, Slice.set_val_eq] at hz
      rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      · exact h5 z hz
      · rw [hb1]; simp [hv]; simpa using al
    · intro n hn
      rw [hb, Slice.set_val_eq, List.getElem?_set_ne (by omega)]
    · rw [own]
      exact ⟨List.length_ofFn, fun i hi => by rw [getElem!_pos _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]; exact q _⟩
    · intro a' h' z hz u' hu'
      have : a' = a := c.seat_inj _ (h'.trans ((c.slot_iff _ a).1 ha).symm)
      subst this
      rw [hb, Slice.set_val_eq, List.getElem?_set_self kl] at hz
      cases hz
      rw [hb1, alloc.vec.Vec.set_val_eq, ← es, List.getElem?_set_self (by rw [hv, es]; exact lt_of_lt_of_eq a'.2 al.symm)] at hu'
      cases hu'
      rwa [own]
  · rintro it it' ⟨ka, o⟩ ys s e yl ⟨rfl, h1, h2, h3⟩
    simp only [glaze_helped.session.Pool.mask_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, trivial, h1, by dsimp only at h2 ⊢; omega, yl ▸ h3⟩

end Refine.PingoHelped
