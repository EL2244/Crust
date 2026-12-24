import Refine.MoulinHelped.Proof.Engine.CoinAt
import Refine.MoulinHelped.Proof.Packed.FinishFold
import Refine.MoulinHelped.Proof.Packed.FinishParts
open Common Refine.Moulin MoulinMajority MoulinHelped MoulinHelped.Packed
/-! # Round 13 of a packed batch -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (ClaimIs KsAre MClaim RelationsIs)
open Refine.Helped.Fold (Tab tab_vec tab_slice)
open Refine.Helped.Check (quadAt at_fps kis_fps entry_p entry_q join_bytes d_val dq_val)
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed} {t : MoulinHelped.Task G} {i : Party G}

local instance : Algebra (ZMod (modulus true)) (Extension.Root (5 : Fq) (16#usize).val) := inferInstanceAs (Algebra Fq Kq)
theorem place_12 (b : Bool) : place t b 12 = place t b 11 := by rw [place_succ]; cases b <;> rfl
theorem skip_zero (z : Vals) : skip (0, 0) z = z := by funext k; simp [skip]
theorem wide_q (z : Vals) : (wide (skip (16, 0) z)).2 = (wide z).2 := by
  show coordsq.symm _ = coordsq.symm _
  exact congrArg _ (funext fun c => by simp [skip])
/-- A coin that fails where the lists do not fit, and that holds v where they do. -/
def Tossed {W V : Type} (R : W → V → Prop) (fits a : Prop) (v : V) (r : core.result.Result W Abort) : Prop :=
  r = .Err .Inconsistent ∧ ¬ fits ∨ ∃ c, r = .Ok c ∧ a ∧ (fits → R c v)
/-- The three coins of reply 12. -/
theorem coins_of (R : Round X role 11 H H' e d x common γ o) (L : LayoutIs p.l H'.l.task) :
    let fits := (fit G.point H'.l.task.dealers.toFinset H'.l.task.f (γ 12).list).isSome = true
    ∃ a b c : Prop, (a → b → c → fits) ∧ engine.coin e.ch d 0#usize ⦃ Tossed KIs fits a (course H'.l.task γ).r₀.1 ⦄ ∧
      engine.coin_q e.ch d 2#usize ⦃ Tossed Check.QIs fits b (course H'.l.task γ).r₀.2 ⦄ ∧
      engine.coin e.ch d 1#usize ⦃ Tossed KIs fits c (course H'.l.task γ).σ ⦄ := by
  have hf : H.l.fields = [.list [(false, 8), (false, 8), (true, 16)]] := by rw [R.fields, rounds_eq L.ok.packed]; rfl
  have hg : GroupIs e.ch.group H.l.task := R.t_eq ▸ R.early.ch.group
  have c0 := Check.coin_at X R.landed hg hf 0#usize rfl (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common
  have c1 := Check.coin_at X R.landed hg hf 1#usize rfl (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common
  have c2 := Check.coin_q_at X R.landed hg hf 2#usize rfl (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common
  have cut' (j) := Check.listed_cut R.landed hf rfl (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common (j := j)
  rw [← R.heard, R.t_eq] at c0 c1 c2 cut'
  rw [show Form.span (List.take (0#usize).val [(false, 8), (false, 8), (true, 16)]) = (0, 0) from rfl] at c0
  rw [show Form.span (List.take (1#usize).val [(false, 8), (false, 8), (true, 16)]) = (8, 0) from rfl] at c1
  rw [show Form.span (List.take (2#usize).val [(false, 8), (false, 8), (true, 16)]) = (16, 0) from rfl] at c2
  set w := (γ (11 + 1)).list
  have fits : (fit G.point H'.l.task.dealers.toFinset H'.l.task.f w).isSome ↔ (FitsIn false H'.l.task.dealers.toFinset H'.l.task.f 8 (fun j => skip (0, 0) (w j)) ∧
      FitsIn false H'.l.task.dealers.toFinset H'.l.task.f 8 fun j => skip (8, 0) (w j)) ∧ FitsIn true H'.l.task.dealers.toFinset H'.l.task.f 16 fun j => skip (16, 0) (w j) := by
    rw [fit_iff_halves (s := H'.l.task.dealers.toFinset) (m := (16, 16)) fun j hj => cut' j (List.mem_toFinset.1 hj)]
    simp only [skip_zero]
    exact and_congr (fitsIn_add (h := false) (n := 8) (8, 0)) (fitsIn_congr fun j _ k _ => by simp [half_skip])
  have el (ft : (fit G.point H'.l.task.dealers.toFinset H'.l.task.f w).isSome) : ∃ v, fit G.point H'.l.task.dealers.toFinset H'.l.task.f w = some v ∧
      listed H'.l.task γ 12 = v 0 := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ft
    exact ⟨v, hv, by rw [listed, show (γ 12).list = w from rfl, hv]; rfl⟩
  refine ⟨_, _, _, fun a b c => fits.2 ⟨⟨a, c⟩, b⟩, spec_mono c0 ?_, spec_mono c2 ?_, spec_mono c1 ?_⟩ <;> rintro (a | a) h
  · refine .inr ⟨a, rfl, h.1, fun ft => ?_⟩
    obtain ⟨v, hv, e⟩ := el ft
    have := h.2 _ (OnCurve.skip (a := (0, 0)) (onCurve_of_fit hv false _))
    rw [skip_zero] at this
    show KIs a (wide (listed H'.l.task γ 12)).1
    rw [e]; exact this
  · exact .inl ⟨congrArg _ h.1, fun u => h.2 (fits.1 u).1.1⟩
  · refine .inr ⟨a, rfl, h.1, fun ft => ?_⟩
    obtain ⟨v, hv, e⟩ := el ft
    have := h.2 _ (OnCurve.skip (a := (16, 0)) (onCurve_of_fit hv true _))
    show Check.QIs a (wide (listed H'.l.task γ 12)).2
    rw [e]; exact (congrArg (Check.QIs a) (wide_q _)).mp this
  · exact .inl ⟨congrArg _ h.1, fun u => h.2 (fits.1 u).2⟩
  · refine .inr ⟨a, rfl, h.1, fun ft => ?_⟩
    obtain ⟨v, hv, e⟩ := el ft
    have := h.2 (fun k => skip (8, 0) (v k)) (OnCurve.skip (a := (8, 0)) (onCurve_of_fit hv false _))
    show KIs a (wide (skip (8, 0) (listed H'.l.task γ 12))).1
    rw [e]; exact this
  · exact .inl ⟨congrArg _ h.1, fun u => h.2 (fits.1 u).1.2⟩
/-- The sum of fit on mq with its blind. -/
theorem fit_kept_q {r : Check.KQ} {ρ : Check.Kp × Kq} (hr : Check.QIs r ρ.2) {v : List U32} (hv : HoldsQ v (count t true).2 (Packed.points t i o true))
    {s z : Slice U32} (hs : s.val = v.take (2816 * t.candidates + t.macCount.2 + 16)) (hz : z.val = []) : open.fit_sum field.Fq.Insts.Moulin_coreFieldScalar
      (extension.Ext.Insts.Moulin_coreFieldElement 16#usize field.Fq.Insts.Moulin_coreFieldScalar) r z s ⦃ y =>
      HoldsQ (alloc.vec.Vec.val y) 16 (fitOf t i ρ true o) ⦄ := by
  let X' := Packed.points t i o true
  let n' : ℕ × ℕ := ((count t true).1 - 8, (count t true).2 - 32)
  let g' := place t true 11 - (count t true).1
  have cq : (count t true).2 = 2816 * t.candidates + t.macCount.2 + 32 := rfl
  refine Check.fit_q hr hz (n := (n'.1 + g', n'.2)) (z := cat n' X' (cat (g', 0) (skip (n'.1 + 8, 0) X') (skip n' X'))) ?_
  obtain ⟨g1, g2⟩ := (holdsIn_iff (h := true) (L := fqLaws)).1 (holdsIn_q.2 hv)
  refine holdsIn_q.1 ((holdsIn_iff (h := true) (L := fqLaws)).2 ⟨fun u hu => g1 u (List.mem_of_mem_take (hs ▸ hu)), ?_⟩)
  rw [hs, List.map_take, g2, ← List.map_take, List.take_range, min_eq_left (by omega), show n'.2 + 16 = 2816 * t.candidates + t.macCount.2 + 16 from rfl]
  refine List.map_congr_left fun k _ => ?_
  simp only [half_cat, half_skip, if_true, Nat.not_lt_zero, if_false, Nat.sub_zero]
  split
  · rfl
  · rw [Nat.add_sub_cancel' (by omega)]
/-- The state from its fields. -/
def whole {β : Type} (z : packed.layout.Layout × coins.Work × secret.Secret (alloc.vec.Vec U64) × secret.Secret (alloc.vec.Vec U64) × secret.Secret (alloc.vec.Vec U32) ×
    secret.Secret (alloc.vec.Vec U64) × secret.Secret (alloc.vec.Vec U64) × secret.Secret (alloc.vec.Vec U64) × secret.Secret (alloc.vec.Vec U64) × coins.Coins ×
    secret.Secret (alloc.vec.Vec U64) × secret.Secret (alloc.vec.Vec U64) × relations.Relations × secret.Secret (alloc.vec.Vec U64) × alloc.vec.Vec U32 ×
    prepare.Outputs × K × alloc.vec.Vec packed.verify.Part × alloc.vec.Vec Both × secret.Secret (Array K 1#usize) × secret.Secret (alloc.vec.Vec K) ×
    Array (secret.Secret (alloc.vec.Vec U8)) 2#usize × β) : packed.Packed × β :=
  let (a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w) := z
  (⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v⟩, w)
set_option maxHeartbeats 400000 in
theorem join_round (R : Round X role 11 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 11 p) :
    packed.finish.Packed.join (X := X.ext) p e d ⦃ Passes X role 13 H' γ o ⦄ := by
  have L := S.all.layout; have pl := plan_le L.ok; have hP := plan_sized L.ok; have C := R.early.ch; have d8 := d_val; have d16 := dq_val
  obtain ⟨q1, -⟩ := pieces_at L; obtain ⟨-, -, c2⟩ := counts_at L
  have mx := L.max; have sh := R.shaped L (by omega); have F := L.facts; have k0 := (plan H'.l.task).k1_pos
  have ks : p.l.pieces.val.map (·.val) = [(plan H'.l.task).k1, (plan H'.l.task).k2] := L.pieces
  have p0 := S.all.parts le_rfl
  obtain ⟨a0, a1, a2, all, t0, t2, t1⟩ := coins_of R L
  have why := R.why_list (F := [(false, 8), (false, 8), (true, 16)]) (by rw [rounds_eq L.ok.packed]; rfl)
  set y := course H'.l.task γ
  set v := vals H'.l.task H'.l.party o
  unfold packed.finish.Packed.join Passes
  rw [show Test H'.l.task γ (13 - 1) = ((fit G.point H'.l.task.dealers.toFinset H'.l.task.f (γ 12).list).isSome ∧ y.σ ≠ 0) by simp [Test, y]]
  step as ⟨k1, h1⟩
  have h1 : k1.val = (plan H'.l.task).k1 := h1 ▸ q1
  refine spec_bind t0 ?_
  rintro _ (⟨rfl, no⟩ | ⟨r, rfl, u0, hr⟩)
  · simp only [err_branch, err_back, bind_tc_ok, spec_ok, if_neg fun u : _ ∧ _ => no u.1, why, if_neg no]; rfl
  rw [ok_branch, bind_tc_ok]
  refine spec_bind t2 ?_
  rintro _ (⟨rfl, no⟩ | ⟨rq, rfl, u2, hq⟩)
  · simp only [err_branch, err_back, bind_tc_ok, spec_ok, if_neg fun u : _ ∧ _ => no u.1, why, if_neg no]; rfl
  simp only [ok_branch, none_ok, bind_tc_ok]
  refine spec_bind t1 ?_
  rintro _ (⟨rfl, no⟩ | ⟨σ, rfl, u1, hσ⟩)
  · simp only [err_branch, err_back, bind_tc_ok, spec_ok, if_neg fun u : _ ∧ _ => no u.1, why, if_neg no]; rfl
  have fits := all u0 u2 u1
  replace hr := hr fits; replace hq := hq fits; replace hσ := hσ fits
  rw [ok_branch, bind_tc_ok]
  refine spec_bind k_zero fun z0 hz0 => spec_bind (Ext.ne_spec fpLaws _ hσ hz0) fun b hb => ?_
  rw [require_eq, bind_tc_ok]
  cases b
  · simp only [Bool.false_eq_true, if_false, err_branch, err_back, bind_tc_ok, spec_ok, why, if_pos fits]
    exact (if_neg fun u => Bool.false_ne_true (hb.2 u.2)).mpr rfl
  have yes : (fit G.point H'.l.task.dealers.toFinset H'.l.task.f (γ 12).list).isSome ∧ y.σ ≠ 0 := ⟨fits, hb.1 rfl⟩
  simp only [if_true, ok_branch, bind_tc_ok, eq_true yes, secret_deref, secret_deref_mut]
  refine spec_bind C.is_party fun b1 hb1 => spec_bind (Pₘ := fun z => State H'.l.task H'.l.party γ o role 12 (whole z).1 ∧
    (role ≠ .follower → KsAre (alloc.vec.Vec.val (whole z).2.1) (2 * (plan H'.l.task).k1 - 2)
      ((plan H'.l.task).second.masked (c₁ H'.l.task y v (G.point H'.l.party)) 0)) ∧
    if role ≠ .follower ∧ H'.l.party ∈ H'.l.task.dealers then KsAre (alloc.vec.Vec.val (whole z).2.2) (2 * (plan H'.l.task).k1 - 2)
      ((plan H'.l.task).second.masked (c₁' H'.l.task y v) 0) else alloc.vec.Vec.val (whole z).2.2 = []) ?_ ?_
  swap
  · rintro ⟨l, w, s, s1, s2, s3, s4, s5, s6, c, s7, s8, r4, s9, im, ou, e2, v1, v2, s10, s11, a, first, second⟩ ⟨S', h3, h4⟩
    simp only [uncurry_apply_pair]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    have e2' : j2.val = 2 * (plan H'.l.task).k1 - 2 := by omega
    refine spec_bind (summed_spec R (S'.keptAs (by omega)) (by omega) (S'.all.sigma le_rfl) (fun r => by rw [deref_val, e2']; exact h3 r)
      (by rw [deref_val, e2']; exact h4) (by omega)) fun m hm => (spec_ok _).2 ⟨m, rfl, fun _ u => ?_, S'⟩
    subst u
    rw [R.next (by omega), rounds_eq L.ok.packed]
    have := hm (H'.sent' (Packed.sentAt H'.l.task γ H'.l.party 13)) ((Packed.sentAt H'.l.task γ H'.l.party 13).body H'.own) rfl rfl (by
      rw [e2', hj, d8, show 8 * (2 * (plan H'.l.task).k1 - 2) = 16 * (plan H'.l.task).second.len - 16 by show _ = 16 * (plan H'.l.task).k1 - 16; omega]
      show cut _ (ofP (flatten (field2 H'.l.task y v H'.l.party)) + _) = _
      exact congrArg (fun φ => cut _ (ofP (flatten φ) + _)) (funext fun k => by rw [field2, masked_less _ _ (mask2 H'.l.task v)]; rfl))
    rwa [e2', show 8 * (2 * (plan H'.l.task).k1 - 2) = 16 * (plan H'.l.task).k1 - 16 by omega] at this
  by_cases rf : role = .follower
  · rw [if_neg (by simp [hb1, rf]), spec_ok]
    exact ⟨⟨S.all.late le_rfl le_rfl rfl rfl rfl hσ fun _ => S.all.folded (by omega),
      fun r => ⟨(S.idle r).toUnkept.of rfl rfl rfl rfl rfl rfl, (S.idle r).relations, (S.idle r).folded⟩, fun r => absurd rf r, fun r => absurd rf r,
      fun k => (S.helper k).of rfl rfl rfl rfl rfl rfl⟩, fun r => absurd rf r, by rw [if_neg fun u => u.1 rf]; rfl⟩
  rw [if_pos (by simp [hb1, rf])]
  have P := S.plain rf
  have cn := F.counts; have k2 := F.k2; have := F.B_le; have := F.T_le; have := F.k63
  have cf : (count H'.l.task false).1 ≤ 2 ^ 22 := (Nat.le_mul_of_pos_left _ (by omega)).trans cn.1
  have kb : H'.l.task.slots * polysPerVector H'.l.task ≤ 63 * (11 * 128 * 32) := Nat.mul_le_mul (by omega) (by omega)
  have mk (a : secret.Secret (alloc.vec.Vec U64)) : core.mem.take (secret.Secret.Insts.CoreDefaultDefault (alloc.vec.Vec.Insts.CoreDefaultDefault U64)
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes)) a = .ok (a, alloc.vec.Vec.new U64) := by
    simp [core.mem.take, secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  refine spec_bind (Eng.len_spec (P.seen rfl)) fun cnt hcnt => ?_
  have hcnt : cnt.val = (checked H'.l.task γ).length := by rw [hcnt, seenTo, List.length_map]; rfl
  simp only [mk, bind_tc_ok, uncurry_apply_pair, massert, Std.lift]
  refine spec_bind (fit_spec' (ρ := y.r₀) hr false (by rw [deref_val]; exact P.plain (by omega) (by omega)) (by simp [count])
    (by rw [place_false_11]; omega) (place_12 (t := H'.l.task) false ▸ P.given le_rfl)) fun f0 hf0 =>
    spec_bind (entry_p (by rw [deref_val]; exact hf0) (by omega)) fun e0 he0 => ?_
  rw [if_pos (by decide), bind_tc_ok]
  step as ⟨s18, back, h18, hb18⟩
  step as ⟨fits0, hfits0⟩
  have hf0 : bytes (fits0.val[0]'(by simp)).val = MoulinHelped.pack [(false, 8)] (fitOf H'.l.task H'.l.party y.r₀ false o) := by
    simp only [hfits0, Array.set_val_eq, List.getElem_set]; exact he0
  refine spec_bind (first_spec (p := { p with given := alloc.vec.Vec.new _, sigma := σ, fits := fits0 }) L sh C.group C.member (C.me_eq rf)
    (P.seen rfl) (P.mixed (by omega) le_rfl) hr hσ) ?_
  rintro ⟨Q, _⟩ ⟨hQ, ra, mb, rfl⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (products_spec hP ks hQ) fun first hfirst => ?_
  step as ⟨v5, hv5⟩
  rw [p0, List.nil_append] at hv5
  have KA := S.keptAs (by omega)
  refine spec_bind (KeptAs.holds (p := { p with
    work := { p.work with relations := ra }, given := alloc.vec.Vec.new _, mixed := mb, sigma := σ, parts := v5, fits := fits0 }) ⟨KA.layout, KA.kept⟩)
    fun b2 hb2 => ?_
  have pub {q : packed.Packed} (e1 : q.l = p.l) (e2 : q.images = p.images) (e3 : q.outputs = p.outputs) (e4 : q.sigma = σ) (e5 : q.folded = p.folded) :
      Public H'.l.task H'.l.party γ o role 12 q := S.all.late le_rfl le_rfl e1 e2 e3 (e4 ▸ hσ) fun _ => e5 ▸ S.all.folded (by omega)
  refine spec_bind (Pₘ := fun z => State H'.l.task H'.l.party γ o role 12 (whole z).1 ∧
    if role ≠ .follower ∧ H'.l.party ∈ H'.l.task.dealers then KsAre (alloc.vec.Vec.val (whole z).2) (2 * (plan H'.l.task).k1 - 2)
      ((plan H'.l.task).second.masked (c₁' H'.l.task y v) 0) else alloc.vec.Vec.val (whole z).2 = []) ?_ ?_
  swap
  · rintro ⟨l, w, s, s1, s2, s3, s4, s5, s6, c, s7, s8, r4, s9, im, ou, e2, v1, v2, s10, s11, a, second⟩ ⟨S', h4⟩
    simp only [uncurry_apply_pair]
    exact (spec_ok _).2 ⟨S', fun _ => hfirst, h4⟩
  by_cases kp : H'.l.party ∈ H'.l.task.holders
  swap
  · rw [if_neg (by simp [hb2, Holder, kp]), spec_ok]
    exact ⟨⟨pub rfl rfl rfl rfl rfl, fun r => absurd r rf, fun _ => .late le_rfl (fun _ => P.plain (by omega) (by omega))
      (fun _ => ⟨Q, by simp only [whole, hv5]; rfl, hQ⟩) (fun _ => hf0) (by omega), fun _ k => absurd k kp,
      fun k => (S.helper k).of rfl rfl rfl rfl rfl rfl⟩, by rw [if_neg fun u => kp (dealer_keeps R.sound L.ok.packed u.2)]; rfl⟩
  rw [if_pos (by simp [hb2, Holder, kp, rf])]
  have T := S.held rf kp
  have ct := @count_kept G H'.l.task
  refine spec_bind (fit_spec' (ρ := y.r₀) hr true (by rw [deref_val]; exact T.kept (by omega)) (by omega) (by rw [place_true_11]; omega)
    (by rw [place_true_11, Nat.add_sub_cancel_left]; exact T.given (by omega) le_rfl)) fun f1 hf1 =>
    spec_bind (entry_p (by rw [deref_val]; exact hf1) (by omega)) fun (e1 : alloc.vec.Vec U8) (he1 : bytes e1.val = _) => ?_
  rw [if_pos (by decide), bind_tc_ok]
  step as ⟨s38, back1, h38, hb38⟩
  step as ⟨a5, ha5⟩
  step as ⟨s39, back2, h39, hb39⟩
  have e39 : s39 = e1 := by simp only [h39, ha5, Array.set_val_eq, List.getElem_set]; rfl
  subst e39
  have cq : (count H'.l.task true).2 = 2816 * H'.l.task.candidates + H'.l.task.macCount.2 + 32 := rfl
  step as ⟨j, hj⟩
  step as ⟨j1, hj1⟩
  have TQ := holdsIn_q.2 (T.keptQ (by omega))
  have ej : j1.val = 2816 * H'.l.task.candidates + H'.l.task.macCount.2 + 16 := by rw [hj1, hj, c2, d16]; omega
  refine spec_bind (Pts.vec_to _ j1 (by rw [TQ.length]; omega)) fun s41 h41 => ?_
  refine spec_bind (fit_kept_q hq (T.keptQ (by omega)) (by rw [h41, ej]) rfl) fun f2 hf2 =>
    spec_bind (entry_q (by rw [deref_val]; exact hf2) (by omega)) fun (e2 : alloc.vec.Vec U8) (he2 : bytes e2.val = _) =>
    spec_bind (join_bytes s39 _ (by rw [deref_val, Check.packed_le he1, Check.packed_le he2]; decide)) fun s46 h46 => ?_
  refine spec_bind (second_spec (p := { p with
    work := { p.work with relations := ra }, given := alloc.vec.Vec.new _, given_kept := alloc.vec.Vec.new _, mixed := mb, sigma := σ, parts := v5
    fits := back2 s46 }) L sh (T.seen (by omega) le_rfl) (T.nonces (by omega) le_rfl) (T.tied rfl) hr hσ cnt hcnt) ?_
  rintro ⟨Q1, _⟩ ⟨hQ1, hz, na, ta, sa, rfl⟩
  simp only [uncurry_apply_pair]
  refine spec_bind C.group.dealers_spec fun ds hds => spec_bind (C.among dealers_sub (by rwa [deref_val])) fun b3 hb3 =>
    spec_bind (Pₘ := fun z : packed.Packed × alloc.vec.Vec K => z.1 = { p with
      work := { p.work with relations := ra }, given := alloc.vec.Vec.new _, given_kept := alloc.vec.Vec.new _, mixed := mb, nonces := na, tied := ta
      second := sa, sigma := σ, parts := v5, fits := back2 s46 } ∧ if role ≠ .follower ∧ H'.l.party ∈ H'.l.task.dealers then
        KsAre z.2.val (2 * (plan H'.l.task).k1 - 2) ((plan H'.l.task).second.masked (c₁' H'.l.task y v) 0) else z.2.val = []) ?_ ?_
  · by_cases c : role ≠ .follower ∧ H'.l.party ∈ H'.l.task.dealers
    · rw [if_pos (by simp only [hb3, decide_eq_true c])]
      exact spec_bind (products_spec hP ks hQ1) fun s hs => (spec_ok _).2 ⟨rfl, by rw [if_pos c]; exact hs⟩
    · rw [if_neg (by simp only [hb3, decide_eq_false c]; simp), spec_ok, if_neg c]; exact ⟨rfl, rfl⟩
  rintro ⟨_, second⟩ ⟨rfl, h5⟩
  simp only [uncurry_apply_pair]
  step as ⟨e4, he4⟩
  step as ⟨a9, ha9⟩
  have : v5.val.length = 1 := by rw [hv5]; rfl
  step as ⟨v15, hv15⟩
  rw [hv5] at hv15
  refine ⟨⟨pub rfl rfl rfl rfl rfl, fun r => absurd r rf, fun _ => .late le_rfl (fun _ => P.plain (by omega) (by omega))
    (fun _ => ⟨Q, by simp only [whole, hv15]; rfl, hQ⟩) (fun _ => ?_) (by omega), fun _ _ => .late le_rfl (T.kept (by omega)) (T.keptQ (by omega))
      (fun _ => ⟨⟨Q1, by simp only [whole, hv15]; rfl, hQ1⟩, by simp only [whole, ha9, Array.set_val_eq, List.getElem_set]; exact he4 ▸ hz⟩) (fun _ => ?_)
      (by omega) (by omega) (by omega), fun k => absurd kp k⟩, h5⟩
  · simp only [whole, hb39, ha5, hb38, Array.set_val_eq, List.getElem_set]; exact hf0
  · simp only [whole, hb39, Array.set_val_eq, List.getElem_set]
    rw [Check.pack_pair, ← he1]; exact h46.trans (by rw [deref_val, he2])
end Refine.Helped.Packed
