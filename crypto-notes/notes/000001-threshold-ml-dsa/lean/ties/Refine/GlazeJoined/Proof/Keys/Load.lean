import Refine.GlazeJoined.Proof.Keys.Tested
import Refine.GlazeJoined.Proof.Nonce.Samplers
import Refine.GlazeJoined.Proof.Steer.Installed
/-! # load, checked and group -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff pairs)
open Glaze.Nonce (wideOf restOf KeyIn)
open _root_.Glaze.Game (Starts)
variable {r : rows.Row} {f : rows.Follows}

theorem stored : keys.STORED ⦃ x => x.val = 524286 ⦄ := by
  unfold keys.STORED rows.RESPONSE_PRIME
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  rw [eb, ea]; rfl
theorem same_spec (a b : Std.Array U8 64#usize) :
    keys.open_entry_loop0 ⟨0#usize, 64#usize⟩ a b 0#u8 ⦃ r => (r != 0#u8) = true ↔ bytes b.val ≠ bytes a.val ⦄ :=
  (show keys.open_entry_loop0 _ a b _ = glaze.list.load_entry_loop1 _ a b _ from rfl) ▸ Glaze.Listed.same_spec a b
theorem idle_spec (a b : Std.Array U8 64#usize) : keys.open_entry_loop2 ⟨0#usize, 64#usize⟩ a b 0#u8 ⦃ _ => True ⦄ := by
  unfold keys.open_entry_loop2
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial (fun i it it' o hi e _ => ?_) fun it it' o e _ => by simp [keys.open_entry_loop2.body, e]
  simp only [keys.open_entry_loop2.body, e, bind_tc_ok, lift]
  step; step; exact ⟨_, rfl⟩
theorem match_spec (h : Std.Array I32 128#usize) (T : glaze.key.Tested) (n : Usize) (hn : n.val = 128) :
    keys.open_entry_loop1 ⟨0#usize, n⟩ h T 0#i64 ⦃ T' y => T' = T ∧ ((y != 0#i64) = true ↔ (ip T.kappa).toList.take 128 ≠ ints h.val) ⦄ := by
  unfold keys.open_entry_loop1
  refine index_loop _ (fun u (x : I64) => x = 0#i64 ↔ ∀ i : ℕ, i < u → (T.kappa.val[i]!).val = (h.val[i]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e g
    have hi : i.val < 128 := hn ▸ hi
    simp only [keys.open_entry_loop1.body, e, bind_tc_ok, lift]
    step with read_spec T.kappa i (by show _ < 256; omega) as ⟨x, ex⟩
    step with read_spec h i hi as ⟨y, ey⟩
    refine ⟨_, rfl, ?_⟩
    rw [Nat.forall_lt_succ_right, ← g, ← ex, ← ey, or_zero, xor_zero, IScalar.eq_equiv x, show (IScalar.cast .I64 y).val = y.val by scalar_tac]
  · intro it it' o e g
    simp only [keys.open_entry_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [bne_iff_ne, ne_eq, g, hn]
    have get (i : ℕ) (hi : i < 128) (h1 h2) : ((ip T.kappa).toList.take 128)[i]'h1 = (ints h.val)[i]'h2 ↔ (T.kappa.val[i]!).val = (h.val[i]!).val := by
      rw [List.getElem_take, Vector.getElem_toList, ip_get, getElem!_pos h.val i (by simpa using hi)]
      simp [ints]
    exact not_congr ⟨fun g => List.ext_getElem (by simp) fun i h1 h2 => (get i (by simpa using h2) h1 h2).2 (g i (by simpa using h2)),
      fun g i hi => (get i hi (by simpa using hi) (by simpa using hi)).1 (by simp only [g])⟩
theorem clone_set (v : Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice) fun x _ => rfl)
  unfold alloc.vec.CloneVec.clone
  rw [e, bind_tc_ok]

/-- The key of the entry e. -/
def Is (reciprocal root : Start) (r : rows.Row) (f : rows.Follows) (g : Std.Array U8 64#usize) (e : keys.Entry) (K : keys.Key) (κ : R) : Prop :=
  (K.id, K.share, K.scale, K.row, K.form, K.pairs, K.set, K.group) = (e.id, e.share, e.scale, e.row, r.form, e.pairs, e.set, g) ∧
    ip K.tested.kappa = κ ∧ Widened r reciprocal root f ⟨e.rest, e.scale⟩ K.tested ∧ Tested r K
theorem open_spec [Ext] (hw : Words64) {reciprocal root} (ans : Answers reciprocal root) (st : Starts reciprocal root) (g) (l : keys.List) (e : keys.Entry)
    (er : l.row e.row = ok (some r)) (hp : Plain r.form) (hf : Follows r f) (sealed : Bool) :
    keys.open_entry g l e sealed ⦃ y => Told (Is reciprocal root r f g e) y.1 (loaded r l f.check (bytes g.val) e (sealed = true)) ⦄ := by
  have hN := N_val
  have hr := (row_at er).2.1
  have pl := polys_le r.core
  have sz := (row_sizes hr).signers
  obtain ⟨b1, e1, h1⟩ := spec_imp_exists (serves_spec l r e.set.deref)
  obtain ⟨b2, e2, h2⟩ := spec_imp_exists (sized_spec hr hp e.set.deref e.id e.share.len e.rest.len e.pairs.len e.scale (by simp) (share := e.share.val)
    (rest := e.rest.val) (n := e.pairs.length) (by simp) (by simp) (by simp))
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (group_read r)
  obtain ⟨m, em, hm⟩ := spec_imp_exists stored
  have g0 := group_nonneg hr
  rw [deref_val] at h1 h2
  unfold keys.open_entry loaded
  simp only [er, core.option.Option.ok_or, br_ok, bind_tc_ok, ne_of_eq form.Form.Insts.CoreCmpPartialEqForm (form_eq _ _), e1, e2, ei, em, ct.open,
    show @keys.open_entry_loop3 = keys.open_entry_loop1 from rfl]
  by_cases A : e.form = r.form ∧ (sealed = true → groupSize r = 0) ∧ b1 = true ∧ b2 = true
  swap
  · rw [if_pos (show ¬ (_ ∧ _ ∧ Serves l r _ ∧ _) by rwa [← h1, ← h2])]
    have : i > 0#i64 ↔ ¬ groupSize r = 0 := by rw [gt_iff_lt, IScalar.lt_equiv, hi]; simp; omega
    by_cases c1 : e.form = r.form <;> cases sealed <;> by_cases c2 : groupSize r = 0 <;> cases b1 <;> cases b2 <;> simp_all [Told]
  obtain ⟨A1, A2, rfl, rfl⟩ := A
  have sv := h1.1 rfl
  have sd := h2.1 rfl
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sd
  rw [if_neg (show ¬ ¬ (_ ∧ _ ∧ Serves l r _ ∧ _) from not_not.2 ⟨A1, A2, sv, h2.1 rfl⟩), if_neg (by simpa using A1)]
  have below (j) (hj : j ∈ e.set.val) : j.val < r.core.n.val := s3 _ (mem_nats.1 hj)
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (digest_spec hw g r hr e (by omega) (by omega) (by have := sv.2.2.1; rw [nats_length] at this; omega)
    fun j hj => (below j hj).trans_eq s6.symm)
  obtain ⟨b3, e3, h3⟩ := spec_imp_exists (bad_share_spec r e.share.deref e.rest.deref m (by simp; omega) (by omega))
  obtain ⟨b4, e4, h4⟩ := spec_imp_exists (keys_apart_spec e.pairs.deref e.set.deref e.id (by have := s3 _ s1; simp; change e.pairs.val.length = _ at s6; omega))
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (tested_spec ans st hr hp hf ⟨e.rest, e.scale⟩)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (same_spec e.digest d)
  obtain ⟨_, eu, -⟩ := spec_imp_exists (idle_spec e.digest d)
  simp only [deref_val, hm] at h3 h4
  simp only [ed, e3, e4, ez, eu, bind_tc_ok, if_true, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, uncurry_apply_pair, ey, clone_set]
  have nz : sealed = true → ¬ i > 0#i64 := fun q => by have := A2 q; scalar_tac
  by_cases c : sealed = true → stamp r (bytes g.val) e = bytes e.digest.val
  swap
  · obtain ⟨rfl, c'⟩ := Classical.not_imp.1 c
    rw [if_pos rfl, if_neg (nz rfl), if_pos (by rw [hz, hd]; exact c'), if_pos (And.intro rfl c')]; simp [Told]
  rw [if_neg (show ¬ (sealed = true ∧ _ ≠ _) from fun z => z.2 (c z.1))]
  cases sealed <;> [rw [if_neg Bool.false_ne_true]; rw [if_pos rfl, if_neg (nz rfl), if_neg (by rw [hz, hd]; exact not_not.2 (c rfl))]]
  all_goals
    cases b3
    swap
    · rw [if_pos rfl, if_neg fun z => by simpa using h3.2 z.1]; simp [Told]
    cases b4
    · rw [if_neg (by simp), if_neg (by simp), if_neg fun z => by simpa using h4.2 z.2]; simp [Told]
    rw [if_neg (by simp), if_pos rfl, if_pos ⟨h3.1 rfl, h4.1 rfl⟩]
    obtain T | err := y <;> rcases hv : passed r f.check ⟨e.rest, e.scale⟩ with e' | κ <;> rw [hv] at hy <;>
      simp only [Told] at hy <;> simp only [core.result.Result.map_err, bind_tc_ok, br_ok, br_err, pass_err,
        keys.open_entry.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckLoad.call_once]
    swap
    · simp [Told]
    obtain ⟨eκ, wid, sm, ki⟩ := hy
    step as ⟨n, en⟩
    step with match_spec e.kappa T n (by rw [en, hN]) as ⟨T', o, eT, ho⟩
    subst eT
    rw [eκ] at ho
    split <;> rename_i c
    · rw [if_neg (ho.1 c)]; simp [Told]
    rw [if_pos (not_not.1 (mt ho.2 c)), spec_ok]
    obtain ⟨T₀, sh, eT, -⟩ := id wid
    obtain ⟨c1, -, -, -, c5⟩ := sh.copied
    refine ⟨rfl, eκ, wid, ⟨s2, below⟩, ⟨s4, fun x hx v hv => ((h3.1 rfl).1 x hx v hv).trans_lt (by norm_num)⟩, eκ ▸ sm, ⟨s7, by rw [eT, c1], ?_⟩, ?_, ki⟩
    · rw [eT, ← hf.check.1.1]; exact c5
    · rw [eT, ← hf.check.1.2.2.2.2.2.2.2.2.1]; exact sh.variances
theorem loads : Loads := by
  intro _ g l e hw
  refine ⟨fun er => ?_, fun r f er hp hf => ⟨?_, ?_⟩⟩
  · simp [keys.load, keys.checked, keys.open_entry, er, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · exact spec_bind (open_spec hw answers starts g l e er hp hf true) fun ⟨y, _⟩ h => (spec_ok _).2 (by simp only [] at h; exact h)
  · exact spec_bind (open_spec hw answers starts g l e er hp hf false) fun ⟨y, _⟩ h => (spec_ok _).2 (by simp only [Bool.false_eq_true] at h; exact h)

theorem key_name_spec (p : glaze.fips.Public) {A} (h : KeyIs p.format p A) : glaze.session.key_name p ⦃ g => bytes g.val = nameOf p ⦄ := by
  have : p.pk.length < 2 ^ 30 := by rw [h.pk]; cases p.format <;> decide
  unfold glaze.session.key_name
  simp only [lift, bind_tc_ok]
  refine spec_mono (Glaze.digest_spec (Glaze.named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  rw [hr]; simp [nameOf, parts, text]
theorem samplers_any (hr : IsRow r) (hf : Follows r f) : ∃ s, glaze.nonce.Samplers.new f.score = ok s := by
  obtain ⟨h, -, -, -, -, fits, planes⟩ := (fine hr hf).1
  have v1 := h.variances _ (show (Glaze.Listed.rowOf f.check).v₁ ∈ _ by simp)
  have v0 := h.variances _ (show (Glaze.Listed.rowOf f.check).v₀ ∈ _ by simp)
  have v2 := h.variances _ (show (Glaze.Listed.rowOf f.check).v₂ ∈ _ by simp)
  simp only [Glaze.Listed.rowOf, Glaze.KeyCheck.rowOf] at v1 v0 v2 fits planes
  obtain ⟨a, w, y, -, -, -, ev⟩ := Glaze.Play.Steps.vars_spec f.check fun v hv => by
    simp only [pairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [abs_lt] <;> omega
  obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  have ev' := ev
  simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at ev'
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := ev'
  have pl := polys_le r.core
  obtain ⟨x, -, lx, hx⟩ := spec_imp_exists (Steers.fresh_rows core.clone.CloneI64 (fun _ => rfl) 0#i64 (Usize.ofNatCore (polys r.core) (by scalar_tac)))
  have lx : x.val.length = polys r.core := lx
  have zero (j) (hj : j < polys r.core) : Glaze.sq ((x.val.map ip)[j]!).toList = 0 := by
    rw [Glaze.Nonce.map_ip _ _ (lx ▸ hj), Glaze.Nonce.sq_range]
    exact sum_eq_zero fun i hi => by rw [ip_get! _ _ (mem_range.1 hi), hx j hj i (mem_range.1 hi)]; rfl
  have none : Glaze.sq (wideOf (Array.repeat 256#usize 0#i128)).toList = 0 := by
    rw [Glaze.Nonce.sq_range]
    refine sum_eq_zero fun i hi => ?_
    have hi := mem_range.1 hi
    rw [Glaze.Nonce.wide_val _ _ hi, Mldsa.repeat_get 256#usize _ _ hi]; rfl
  let T : glaze.key.Tested := ⟨⟨x, 1#i64⟩, Array.repeat 256#usize 0#i64, Array.repeat 256#usize 0#i128, Array.repeat 256#usize 0#i128, a, y, 0#u8, (0#i64, 0#i64), 0#usize⟩
  obtain ⟨s, e, -⟩ := spec_imp_exists (Fast.samplers_spec f.score T (by rw [hf.score.1.2.2.2.2.2.2.2.2.1, ← hf.check.1.2.2.2.2.2.2.2.2.1]; exact ev) (by
    rw [hf.score.1.1]; rw [hf.check.1.1] at fits
    refine ⟨(List.length_map ..).trans lx, by simp [restOf, T], ?_, fun v hv => ?_, fun j hj => ?_, ?_, ?_, ?_, .inr ⟨?_, by cases r.core.format <;> decide⟩⟩
    · simpa only [restOf, T, ap, Glaze.Nonce.fraction, List.getElem!_cons_zero, List.getElem!_cons_succ, a1, a2, b1, b2] using fits
    · simp only [restOf, T, ap, Glaze.Nonce.fraction, List.mem_cons, List.not_mem_nil, or_false, List.getElem!_cons_zero, List.getElem!_cons_succ] at hv
      rcases hv with rfl | rfl | rfl <;> dsimp only <;> omega
    · rw [show (restOf T).x = x.val.map ip from rfl, zero j hj]; exact ⟨by rw [zero_mul, zero_mul]; exact mul_nonneg (sq_nonneg _) (Int.natCast_nonneg _), sq_nonneg _⟩
    · exact (sum_eq_zero fun j hj => by rw [show (restOf T).x = x.val.map ip from rfl, zero j (mem_range.1 hj)]; simp).trans_le
        (div_nonneg (sq_nonneg _) (by norm_num))
    · rw [show (restOf T).inverse = wideOf _ from rfl, none]; simp
    · rw [show (restOf T).phi = wideOf _ from rfl, none]; simp
    · simpa only [restOf, T, Glaze.Nonce.fraction, c1, c2] using planes))
  exact ⟨s, e⟩
theorem rows_ne (a b : Vec Ints) : alloc.vec.partial_eq.PartialEqVec.ne (Array.Insts.CoreCmpPartialEqArray 256#usize core.cmp.PartialEqI64) a b =
    ok (decide (a ≠ b)) := by
  have one (x y : Ints) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqI64 x y = ok (decide (x ≠ y)) := by
    simp [core.array.equality.PartialEqArray.ne, Glaze.Dealer.i64s_eq]
  have key : ∀ u v : List Ints, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.array.equality.PartialEqArray.ne core.cmp.PartialEqI64 x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e, one] using this
        · simp [e, one, pure]
  have same : a = b ↔ a.val = b.val := ⟨fun e => e ▸ rfl, alloc.vec.Vec.ext _ _⟩
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · rw [key _ _ ‹_›]; simp [same]
  · have : ¬ a = b := fun e => ‹¬ _› (by rw [e])
    simp [this]
attribute [local irreducible] Glaze.Centred.decode InstalledAs CentreFits IsRow in
theorem groups : Groups := by
  intro _ p A u x hw hk hp
  have named (r file bd pd) (hr : IsRow r) (h : InstalledAs x r p A file bd pd) : RowAt x.form x.«name».val[0]!.val r := by
    unfold InstalledAs at h
    refine ⟨hr, ?_, h.2.2.1.symm⟩
    have := congrArg (·[0]!) h.2.2.2.1
    simp only [steeringName, le_one, List.singleton_append, List.cons_append, List.getElem!_cons_zero] at this
    rw [bytes, getElem!_pos _ _ (by simp), List.getElem_map, ← getElem!_pos x.«name».val 0 (by simp)] at this
    exact (congrArg Fin.val this).symm
  unfold keys.group
  step with read_spec x.«name» 0#usize (by simp) as ⟨n, en⟩
  have named' (r file bd pd) (hr : IsRow r) (h : InstalledAs x r p A file bd pd) : RowAt x.form n.val r := by rw [en]; exact named r file bd pd hr h
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (formed_at n x.form)
  obtain _ | r := o <;> simp only [eo, core.option.Option.ok_or, br_ok, br_err, pass_err, bind_tc_ok, array_ne, rows_ne]
  · exact (spec_ok _).2 ⟨fun _ q => (nomatch q), fun r file bd pd hr _ h => absurd ((ho r).2 (named' r file bd pd hr h)) (Option.some_ne_none r).symm⟩
  have hr := (ho r).1 rfl
  have one (r' file bd pd) (a : IsRow r') (h : InstalledAs x r' p A file bd pd) : r = r' := hr.unique (named' r' file bd pd a h)
  split <;> rename_i c1
  · exact (spec_ok _).2 ⟨fun _ q => (nomatch q), fun r file bd pd _ _ h => absurd (by unfold InstalledAs at h; exact h.1) (of_decide_eq_true c1)⟩
  split <;> rename_i c2
  · exact (spec_ok _).2 ⟨fun _ q => (nomatch q), fun r file bd pd _ _ h => absurd (by unfold InstalledAs at h; exact h.2.1) (of_decide_eq_true c2)⟩
  step with Steers.key_fits_spec r p as ⟨b, hb⟩
  split <;> rename_i c3
  swap
  · exact (spec_ok _).2 ⟨fun _ q => (nomatch q), fun r' file bd pd a k h => absurd (hb.2 (one r' file bd pd a h ▸ k)) c3⟩
  have plain : Plain r.form := hr.2.2 ▸ hp
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ CentreFits r (u.map (·.val))) ?_ fun b' hb' => ?_
  · cases u
    · exact centre_fits_spec hr.1 plain none
    · simpa only [keys.given_fits, Option.map_some, deref_val] using centre_fits_spec hr.1 plain (some (alloc.vec.Vec.deref _))
  split <;> rename_i c4
  swap
  · exact (spec_ok _).2 ⟨fun _ q => (nomatch q), fun r' file bd pd a _ h => by rw [← one r' file bd pd a h, if_neg (mt hb'.2 c4)]⟩
  step with (rowsHold.2.1 r hr.1).1 as ⟨f, hf⟩
  step with key_name_spec p hk as ⟨g, eg⟩
  obtain ⟨s, es⟩ := samplers_any hr.1 hf
  rw [es, bind_tc_ok, boxed_eq, bind_tc_ok, spec_ok]
  refine ⟨?_, fun r' file bd pd a _ h => ?_⟩
  · rintro _ ⟨rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, by simpa using c1, by simpa using c2, ?_, hb.1 c3, hb'.1 c4⟩
    rw [en] at hr; exact hr
  · obtain rfl := one r' file bd pd a h
    rw [if_pos (hb'.1 c4)]
    exact ⟨_, rfl, rfl, fun _ => ⟨⟨hr.1, plain⟩, hf, ⟨hk, hb.1 c3⟩, eg, by unfold InstalledAs at h; exact h.2.2.2.2.2, es, hb'.1 c4⟩⟩

end Refine.GlazeJoined.Held
