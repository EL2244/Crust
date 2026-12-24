import Refine.GlazeLevers.Proof.Session.Sums
import Refine.GlazeLevers.Proof.Session.Read
/-! # The reply to Upload -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding degree_val Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec admits_inside turn_gate stopped went ended upload uploaded toward_spec
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite modQ onQ Bigs spanned Wide.Laws Packed.Laws Beside.Laws Load.Laws Tags.Laws Tags.Joins Inner.Laws Inner.Columns)
open GlazeSamples.Session (committed context packed holds_map short_of serves_of within_self own_rank error_spec tossed_val)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)
set_option linter.unusedSectionVars false
open MoulinUnaided.Wire (Came unpack)
open GlazeSamples.Session (Opened)
theorem parts_length (σ : Sess) (k) : (GlazeSamples.Inner.places (σ.parts k)).length = σ.plan.rows + σ.plan.handed := by simp [GlazeSamples.Inner.places, Sess.parts]
theorem parts_small {σ : Sess} (h : σ.plan.groups ≤ 64) {k} (hk : k ≤ 32) : GlazeSamples.Inner.Small (σ.parts k) := by
  have : k * σ.plan.handed ≤ 32 * 648 := Nat.mul_le_mul hk (by unfold Plan.handed; omega)
  have : σ.plan.handed ≤ 648 := by unfold Plan.handed; omega
  have := sess_small σ
  refine ⟨by simp [Sess.parts], by rw [parts_length]; omega, ?_⟩
  simp only [Sess.parts, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; omega
theorem label_fields (s : session.Session) (L : glaze_lasting_samples.store.Loaded) (j : Usize) {σ : Sess} {l} (hs : bytes s.sid.val = σ.sid) (hl : IsLoaded L l) :
    s.label L j ⦃ x => GlazeSamples.Vector.fields x = σ.label l j.val ⦄ := by
  simp [session.Session.label, GlazeSamples.Vector.fields, Sess.label, hs, hl.store.strings.2.2.1]
theorem macs_spec [Tags.Joins] {t n f} (h : GlazeSamples.Tags.IsTable IsZ t n f) (hn : n ≤ 2 ^ 20) : session.Macs.new t ⦃ m => MacsIs n m (.of n f) ⦄ := by
  unfold session.Macs.new
  refine spec_bind (Tags.Joins.join_q hn h) fun r hr => (spec_ok _).2 ⟨.some h, AreZ.of_fun hr.1 fun i hi => ?_⟩
  rw [getElem!_pos r.val i (hr.1 ▸ hi)]; exact hr.2 i _
variable [X : glaze_lasting_levers.Ext] [Wide.Laws] [Packed.Laws] {s : session.Session} {σ : Sess}
theorem opened_spec (a m : Slice U8) (rows h : Usize) (hr : rows.val ≤ 99) (hh : h.val ≤ 648) (lm : (148 * h.val + 7) / 8 ≤ m.val.length ∧ m.val.length < 2 ^ 32) :
    session.opened a m rows h ⦃ r => Option.Rel (Opened (rows.val + h.val)) r (opened rows.val h.val (bytes a.val) (bytes m.val)) ⦄ := by
  have := Wide.Laws.onQ; have := big_size
  have none {α β : Type} (x : Option Never) : core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual (α × β) none = ok none := by
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  unfold session.opened opened
  refine spec_bind (Packed.Laws.size modQ onQ IsZ h (by omega)) fun c hc => spec_bind (Packed.Laws.unpack modQ onQ IsZ a _ (by omega)) fun o ho => ?_
  have hc : c.val = (148 * h.val + 7) / 8 := hc
  rw [show onQ.bits = 148 from rfl] at ho
  generalize e1 : GlazeSamples.Packed.readSamples 148 rows.val _ = U at ho ⊢
  cases ho with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  | some h1 =>
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step as ⟨u, hu, _⟩
  refine spec_bind (Packed.Laws.unpack modQ onQ IsZ u h (by omega)) fun o ho => ?_
  rw [show onQ.bits = 148 from rfl, hu, slice_bytes, hc, List.drop_zero, Nat.sub_zero] at ho
  generalize e2 : GlazeSamples.Packed.readSamples 148 h.val _ = U at ho ⊢
  cases ho with
  | none => simp [none]
  | @some x2 y2 h2 =>
  rename_i x1 y1 _
  have p1 := GlazeSamples.Packed.Own.packed_read _ _ _ _ e1; have p2 := GlazeSamples.Packed.Own.packed_read _ _ _ _ e2
  have l1 : x1.val.length = rows.val := by simpa [p1.2.1] using congrArg List.length h1
  have l2 : x2.val.length = h.val := by simpa [p2.2.1] using congrArg List.length h2
  simp only [bind_tc_ok, alloc.vec.Vec.append, dif_pos (show (x1.val ++ x2.val).length ≤ Usize.max by simp; omega), Std.uncurry_apply_pair]
  step as ⟨t, ht, _⟩; step as ⟨n, hn⟩
  refine spec_bind (Packed.Laws.read t n (by simp [ht]; omega) (by omega)) fun o ho => ?_
  rw [ht, hn, show bytes (m.val.drop c.val) = (bytes m.val).drop ((148 * h.val + 7) / 8) by rw [hc]; simp [bytes, List.map_drop]] at ho
  cases o with
  | none => simp [none, ← ho]
  | some k =>
    have := GlazeSamples.Packed.Unary.read_some ho.symm
    simp only [← ho, bind_tc_ok, spec_ok, Option.map_some]
    refine .some ⟨?_, rfl, by simp [p1.2.1, p2.2.1], List.forall_mem_append.2 ⟨p1.2.2, p2.2.2⟩, this.1⟩
    simp only [GlazeSamples.Packed.Hold, Bigs, alloc.vec.Vec.from_val, List.map_append] at h1 h2 ⊢; rw [h1, h2]
omit [Wide.Laws] [Packed.Laws] in
theorem entry_at (w : Words64) {Y y n} {i m : ℕ} (hy : Came Y y n i [GlazeLasting.Plan.field .listed (.bytes m)]) (i' j : Usize) (hi : i'.val = i) (hj : j.val < n) :
    moulin_mpc.channel.Landed.entry Y i' j ⦃ x => bytes x.val = y.entry i j.val ∧ x.val.length ≤ m ⦄ := by
  obtain ⟨e, fit⟩ := hy.fits 0 _ rfl
  rw [Nat.add_zero] at e fit
  refine spec_mono (MoulinUnaided.Wire.entry_spec (wide_of w) hy.landed (f := GlazeLasting.Plan.field .listed (.bytes m)) (hi ▸ e) trivial (hi ▸ fit.1) (by simpa [GlazeLasting.Plan.field, MoulinUnaided.Wire.Parties.places, hy.signers] using hj))
    fun x hx => ⟨hi ▸ hx, ?_⟩
  rw [← bytes_length, hx, hi, MoulinUnaided.Wire.Landed.entry, e]
  dsimp only
  rw [MoulinUnaided.Wire.cut_getD, List.length_take]
  refine (min_le_left ..).trans ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  generalize (y.parties.places (GlazeLasting.Plan.field .listed (.bytes m)).src)[List.idxOf j.val (y.parties.places (GlazeLasting.Plan.field .listed (.bytes m)).src)]? = z
  cases z <;> simp [GlazeLasting.Plan.field, MoulinUnaided.Wire.Field.entryOf, MoulinUnaided.Wire.len, MoulinUnaided.Wire.Form.len, MoulinUnaided.Wire.Form.bytes]; omega
theorem received_spec (w : Words64) [Class.Laws] [Streams.Laws] [Beside.Laws] (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan) (fp : σ.plan.groups ≤ 64)
    (dg : Std.Array U8 64#usize) {Y y} {i : ℕ} (hy : Came Y y σ.size i (σ.plan.fields .listed)) (i' : Usize) (hi : i'.val = i) (b : Slice U8)
    (lb : b.length < 2 ^ 32) : s.received dg Y i' b ⦃ r => Alike (fun v m => List.Forall₂ (Opened (σ.plan.rows + σ.plan.handed)) v.val m ∧ m.length = σ.others.length) r
      (received σ (bytes dg.val) y i (bytes b.val)) ⦄ := by
  have := big_size; have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have few : σ.size ≤ 32 := hp.2.2.2.1; have cn := others_count pl
  have := Wide.Laws.onQ; have := tag_val; have lb : b.val.length < 2 ^ 32 := lb
  have hh : σ.plan.handed ≤ 648 := by unfold Plan.handed; omega
  unfold session.Session.received received
  refine spec_bind (others_spec hp) fun o ho => spec_bind (handed_spec s.plan (by rw [← hq] at fp; exact fp)) fun h eh => spec_bind (rows_spec s.plan) fun rw' er => ?_
  rw [hq] at eh er
  have small := sess_small σ
  have lo := Session.nats_length ho
  have ll : o.len.val = σ.others.length := by simpa using lo
  refine spec_bind (Beside.Laws.spans b _ (by simp; omega)) fun r ⟨hr, inside⟩ => ?_
  rw [ll] at hr inside; rw [← hr]
  cases r with
  | none => simp [core.option.Option.ok_or, branch_err, residual_err, Alike, throw, throwThe, MonadExceptOf.throw]
  | some v =>
  obtain ⟨lv, inside⟩ := inside v rfl
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some]
  generalize hM : v.val.map (spanned (bytes b.val)) = M
  have at' (k) (hk : k < v.val.length) : M[k]! = spanned (bytes b.val) v.val[k] ∧ M[k]!.length = v.val[k].2.val - v.val[k].1.val ∧
      v.val[k].1.val ≤ v.val[k].2.val ∧ v.val[k].2.val ≤ b.val.length := by
    have := inside _ (List.getElem_mem hk)
    rw [← get_of_map hM hk]; exact ⟨rfl, by simp [spanned]; omega, this⟩
  have lM : M.length = σ.others.length := by rw [← hM, List.length_map, lv]
  refine spec_bind (Packed.Laws.size modQ onQ IsZ h (by omega)) fun c hc => ?_
  have hc : c.val = (148 * σ.plan.handed + 7) / 8 := eh ▸ hc
  unfold session.Session.received_loop0
  refine spec_bind (all_loop _ (fun k => (148 * σ.plan.handed + 7) / 8 + 32 ≤ M[k]!.length) _ _ _ (by simp) ?_ ?_) fun g hg => ?_
  · intro k it it' x _ hk e
    have q := at' k.val (by omega)
    simp only [session.Session.received_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a1, a2, e1⟩; step as ⟨a3, a4, e2⟩
    rw [← e1] at q; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e2.trans e1.symm)
    dsimp only at q
    step as ⟨d, hd⟩; step as ⟨t, ht⟩
    exact ⟨_, rfl, by simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]; exact and_congr_right fun _ => by omega⟩
  · intro it it' x e
    simp only [session.Session.received_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  have long : g = true ↔ ∀ x ∈ M, (148 * σ.plan.handed + 7) / 8 + 32 ≤ x.length := by
    rw [hg, ll, List.forall_mem_iff_forall_getElem]
    exact ⟨fun a k hk => by have := a.2 k (by simp) (by omega); rwa [getElem!_pos M k hk] at this, fun a => ⟨rfl, fun k _ hk => by rw [getElem!_pos M k (by omega)]; exact a k _⟩⟩
  rw [check_eq]
  cases g
  · rw [need_neg (by simpa using long)]; simp [branch_err, residual_err, Alike, Bind.bind, Except.bind]
  have long := long.1 rfl
  rw [need_pos long]
  simp only [if_true, bind_tc_ok, branch_ok]
  unfold session.Session.received_loop1
  refine spec_bind (all_loop _ (fun k => (σ.pairs.handed σ.others[k]! 1 (context (bytes dg.val) (y.entry i σ.others[k]!)) M[k]!).isSome) _ _ _ (by simp) ?_ ?_) fun g hg => ?_
  · intro k it it' x _ hk e
    have q := at' k.val (by omega); have oa := others_at (σ := σ) (k := k.val) (by omega)
    simp only [session.Session.received_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, hj⟩
    have ej : j.val = σ.others[k.val]! := hj ▸ nats_get ho _
    refine spec_bind (entry_at w hy i' j hi (ej ▸ oa.1)) fun u ⟨hu, lu⟩ => spec_bind (context_spec dg u (by simp; omega)) fun cx hcx => ?_
    step as ⟨j', hj'⟩
    obtain rfl : j' = j := hj'.trans hj.symm
    step as ⟨a1, a2, e1⟩; step as ⟨a3, a4, e2⟩
    rw [← e1] at q; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e2.trans e1.symm)
    dsimp only at q
    step as ⟨t, ht, lt⟩
    refine spec_bind (tagged_spec (s := s) hp j' _ cx t (ej ▸ oa.1) (by simp at lt; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hz, hcx, hu, ej, q.1, ht, slice_bytes, show session.UPLOAD.val = 1 by simp [session.UPLOAD]]; simp [spanned]
  · intro it it' x e
    simp only [session.Session.received_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  rw [check_eq]
  cases g
  · rw [need_neg fun all => by simpa using hg.2 ⟨rfl, fun k _ hk => all k (by omega)⟩]; simp [branch_err, residual_err, Alike, Bind.bind, Except.bind]
  rw [need_pos fun k hk => (hg.1 rfl).2 k (by simp) (by omega)]
  simp only [if_true, bind_tc_ok, branch_ok]
  let P (k : ℕ) := opened σ.plan.rows σ.plan.handed (y.entry i σ.others[k]!) (M[k]!.take (M[k]!.length - 32))
  unfold session.Session.received_loop2
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec I192 × glaze_lasting_samples.samples.Counters) × Bool) => r.1.val.length ≤ k ∧
      Option.Rel (fun v m => List.Forall₂ (Opened (σ.plan.rows + σ.plan.handed)) v m ∧ m.length = k) (if r.2 then some r.1.val else none) ((List.range k).mapM P))
    (fun r => Option.Rel (fun v m => List.Forall₂ (Opened (σ.plan.rows + σ.plan.handed)) v m ∧ m.length = σ.others.length) (if r.2 then some r.1.val else none)
      ((List.range σ.others.length).mapM P)) _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) ?_
  · rintro k it it' ⟨out, ok⟩ hk e ⟨g0, g1⟩
    have q := at' k.val (by omega); have oa := others_at (σ := σ) (k := k.val) (by omega)
    have lg := long M[k.val]! (by rw [getElem!_pos M _ (by omega)]; exact List.getElem_mem _)
    dsimp only at g0 g1
    simp only [session.Session.received_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, hj⟩
    have ej : j.val = σ.others[k.val]! := hj ▸ nats_get ho _
    refine spec_bind (entry_at w hy i' j hi (ej ▸ oa.1)) fun u ⟨hu, lu⟩ => ?_
    step as ⟨a1, a2, e1⟩; step as ⟨a3, a4, e2⟩
    rw [← e1] at q; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e2.trans e1.symm)
    dsimp only at q
    step as ⟨d, hd⟩; step as ⟨t, ht, lt⟩
    refine spec_bind (opened_spec u t rw' h (by omega) (by omega) (by simp at lt; omega)) fun r hr => ?_
    have : bytes t.val = M[k.val]!.take (M[k.val]!.length - 32) := by
      rw [q.2.1, q.1, ht, slice_bytes, spanned, List.take_take]; congr 1; dsimp only; omega
    rw [hu, ej, this, eh, er] at hr
    rw [Store.mapM_succ]
    change Option.Rel _ r (P k.val) at hr
    generalize P k.val = U at hr ⊢
    generalize (List.range k.val).mapM P = Z at g1 ⊢
    cases hr with
    | none => exact (spec_ok _).2 ⟨_, rfl, g0.trans (Nat.le_succ _), by cases Z <;> simp⟩
    | some hv =>
      refine spec_bind (push_val _ _ (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, by simp [hz]; omega, ?_⟩
      cases ok <;> cases g1
      · exact .none
      · next g1 => exact .some ⟨hz ▸ List.rel_append g1.1 (.cons hv .nil), by simp [g1.2]⟩
  · rintro it it' ⟨out, ok⟩ e g
    simp only [session.Session.received_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ll ▸ g.2⟩
  rintro ⟨out, ok⟩ g
  simp only [Std.uncurry_apply_pair, check_eq]
  show _ ⦃ r => Alike _ r (match (List.range σ.others.length).mapM P with | some all => pure all | _ => throw error.Abort.Form) ⦄
  generalize (List.range σ.others.length).mapM P = Z at g ⊢
  cases ok <;> cases g
  · simp [branch_err, residual_err, Alike, throw, throwThe, MonadExceptOf.throw]
  · next g => simpa [branch_ok, Alike, pure, Except.pure] using g

theorem uploaded_law (w : Words64) [Class.Laws] [Ring.Laws] [Arith.Laws] [Streams.Laws] [Beside.Laws] [Load.Laws] [Tags.Laws modQ onQ IsZ] [Tags.Joins] [Inner.Laws] [Inner.Columns] {L l}
    (dg : Std.Array U8 64#usize) {Y y} (i : Usize) (u v b : Slice U8) (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l)
    (hy : Came Y y σ.size i.val (σ.plan.fields .listed)) (lb : b.length < 2 ^ 32) :
    Runs (s.uploaded L dg Y i u v b) (uploaded σ l (bytes dg.val) y i.val (bytes u.val) (bytes v.val) (bytes b.val)).run fun r => Goes σ 2 (fun _ _ => True) r.1 r.2 := by
  have f := h.fine; have sz := f.size; have fp := f.plan.2.2.2.1
  have := big_size; have small := sess_small σ; have q := Session.PairsIs.at h.pairs
  have pl : σ.pairs.place < σ.size := h.pairs.2.2.2.2.1; have cn := others_count pl
  have hh : σ.plan.handed ≤ 648 := by unfold Plan.handed; omega
  unfold session.Session.uploaded uploaded
  refine turn_gate h.numbers.2.1 1#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 1 := st
  refine gate (spec_mono (admitted_spec (s := ended s) h.pairs h.numbers.1 hl) fun _ => alike_of) (fun e _ => by simp [residual_err, stopped h.plan, ended]) fun _ _ adm _ => ?_
  obtain ⟨same, inside⟩ := admits_inside adm
  have own := on same.symm
  have hk := f.keys; rw [if_pos (by omega)] at hk
  have ph := f.phase (by omega)
  refine Runs.step (spec_mono (take_sums_spec w (s := ended s) h.pairs h.plan f st h.residues.2.1 h.integers.1 u v) ?_)
  rintro ⟨r, s1⟩ hr
  cases et : takeSums σ (bytes u.val) (bytes v.val) with
  | error e => rw [et] at hr; cases hr; rw [go_err]; exact Runs.some (by simp [branch_err, residual_err, stopped h.plan, ended])
  | ok τ =>
  rw [et] at hr
  obtain ⟨rest, ct, phs, sl, P, S, C, R, e1, rfl, g1, g2, g3, g4, l1, l2, l3, l4, l5⟩ := hr
  cases e1
  simp only [go_ok, Std.uncurry_apply_pair, branch_ok, bind_tc_ok, ended]
  refine Runs.step (spec_mono (handed_spec s.plan (by rw [← h.plan] at fp; exact fp)) fun hd ehd => Runs.step (spec_mono (rows_spec s.plan) fun rw' er => ?_))
  rw [h.plan] at ehd er
  refine gate (received_spec (s := { s with stage := session.ENDED, rest := rest, ct := ct, phase := phs, slots := sl }) w h.pairs h.plan fp dg hy i rfl b lb)
    (fun e _ => by simp [residual_err, stopped h.plan]) fun msgs m _ ⟨hm, lm⟩ => Runs.step (spec_mono (others_spec (σ := σ) h.pairs) fun o ho => ?_)
  have lo := Session.nats_length ho; have lmsg := hm.length_eq
  rw [go_opt, show σ.others.zip m = (List.range' 0 σ.others.length).map fun k => (σ.others[k]!, m[k]!) from
    List.ext_getElem (by simp [lm]) fun k a _ => by simp at a; simp [a], List.mapM_map]
  unfold session.Session.uploaded_loop
  refine Runs.bind (Q := fun (r : glaze_lasting.pairs.Pairs × alloc.vec.Vec session.Macs) K => r.1 = s.pairs ∧ List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) r.2.val K ∧
      K.length = σ.others.length ∧ ∀ x ∈ K, x.joined.length = σ.plan.rows + σ.plan.handed ∧ x.columns.isSome)
    (GlazeJoined.Pooled.Sn.runs_each _ _ (fun (v : alloc.vec.Vec session.Macs) K => List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) v.val K ∧
      ∀ x ∈ K, x.joined.length = σ.plan.rows + σ.plan.handed ∧ x.columns.isSome) _ 0#usize _ _ (by simp [lo]) _ ⟨by simpa [hk.1] using h.macs.2, nofun⟩ ?_ ?_) ?_
  · rintro k it it' v K ek lt e ⟨q1, q2⟩
    have ek : k.val = K.length := by simpa using ek
    have lv := q1.length_eq; have oa := others_at (σ := σ) (k := k.val) (by omega); unfold Sess.size at oa pl sz
    simp only [session.Session.uploaded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift, secret_deref]
    refine Runs.step ?_; step as ⟨p, hp⟩
    have ep : p.val = σ.others[k.val]! := hp ▸ nats_get ho _
    refine Runs.step ?_; step as ⟨j, hj⟩
    have ej : j.val = σ.pairs.set[σ.others[k.val]!]! := by rw [hj, Session.PairsIs.get h.pairs, ep]
    refine Runs.step (spec_mono (Load.Laws.form hl) ?_)
    rintro _ rfl
    refine Runs.step (spec_mono own_rank fun rk hrk => Runs.step ?_)
    step as ⟨p', hp'⟩
    obtain rfl : p' = p := hp'.trans hp.symm
    have c : (UScalar.cast_fromBool .Usize (decide (s.pairs.place > p'))).val = if p'.val < σ.pairs.place then 1 else 0 := by
      rw [← q.2.1]; by_cases c : s.pairs.place > p'
      · rw [decide_eq_true c, if_pos (show p'.val < s.pairs.place.val from c)]; simp
      · rw [decide_eq_false c, if_neg (show ¬ p'.val < s.pairs.place.val from c)]; simp
    refine Runs.step ?_; step as ⟨r, hr⟩
    · rw [c]; split <;> omega
    generalize hR : (if σ.others[k.val]! < σ.pairs.place then σ.pairs.place - 1 else σ.pairs.place) = rank
    have hr : r.val = rank ∧ rank ≤ 32 := by rw [hr, c, ← hR, ← ep, q.2.1]; split <;> omega
    have : hd.val * r.val = rank * σ.plan.handed ∧ rank * σ.plan.handed ≤ 32 * 648 := ⟨by rw [ehd, hr.1, Nat.mul_comm], Nat.mul_le_mul hr.2 (by omega)⟩
    refine Runs.step ?_; step as ⟨t, ht⟩
    refine Runs.step ?_; step as ⟨sl, hsl⟩
    refine Runs.step (spec_mono (label_fields _ L j (σ := σ) h.names.1 hl) fun label hlab => ?_)
    refine Runs.step (spec_mono (toward_part hl h.pairs inside own oa.1 oa.2 j ej) fun ⟨_, on⟩ ⟨_, hon, _, dgs, kok⟩ => ?_)
    simp only [Std.uncurry_apply_pair]
    generalize hP : Array.to_slice (Array.make 2#usize [(⟨0#usize, rw'⟩ : glaze_lasting_samples.inner.Part), ⟨sl, hd⟩]) = ps
    have eP : GlazeSamples.Inner.spans ps.val = σ.parts rank := by rw [← hP]; simp [GlazeSamples.Inner.spans, Sess.parts, er, ehd]; omega
    have sm := parts_small fp hr.2
    have un := Inner.Laws.several label rk ps (by omega) (by omega) (by rw [← hP]; simp) (eP ▸ sm)
    rw [hlab, hrk, eP, ej] at un
    simp only [Function.comp_def, hR]
    refine Runs.bind un fun pub V _ hV => Runs.some ?_
    step as ⟨x1, x2, e1⟩; step as ⟨x3, x4, e2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e2.trans e1.symm)
    have mz : Opened _ (x3, x4) m[k.val]! := e1 ▸ forall₂_at hm _
    have ky := Inner.Columns.keys modQ onQ IsZ (sm := fun v => (m[k.val]!.1[v]! : ℕ)) on.digits.deref on.long.deref ps x3.deref x4 hV (by rw [eP]; exact within_self sm)
      (short_of (by simpa using hon.2.1) (m := 20) kok.1 (by norm_num) kok.2.1)
      ⟨dgs.1 ▸ holds_map (by simpa using hon.1), fun c hc => by
        have := dgs.2 (l.partner j.val).digits[c]! (by rw [getElem!_pos _ c (by omega)]; exact List.getElem_mem _); rw [abs_le]; omega⟩
    rw [eP, parts_length] at ky
    have lx : x3.val.length = σ.plan.rows + σ.plan.handed := by rw [← mz.2.2.1, ← List.length_map (f := big), show x3.val.map big = _ from mz.1, List.length_map]
    refine spec_bind (ky ⟨by simpa using lx, fun v hv => ?_⟩ (fun v hv => ⟨by positivity, ?_⟩)
      (by rw [← mz.2.2.2.2, ← mz.2.1]; simp [nats])) fun tb htb => spec_bind (macs_spec htb (by omega)) fun mc hmc => spec_bind (push_val _ _ (by clear * - lv lt cn sz; have := usize_big; unfold Sess.size at cn; omega)) fun v' hv' =>
      (spec_ok _).2 ⟨_, rfl, ?_, List.forall_mem_append.2 ⟨q2, by simp [Macs.of]⟩⟩
    · have hv : v < x3.val.length := by simpa using hv
      have := get_of_map mz.1 (i := v) hv
      rw [getElem!_pos (List.map _ _) v (by rw [List.length_map, mz.2.2.1]; omega), List.getElem_map, ← getElem!_pos m[k.val]!.1 v (by rw [mz.2.2.1]; omega)] at this
      simpa only [deref_val] using this
    · exact_mod_cast mz.2.2.2.1 _ (by rw [getElem!_pos _ v (by rw [mz.2.2.1]; exact hv)]; exact List.getElem_mem _)
    · rw [hv', ← ej, ← mz.2.1]; exact List.rel_append q1 (.cons hmc .nil)
  · rintro it it' v K e lt ⟨q1, q2⟩
    simp only [session.Session.uploaded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, q1, lt, q2⟩
  rintro ⟨_, keys⟩ K _ ⟨rfl, q1, lK, q2⟩
  have hz := f.z; rw [if_pos (by omega)] at hz
  refine Runs.some ((spec_ok _).2 (went trivial
    { h with
      numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, macs := ⟨h.macs.1, q1⟩, integers := ⟨g3, h.integers.2⟩, slots := ⟨g4, h.slots.2⟩
      residues := ⟨h.residues.1, h.residues.2.1, g1, g2, h.residues.2.2.2.2⟩
      fine := { f with
        lasting := ⟨f.lasting.1, f.lasting.2.1, l3, f.lasting.2.2.2⟩
        tags := by simpa [st, Sess.size] using f.tags
        keys := by simpa [l1, lK] using ⟨cn, q2⟩
        phase := fun _ => ⟨l4, by simpa using l5, fun _ => l2⟩
        z := by simpa using hz
        verdict := fun _ => f.verdict (by omega), products := nofun, cleared := nofun } } ⟨rfl, rfl, rfl, rfl, fun z => absurd rfl z, rfl⟩))

end Refine.GlazeLevers.Session
