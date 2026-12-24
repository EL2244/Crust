import Refine.RimeOpen.Proof.JudgeRecord
/-! # judge.rs: the audits and the tests on a Reveal value -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open Sess
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}

/-- A call leaves these fields as well. -/
def Stays (c c' : judge.Record) : Prop := Still c c' ∧ c'.cm = c.cm ∧ c'.list = c.list
section
omit X
theorem list_slot (l : Digests ℓ) (k : Index ℓ) : ((listBytes l).drop (128 * k.val)).take 128 = (l k).1.bytes ++ (l k).2.bytes := by
  have f (a b : Dig) : B.bytes (fix 128 (a.bytes ++ b.bytes)) = a.bytes ++ b.bytes :=
    bytes_fix_self _ (by simp only [List.length_append, length_B])
  have e : listBytes l = (List.finRange (ℓ.K + 4)).flatMap fun k => B.bytes (fix 128 ((l k).1.bytes ++ (l k).2.bytes)) := by
    simp only [f, listBytes, List.ofFn_eq_map, List.flatMap_map]
  rw [e, row_slot _ _ (j := k) (by simp), f]
theorem list_first (l : Digests ℓ) (k : Index ℓ) : ((listBytes l).drop (128 * k.val)).take 64 = (l k).1.bytes := by
  rw [← List.take_left' (l₂ := (l k).2.bytes) (length_B (l k).1), ← list_slot, List.take_take]; rfl
theorem polys_eq (a b : Slice Poly) : core.slice.cmp.PartialEqSlice.eq (rime.Array.Insts.CoreCmpPartialEqArray 256#usize core.cmp.PartialEqI32) a b
    ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  refine spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a b fun u v => ?_) fun r hr => hr.trans (Slice.eq_iff a b)
  obtain ⟨r, e, hr⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqI32 u.to_slice v.to_slice fun _ _ => by simp)
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqI32 u v = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  have i : r = true ↔ u = v := by
    rw [hr, Slice.eq_iff]; exact ⟨fun e => Std.Array.ext _ _ (by simpa using e), fun e => by rw [e]⟩
  simp only [core.array.equality.PartialEqArray.ne, e', bind_tc_ok, spec_ok, ← i]
  cases r <;> simp
theorem polys_ext {u v : List Poly} {n : ℕ} (hu : u.length = n) (hv : v.length = n) (e : ∀ i < 256 * n, coef u i = coef v i) : u = v := by
  refine List.ext_getElem (hu.trans hv.symm) fun m h1 h2 => Std.Array.ext _ _ (List.ext_getElem (by simp) fun k k1 k2 => ?_)
  have k3 : k < 256 := by simpa using k1
  have := e (256 * m + k) (by omega)
  rw [coef, coef, show (256 * m + k) / 256 = m by omega, show (256 * m + k) % 256 = k by omega, getElem!_pos u m h1, getElem!_pos v m h2,
    co1, co1, getElem!_pos _ k k1, getElem!_pos _ k k2] at this
  exact IScalar.eq_of_val_eq this
theorem coef_part (v : List Poly) (k i : ℕ) (hi : i < 6 * 256) : coef ((v.drop (6 * k)).take 6) i = coef v (1536 * k + i) := by
  rw [coef, coef, show (1536 * k + i) / 256 = 6 * k + i / 256 by omega, show (1536 * k + i) % 256 = i % 256 by omega]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i / 256 < 6 by omega), List.getElem?_drop]
theorem whole {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () ⦃ s => s.val = v.val ⦄ :=
  (spec_ok _).2 rfl
theorem val_sub_wrap {n : ℕ} (a b : ZMod (2 ^ n)) : ((a.val : ℤ) + -1 * b.val) % 2 ^ n = ((a - b).val : ℤ) := by
  have := ZMod.val_intCast (n := 2 ^ n) ((a.val : ℤ) + -1 * b.val)
  push_cast at this
  rw [← this, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; congr 2; ring
theorem wrap_eq {t : ℕ} (ht : 10 ≤ bits t) (a : High) (w : Wrap t) : a.wrap = w ↔ ∀ i, (a i).val = (w i).val := by
  have lt (i) : (a i).val < 2 ^ bits t := (a i).isLt.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) ht)
  refine ⟨fun e i => by rw [← e, High.wrap, ZMod.val_natCast, Nat.mod_eq_of_lt (lt i)], fun e => funext fun i => ?_⟩
  rw [High.wrap, e, ZMod.natCast_zmod_val]
end

variable (hX : Computes φ O) (h : Keyed O y g) {c : judge.Record} {j : Fin ℓ.n} {S : SignerSet (G φ κ)} {s : U16} {tau : Dig} {list : Digests ℓ}
  {w : Index ℓ → Wrap ℓ.t} (hl : IsParty c.l j) (hj : j ∈ S.1) (hS : IsSet s S.1) (htk : dig c.tk = tau)
  (hlist : bytes c.list.val = listBytes list)
include hX h hl hj hS htk hlist
theorem audit_spec (hw : Highs c.highs.val w) (m : Usize) {k : Index ℓ} (hm : m.val = k.val) (ns : Slice U8) {x : Seed} (hx : bytes ns.val = x.bytes) :
    judge.Record.audit c y s m ns ⦃ r => r = true ↔ AuditOk O g j S tau list w k x ⦄ := by
  obtain ⟨-, -, -, -, hK, -, -, b1, b2⟩ := line_sizes ℓ h.row.mem
  have big := usize_big
  have lt := k.isLt
  have ll : c.list.val.length = 128 * (ℓ.K + 4) := (of_bytes hlist).trans (digests_length _)
  obtain ⟨w1, w2⟩ := highs_iff.1 hw
  unfold judge.Record.audit
  refine spec_bind (nonce_seed_spec hX h hl m hm ns hx) fun op ho => spec_bind (at_open h.row S.2 hS hl hj) fun i hi => ?_
  refine spec_bind (nonce_spec hX h hi m hm op ho c.tk) ?_
  rintro ⟨yy, drawn⟩ ⟨hd, hy⟩
  dsimp only at hd hy
  rw [htk] at hd hy
  refine spec_bind (put_highs_open h yy hy _ (by simp; omega)) ?_
  rintro high ⟨v, e1, e2, e3⟩
  refine spec_bind (head_spec op 64#usize (by decide)) fun s1 h1 => ?_
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨s2, h2, _⟩
  have e4 : s1.val = s2.val ↔ (hs O (.ns g.gid j k x)).1 = (list k).1 := by
    rw [← Rust.bytes_inj, h1, h2, List.slice, bytes_take, bytes_take, bytes_drop, ho, hlist, hi3, hi2, hi1, hm, Nat.add_sub_cancel_left,
      list_first, nsBytes, List.append_assoc, show (64#usize).val = 64 from rfl, List.take_left' (length_B _), inj_B]
  rw [slice_eq, bind_tc_ok, AuditOk, ← e4]
  refine spec_ite (fun c1 => spec_ite (fun c2 => ?_) fun c2 => (spec_ok _).2 ?_) fun c1 => (spec_ok _).2 ?_
  · have k6 := h.row.level.k
    refine spec_bind (whole _) fun s3 h3 => ?_
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    rw [k6] at hi4 hi6
    step as ⟨s4, h4, _⟩
    refine spec_mono (polys_eq s3 s4) fun r hr => ?_
    obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 (hd ▸ c2)
    rw [hN] at e3 ⊢
    have e5 : s4.val = (c.highs.val.drop (6 * k.val)).take 6 := by
      rw [h4, List.slice, hi6, hi5, hi4, hm, show 6 * (k.val + 1) - 6 * k.val = 6 by omega]
    have e6 : s3.val = v := by rw [h3]; simpa using e1
    simp only [hr, of_decide_eq_true c1, true_and, Option.mem_def, Option.some.injEq, exists_eq_left', wrap_eq (by omega : 10 ≤ bits ℓ.t), e5, e6]
    refine ⟨fun e i => ?_, fun e => polys_ext e2 (by simp; omega) fun i hi => ?_⟩
    · have := e3 i
      rw [e, coef_part _ _ _ i.isLt, w2] at this
      exact_mod_cast this.symm
    · rw [coef_part _ _ _ (by omega), w2 k ⟨i, by omega⟩, ← e, ← Option.getD_some (a := N) (b := 0)]
      exact e3 ⟨i, by omega⟩
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨-, N, hN, _⟩
    exact c2 (hd.trans (by rw [hN]; rfl))
  · simp only [Bool.false_eq_true, false_iff]
    exact fun a => c1 (decide_eq_true a.1)
theorem audits_spec (hw : Highs c.highs.val w) (live : Slice Usize) {pick : Key} (hlive : AreLive live.val ℓ.K pick) (seeds : Slice U8)
    {ns : List Seed} (hn : ns.length = 4) (hx : bytes seeds.val = ns.flatMap B.bytes) :
    judge.Record.audits c y s live seeds ⦃ r => r = true ↔ ∀ p ∈ (audited ℓ.K pick).zip ns, AuditOk O g j S tau list w p.1 p.2 ⦄ := by
  obtain ⟨-, -, -, -, hK, -⟩ := line_sizes ℓ h.row.mem
  have four : audit.AUDITS.val = 4 := by unfold audit.AUDITS; rfl
  have ls : seeds.val.length = 192 := by rw [of_bytes hx, flatMap_bytes_length, hn]
  unfold judge.Record.audits judge.Record.audits_loop
  refine spec_bind (nonces_spec h) fun n hn' => spec_bind (audited_spec n hn' hK live hlive) fun au ⟨a1, a2⟩ => ?_
  have la : (audited ℓ.K pick).length = 4 := by simpa [a2] using (congrArg List.length a1).symm
  refine spec_mono (all_loop _ (fun m => ∀ p ∈ ((audited ℓ.K pick).zip ns)[m]?, AuditOk O g j S tau list w p.1 p.2) _ _ _ (by simp) ?_ ?_)
    fun r hr => ?_
  · intro m it it' a _ hm e
    rw [four] at hm
    unfold judge.Record.audits_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index au m (by omega)) fun i hi => ?_
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, h1, _⟩
    refine spec_bind (audit_spec hX h hl hj hS htk hlist hw i (k := (audited ℓ.K pick)[m.val]) (by
      rw [hi, ← nats_get, a1, getElem!_pos _ _ (by simp; omega), List.getElem_map]) s1 (x := ns[m.val]) (by
      rw [h1, List.slice, bytes_take, bytes_drop, hx, hi3, hi2, hi1, Nat.add_sub_cancel_left]
      exact row_slot ns id (List.getElem?_eq_getElem (by omega)))) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hb, List.getElem?_eq_getElem (by simp; omega)]
    simp
  · intro it it' a e
    unfold judge.Record.audits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hr, four]
    refine ⟨fun a p hp => ?_, fun a => ⟨rfl, fun m _ _ p hp => a p (List.mem_of_getElem? hp)⟩⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
    exact a.2 m (Nat.zero_le _) (by simp at hm; omega) _ (List.getElem?_eq_getElem hm)

omit hX h hl hj hS htk hlist X in
theorem reveal_parts {v : Seed × List Seed × B 4627} {a b d : Bytes} (e : revealBytes v = a ++ b ++ d) (ha : a.length = 48) (hb : b.length = 192)
    (hd : d.length = 4627) : a = v.1.bytes ∧ b = v.2.1.flatMap B.bytes ∧ d = v.2.2.bytes ∧ v.2.1.length = 4 := by
  obtain ⟨e, e3⟩ := List.append_inj' e (by rw [length_B, hd])
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [length_B, ha])
  refine ⟨e1.symm, e2.symm, e3.symm, ?_⟩
  have := congrArg List.length e2
  rw [flatMap_bytes_length, hb] at this; omega
/-- Reveal: the seed gives cm, the commitments lie below 1,024, the signature verifies, and the audits pass. -/
theorem record_reveal_spec {cm : Dig} (hcm : bytes c.cm.val = cm.bytes) (hw : Highs c.highs.val w) (x : judge.OpenSession) (hs' : x.s = s)
    {pick : Key} (hlive : AreLive x.live.val ℓ.K pick) (b : Slice U8) :
    judge.Record.reveal c y x b ⦃ r c' => Stays c c' ∧
      ((¬ ∃ v, revealBytes v = bytes b.val ∧ RevealOk O g j S tau cm w list pick (dig x.ssid) v) → Refuses r (.party (j.val + 1))) ∧
      ∀ v, revealBytes v = bytes b.val → RevealOk O g j S tau cm w list pick (dig x.ssid) v →
        Gives r (fun p => ∃ d : Dig, bytes p.val = d.bytes ++ wraps fun m : Fin ℓ.K => (hs O (.cm g.gid j S v.1)).2 (live ℓ.K pick m)) ∧
        bytes c'.sd.val = v.1.bytes ∧ bytes c'.sig.val = v.2.2.bytes ∧ Highs c'.highs.val (lessPad O g j S w v.1) ⦄ := by
  subst hs'
  obtain ⟨-, -, -, -, hK, -, -, b1, b2⟩ := line_sizes ℓ h.row.mem
  have big := usize_big
  have four : audit.AUDITS.val = 4 := by unfold audit.AUDITS; rfl
  have sg : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
  obtain ⟨w1, w2⟩ := highs_iff.1 hw
  have wl (v : Seed × List Seed × B 4627) (e : revealBytes v = bytes b.val) (ok : RevealOk O g j S tau cm w list pick (dig x.ssid) v) :
      b.val.length = 48 + 192 + 4627 := by
    rw [of_bytes e.symm, revealBytes, List.length_append, List.length_append, length_B, length_B, flatMap_bytes_length, ok.1]
  unfold judge.Record.reveal
  refine spec_bind (start_e _ b) fun r0 a0 => spec_bind (bits_open h.row) fun bt hbt => spec_bind (take_e a0 _) ?_
  rintro ⟨_, r1⟩ (⟨v1, rfl, a1, l1⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e ok => absurd (wl v e ok) (by
      simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  refine try_ok _ _ ?_
  step as ⟨n2, hn2⟩
  refine spec_bind (take_e a1 _) ?_
  rintro ⟨_, r2⟩ (⟨v2, rfl, a2, l2⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e ok => absurd (wl v e ok) (by
      simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  refine try_ok _ _ (spec_bind (take_e a2 _) ?_)
  rintro ⟨_, r3⟩ (⟨v3, rfl, a3, l3⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e ok => absurd (wl v e ok) (by
      simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  refine try_ok _ _ (spec_bind (done_e a3) ?_)
  rintro _ (⟨rfl, all⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e ok => absurd (wl v e ok) (by
      simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  rw [List.nil_append] at all
  have m1 : (bytes v1.val).length = 48 := by rw [Rust.bytes_length, l1]; rfl
  have m2 : (bytes v2.val).length = 192 := by rw [Rust.bytes_length, l2, hn2, four]
  have m3 : (bytes v3.val).length = 4627 := by rw [Rust.bytes_length, l3, sg]
  let v0 : Seed × List Seed × B 4627 := (fix 48 (bytes v1.val), chunks 48 (bytes v2.val), fix 4627 (bytes v3.val))
  have e0 : revealBytes v0 = bytes b.val := by
    rw [all, revealBytes, bytes_fix_self _ m1, bytes_fix_self _ m3, flatMap_chunks (n := 4) _ m2]
  have one (v) (e : revealBytes v = bytes b.val) : v = v0 := by
    obtain ⟨p1, p2, p3, -⟩ := reveal_parts (e.trans all) m1 m2 m3
    exact Prod.ext (by rw [← fix_B v.1, ← p1]) (Prod.ext (by rw [← chunks_flatMap (by decide) v.2.1, ← p2]) (by rw [← fix_B v.2.2, ← p3]))
  obtain ⟨p1, p2, p3, p4⟩ := reveal_parts (e0.trans all) m1 m2 m3
  clear_value v0
  refine try_ok _ _ (spec_bind (commitment_spec hX h hl hS v1.deref (x := v0.1) (by rw [deref_val, p1])) fun st hst => ?_)
  have lst : st.val.length = 64 + 192 * bits ℓ.t * (ℓ.K + 4) := (of_bytes hst).trans (first_length ..)
  step as ⟨s1, h1⟩
  refine spec_bind (pack_take_spec s1 bt _ (by omega) (by
    rw [hbt, Slice.length, h1, List.length_drop, lst, show (alloc.vec.Vec.len c.highs).val = 6 * (ℓ.K + 4) by simpa using w1]
    exact le_of_eq (by rw [Nat.add_sub_cancel_left]; ring))) fun pad ⟨g1, g2, _⟩ => ?_
  have g1 : pad.val.length = 6 * (ℓ.K + 4) := g1.trans (by simpa using w1)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have w3 : c.highs.slice.length = 6 * (ℓ.K + 4) := w1
  refine spec_bind (pack_add_wrapped_spec _ pad.deref _ bt (by omega) (by rw [w3, Slice.length, deref_val, g1])) fun s4 ⟨g3, g4⟩ => ?_
  rw [w3] at g3 g4
  have hw' : Highs s4.val (lessPad O g j S w v0.1) := highs_iff.2 ⟨g3, fun m i => by
    have := i.isLt; have := m.isLt
    rw [g4 _ (by omega), deref_val, g2 _ (by simp [w1]; omega), h1, bytes_drop, hst, hbt]
    erw [w2, field_cm (by omega)]
    rw [lessPad, Pi.sub_apply, show ((-1)#i32).val = -1 from rfl, ← val_sub_wrap]⟩
  step as ⟨s5, h5⟩
  refine spec_bind (whole _) fun s6 h6 => ?_
  have e5 : s5.val = s6.val ↔ (hs O (.cm g.gid j S v0.1)).1 = cm := by
    rw [← Rust.bytes_inj, h5, h6, ← inj_B, ← cm_take, ← hst, ← hcm, ← bytes_take]; rfl
  have fail {c' : judge.Record} (k : Stays c c') (no : ¬ RevealOk O g j S tau cm w list pick (dig x.ssid) v0) :=
    (spec_ok (p := fun z : Res (wipe.Wiped (alloc.vec.Vec U8)) × judge.Record => Stays c z.2 ∧
      ((¬ ∃ v, revealBytes v = bytes b.val ∧ RevealOk O g j S tau cm w list pick (dig x.ssid) v) → Refuses z.1 (.party (j.val + 1))) ∧
      ∀ v, revealBytes v = bytes b.val → RevealOk O g j S tau cm w list pick (dig x.ssid) v →
        Gives z.1 (fun p => ∃ d : Dig, bytes p.val = d.bytes ++ wraps fun m : Fin ℓ.K => (hs O (.cm g.gid j S v.1)).2 (live ℓ.K pick m)) ∧
        bytes z.2.sd.val = v.1.bytes ∧ bytes z.2.sig.val = v.2.2.bytes ∧ Highs z.2.highs.val (lessPad O g j S w v.1))
      (.Err (.Party c.l), c')).2 ⟨k, fun _ => blames hl, fun v e ok => absurd (one v e ▸ ok) no⟩
  rw [slice_eq, bind_tc_ok]
  refine spec_ite (fun c1 => ?_) fun c1 => fail ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ fun ok => c1 (decide_eq_true (e5.2 ok.2.1))
  obtain ⟨u1, u2⟩ := highs_iff.1 hw'
  refine spec_bind (pack_below_spec _ _) fun lo hlo => ?_
  have e7 : lo = true ↔ ∀ k, (unwrap (lessPad O g j S w v0.1 k)).isSome := by
    rw [hlo, decide_eq_true_iff]
    simp only [unwrap, Option.isSome_ite, Slice.length, deref_val, show (1024#i32).val = 1024 from rfl]
    refine ⟨fun a k i => ?_, fun a i hi => ?_⟩
    · have := k.isLt; have := i.isLt
      have := a (1536 * k + i) (by erw [u1]; omega)
      erw [u2] at this; exact_mod_cast this
    · erw [u1] at hi
      have := u2 ⟨i / 1536, by omega⟩ ⟨i % 1536, by omega⟩
      rw [Nat.div_add_mod] at this
      erw [this]; exact_mod_cast a _ _
  refine spec_ite (fun c2 => ?_) fun c2 => fail ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ fun ok => c2 (e7.2 ok.2.2.1)
  refine spec_bind (signed_session_spec hX h hl x.ssid v3.deref (x := v0.2.2) (by rw [deref_val, p3])) fun sv hsv => ?_
  refine spec_ite (fun c3 => ?_) fun c3 => fail ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ fun ok => c3 (hsv.2 ok.2.2.2.1)
  refine spec_bind (audits_spec hX h (c := { c with highs := _, sd := v1, sig := v3 }) hl hj hS htk hlist hw' x.live.deref
    (by rw [deref_val]; exact hlive) v2.deref p4 (by rw [deref_val, p2])) fun au hau => ?_
  refine spec_ite (fun c4 => ?_) fun c4 => fail ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ fun ok => c4 (hau.2 ok.2.2.2.2)
  refine spec_bind (live_pad_spec h st.deref (sd := v0.1) (by rw [deref_val]; exact hst) x.live.deref (by rw [deref_val]; exact hlive)) fun lp hlp => ?_
  refine (spec_ok _).2 ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩,
    fun no => absurd ⟨v0, e0, p4, e5.1 (of_decide_eq_true c1), e7.1 c2, hsv.1 c3, hau.1 c4⟩ no, fun v e _ => ?_⟩
  rw [one v e]
  exact ⟨⟨_, rfl, hlp⟩, p1, p3, hw'⟩
end Rime.Tie.OpenTie
