-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningLevels
/-! # The levels, the last boundary and the first table -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result ControlFlow Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (Level)
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}
variable {total j : ℕ} {x : opening.Opened} {o : Flat203.Opened (F := c.F) L}

/-- The state after a boundary and the tree that the next one queries, for a table of size variables. -/
def NextIs (c : Ctx) (total j size : ℕ) (x : opening.Opened) (cm : opening.Commitment)
    (z : Flat203.Opened (F := c.F) L × Flat203.Commit (F := c.F) L) : Prop :=
  OpenedWithin c total j x z.1 ∧ CommitIs c cm z.2 ∧ z.2.size (F := c.F) ≤ total ∧ z.1.size (F := c.F) = size

omit X in
theorem fn_digOf {F : Aggregate.Flat3.Frame} (h : F.hw = hw) (r : Digest) :
    (fn r : Aggregate.Flat3.Dig (F := F)) = Flat203.digOf (F := F) (wds r.val) := by
  funext i
  have hi : i.val < r.val.length := by rw [r.property, HW_val, ← h]; exact i.isLt
  simp [fn, Flat203.digOf, wds, List.getElem?_eq_getElem hi]

theorem boundary_spec (h : Rep c a k tr s m) (ho : OpenedWithin c total j x o) (hj : j ≤ 6) (l : Usize) (v : pins.Level) (bits : U32)
    {lv : Level} (hl : l.val ≤ 3) (hv : v.fold.val = lv.fold ∧ v.log_inv_rate.val = lv.rate ∧ v.queries.val = lv.queries)
    (hb : bits.val ≤ 56) (hf : lv.fold ≤ o.size (F := c.F) ∧ lv.fold ≤ 8 ∧ CodeOk (o.size (F := c.F) - lv.fold) lv.rate lv.queries)
    {cm : opening.Commitment} {t : Flat203.Commit (F := c.F) L} (hx : CommitIs c cm t) (ht : t.size (F := c.F) ≤ total)
    {cm' : Option opening.Commitment} {t' : Option (Flat203.Commit (F := c.F) L)}
    (hx' : Option.Rel (fun u v => CommitIs c u v ∧ v.size (F := c.F) ≤ total) cm' t') (listed : Usize) (h1 : 1 ≤ listed.val) :
    opening.Opened.level x tr (l, v, bits) cm cm' listed ⦃ r => Agrees (Rep c a 0) m
      (NextIs c total (j + 2) (o.size (F := c.F) - lv.fold) r.2.1) r.1 r.2.2
      (o.level (F := c.F) (tape c) l.val lv bits.val t t' listed.val s) ⦄ := by
  unfold opening.Opened.level Flat203.Opened.level
  have := usize_big
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (read_root_spec h) ?_
  rintro ⟨r, tr1⟩ hr
  rw [WP.uncurry', ← c.hw] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok root =>
  obtain ⟨_, s1, m1, e1, rfl, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (draw_e_spec (k := 0) (hR.mono le_rfl (by decide))) ?_
  rintro ⟨z, tr2⟩ ⟨_, s2, m2, e2, rfl, hR⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (read_e_spec hR) ?_
  rintro ⟨r, tr3⟩ hr
  rw [WP.uncurry'] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.stop hr))
  | Ok value =>
  obtain ⟨_, s3, m3, e3, rfl, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (query_spec hR ho hj bits hb hx ht hx') ?_
  rintro ⟨r, x1, tr4⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.stop hr)))
  | Ok g =>
  obtain ⟨q, s4, m4, e4, ⟨hg, ⟨hq, hs, hout⟩, k1, k2, k3⟩, hR⟩ := Agrees.ok.1 hr
  dsimp only at hq hs hout hR
  have hsz := hq.size
  have hin := ho.1.within.1
  rw [k1] at hsz
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨p, hp⟩
  step as ⟨cl, hcl⟩
  step as ⟨outs, houts⟩
  step as ⟨size, hsize⟩
  have es : size.val = o.size (F := c.F) - lv.fold := by omega
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine WP.spec_bind (bind_at_spec hR (by decide) _ size v.fold cl (len := total) (p := o.point (F := c.F))
    (y := q.1.claim (F := c.F) + q.2 * toL value) (k2 ▸ hq.point) (by rw [IsL, hcl, hp, hq.claim, hg]) (by omega)) ?_
  rintro ⟨r, tr5, pt, cl'⟩ hr
  rw [es, hv.1] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4 (Agrees.stop hr))))
  | Ok u =>
  obtain ⟨b, s5, m5, e5, ⟨hpt, hcl'⟩, hR⟩ := Agrees.ok.1 hr
  dsimp only at hpt hcl' hR
  have hlen : (⟨pt⟩ : alloc.vec.Vec e.E).val.length = total := hpt.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  step as ⟨i, hi⟩
  step as ⟨part, hpart⟩
  have pp : Pt IsL part.val lv.fold (drop (o.size (F := c.F) - lv.fold) b.2) := by
    rw [hpart]; exact es ▸ pt_part hpt (by omega) (by omega)
  step with eq_table_spec part pp (by omega) as ⟨w, hw⟩
  step as ⟨w', hw'⟩
  have hp8 : 2 ^ lv.fold ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hf.2.1
  have pw : Pt IsL w'.val (min listed.val (2 ^ lv.fold)) (eqv lv.fold (drop (o.size (F := c.F) - lv.fold) b.2)) := by
    have := hw.take (a := min listed.val (2 ^ lv.fold)) (min_le_right _ _)
    rwa [hw', ← hw.1, ← List.take_eq_take_min] at *
  have hwl := pw.1
  have el : (UScalar.cast .U8 l).val = l.val := by scalar_tac
  have e16 : aggregate_hash.frame.LEVEL_0.val = 16 := by unfold aggregate_hash.frame.LEVEL_0; rfl
  step as ⟨tree, htree⟩
  have hW : e.E.WORDS.val = nw := WORDS'_val
  have hn : nw ≤ 4 := by decide
  have : e.E.WORDS.val * w'.val.length ≤ 4 * 2 ^ 8 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨width, hwidth⟩
  refine Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4 (Agrees.after e5 (Agrees.pure
    ⟨⟨⟨hcl', es, hpt, hq.sets, ?_, by show _ - _ ≤ _; omega, hq.within.2.1, ?_⟩, hs, ?_⟩,
      ⟨?_, by show 16 + _ ≠ 0; omega, fn_digOf c.hw root, es, hv.2.1, hv.2.2, ?_, pw, hf.2.2, ?_⟩,
      by show _ - _ ≤ _; omega, rfl⟩ hR)))))
  · show List.Forall₂ _ outs.val _
    rw [houts]; exact List.rel_append (k3 ▸ hq.outside) (.cons ⟨hg, rfl, hsz⟩ .nil)
  · intro q hq'
    rcases List.mem_append.1 hq' with hq' | hq'
    · exact ho.1.within.2.2 q hq'
    · rw [List.mem_singleton.1 hq']; exact hin
  · show outs.val.length ≤ _
    have := hq.outside.length_eq
    have := ho.1.outside.length_eq
    have := ho.2.2
    rw [houts, List.length_append, List.length_singleton]
    rw [k3] at *
    omega
  · show tree.val = 16 + l.val
    omega
  · show width.val = if 16 + l.val < 16 then _ else nw * _
    rw [if_neg (by omega), hwidth, hW, ← hwl]; simp
  · have : 0 < 2 ^ lv.fold := Nat.two_pow_pos _
    show 1 ≤ min _ _ ∧ min _ _ ≤ _
    omega

omit X in
theorem levels_cons {F : Aggregate.Flat3.Frame} {σ : Type} (T : Tape σ L) (l : ℕ) (v : Level) (vs : List Level) (g : ℕ) (gs : List ℕ)
    (z : Flat203.Opened (F := F) L × Flat203.Commit (F := F) L) : Flat203.levels (F := F) T l (v :: vs) (g :: gs) z =
      z.1.level (F := F) T l v g z.2 none (2 ^ v.fold) >>= Flat203.levels (F := F) T (l + 1) vs gs := rfl

theorem boundaries_spec {sch : pins.Schedule} {vs : List Level} {gs : List ℕ} (hs : ScheduleIs sch vs gs) (from' : Usize)
    (hf : from'.val ≤ vs.length) {size : ℕ} (h : Rep c a k tr s m) {cm : opening.Commitment} {z}
    (hz : NextIs c total (2 * from'.val) size x cm z) (hv : LevelsOk size (vs.drop from'.val)) :
    opening.Opened.levels x tr sch from' cm ⦃ r => Agrees (Rep c a 0) m
      (fun cm' z' => ∃ size', size' ≤ 16 ∧ NextIs c total (2 * vs.length) size' r.2.1 cm' z') r.1 r.2.2
      (Flat203.levels (F := c.F) (tape c) from'.val (vs.drop from'.val) (gs.drop from'.val) z s) ⦄ := by
  unfold opening.Opened.levels opening.Opened.levels_loop
  obtain ⟨h1, h2, h3⟩ := hs.count
  refine span_loop stepsSize _ (fun i (st : opening.Opened × Reader × opening.Commitment) => ∃ z' s' m' size',
    Rep c a 0 st.2.1 s' m' ∧ NextIs c total (2 * i) size' st.1 st.2.2 z' ∧ LevelsOk size' (vs.drop i) ∧
    ∀ (r : core.result.Result opening.Commitment Refusal) tr' R,
      Agrees (Rep c a 0) m' R r tr' (Flat203.levels (F := c.F) (tape c) i (vs.drop i) (gs.drop i) z' s') →
      Agrees (Rep c a 0) m R r tr' (Flat203.levels (F := c.F) (tape c) from'.val (vs.drop from'.val) (gs.drop from'.val) z s))
    _ _ _ _ ⟨z, s, m, size, h.mono le_rfl (Nat.zero_le _), hz, hv, fun _ _ _ => id⟩ ?_ ?_
  · rintro i it it' ⟨x, tr, cm⟩ - hi e ⟨z', s', m', size', hR, ⟨hc, hx, ht, hsz⟩, hv, hk⟩
    dsimp only at hR hc hx hi
    have hi' : i.val < vs.length := h1 ▸ hi
    obtain ⟨v, ev, hv'⟩ := hs.levels i.val hi'
    obtain ⟨b, eb, hb, hb'⟩ := hs.grinding i.val (by omega)
    have eg : gs.drop i.val = gs[i.val] :: gs.drop (i.val + 1) := List.drop_eq_getElem_cons (by omega)
    rw [List.drop_eq_getElem_cons hi'] at hv hk
    rw [eg, levels_cons] at hk
    obtain ⟨f1, f2, f3, f4⟩ := hv
    simp only [opening.Opened.levels_loop.body, e, bind_tc_ok]
    step as ⟨v', hv''⟩
    obtain rfl : v' = v := by rw [hv'']; exact (List.getElem?_eq_some_iff.1 ev).2
    step as ⟨b', hb''⟩
    obtain rfl : b' = b := by rw [hb'']; exact (List.getElem?_eq_some_iff.1 eb).2
    step with one_shl as ⟨listed, hl⟩
    refine WP.spec_bind (boundary_spec hR hc (by omega) i v' b' (by omega) hv' (hb ▸ hb') (hsz ▸ ⟨f1, f2, f3⟩) hx ht .none listed
      (hl ▸ Nat.two_pow_pos _)) ?_
    rintro ⟨r, x1, tr1⟩ hr
    rw [hb, hl, hv'.1, hsz] at hr
    cases r with
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact .inr ⟨_, rfl, hk _ _ _ (Agrees.stop hr)⟩
    | Ok cm1 =>
      obtain ⟨z1, s1, m1, e1, hn, hR⟩ := Agrees.ok.1 hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
      exact .inl ⟨_, rfl, z1, s1, _, _, hR, hn, f4, fun _ _ _ h => hk _ _ _ (Agrees.after e1 h)⟩
  · rintro it it' ⟨x, tr, cm⟩ e ⟨z', s', m', size', hR, hn, hv, hk⟩
    have em : max from'.val sch.levels.len.val = vs.length := by omega
    rw [em] at hn hv hk
    rw [List.drop_length] at hv hk
    simp only [opening.Opened.levels_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hk _ _ _ (Agrees.pure ⟨size', hv, hn⟩ hR)⟩

theorem last_spec {sch : pins.Schedule} {vs : List Level} {gs : List ℕ} (hs : ScheduleIs sch vs gs) {size : ℕ} (h16 : size ≤ 16)
    (h : Rep c a k tr s m) {cm : opening.Commitment} {z} (hz : NextIs c total j size x cm z) (hj : j ≤ 6) :
    opening.Opened.last x tr sch cm ⦃ r => Agrees (Rep c a 0) m
      (fun v e => OpenedWithin c total (j + 2) r.2.1 e.1 ∧ Pt IsL v.val (2 ^ e.1.size (F := c.F)) e.2) r.1 r.2.2
      (Flat203.last (F := c.F) (tape c) (gs.getD vs.length 0) z s) ⦄ := by
  unfold opening.Opened.last Flat203.last
  obtain ⟨h1, h2, h3⟩ := hs.count
  obtain ⟨hc, hx, ht, hsz⟩ := hz
  obtain ⟨b, eb, hb, hb'⟩ := hs.grinding vs.length (by omega)
  have hsize := hc.1.size
  step with one_shl as ⟨n, hn⟩
  have hn' : n.val ≤ 2 ^ 20 := hn ▸ Nat.pow_le_pow_right (by decide) (by omega)
  refine WP.spec_bind (read_list_spec h n (hn ▸ Nat.two_pow_pos _) hn') ?_
  rintro ⟨r, tr1⟩ hr
  rw [WP.uncurry', hn, hsize] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok v =>
  obtain ⟨tb, s1, m1, e1, hv, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨b', hb''⟩
  obtain rfl : b' = b := by
    rw [hb'']; exact (List.getElem?_eq_some_iff.1 (h1 ▸ eb)).2
  refine WP.spec_bind (query_spec hR hc (by omega) b' (hb ▸ hb') hx ht .none) ?_
  rintro ⟨r, x1, tr2⟩ hr
  rw [hb, ← List.getD_eq_getElem (d := 0)] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.stop hr)
  | Ok g =>
  obtain ⟨q, s2, m2, e2, ⟨-, ⟨hq, hs', hout⟩, k1, k2, k3⟩, hR⟩ := Agrees.ok.1 hr
  dsimp only at hq hs' hout hR
  have hin := hq.within.1
  have hsz' := hq.size
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  refine WP.spec_bind (bind_at_spec hR (by decide) _ 0#usize x1.size x1.claim (len := total) (p := z.1.point (F := c.F))
    (k2 ▸ hq.point) hq.claim (by simpa [hsz'] using hin)) ?_
  rintro ⟨r, tr3, pt, cl⟩ hr
  rw [hsz', k1] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.stop hr))
  | Ok u =>
    obtain ⟨b, s3, m3, e3, ⟨hpt, hcl⟩, hR⟩ := Agrees.ok.1 hr
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
    exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.pure
      ⟨⟨⟨hcl, hq.size, hpt, hq.sets, hq.outside, hq.within⟩, hs', hout⟩, k1 ▸ hv⟩ hR)))

theorem slot_oracle_spec (h : Rep c a wE tr s m) (pin : pins.Pin) (slots : Usize) (root : Digest) (cl : Slice claims.Claim)
    {y : Flat203.Layout} {cs : ℕ → Flat203.Claim L} (hy : pin.layout ⦃ x => LayoutIs x y ⦄)
    (hc : CodeOk y.rows pin.opening.log_inv_rate.val pin.opening.queries.val)
    (hslots : 1 ≤ slots.val ∧ slots.val ≤ 2 ^ pin.n.val) (hpin : pin.n.val = y.slotBits)
    (hcl : ∀ t (ht : t < cl.val.length), OpenClaimIs y cl.val[t] (cs t)) :
    opening.slot_oracle tr pin slots root cl ⦃ o => Agrees (Rep c a wE) m (fun v G => GroupIs y v.1 G ∧ CommitIs c v.2
      (G.commit (F := c.F) y 1 (fn root) slots.val pin.opening.log_inv_rate.val pin.opening.queries.val)) o.1 o.2
      (Flat203.group (tape c) y cl.length cs s) ⦄ := by
  unfold opening.slot_oracle
  obtain ⟨ly, ely, hly⟩ := WP.spec_imp_exists hy
  have := hly.fits
  obtain ⟨i, ei, hi⟩ := WP.spec_imp_exists (one_shl pin.n (by omega))
  have e1 : aggregate_hash.frame.C1.val = 1 := by unfold aggregate_hash.frame.C1; rfl
  rw [if_pos (by scalar_tac), ei]
  simp only [bind_tc_ok, uncurry_apply_pair, need_eq, decide_eq_true_eq]
  rw [if_pos (by scalar_tac)]
  simp only [branch_ok, bind_tc_ok, ely]
  refine WP.spec_bind (group_spec h hly cl hcl) ?_
  rintro ⟨r, tr1⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.err.2 (Agrees.err.1 hr)
  | Ok g =>
    obtain ⟨G, s1, m1, e2, hg, hR⟩ := Agrees.ok.1 hr
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with commitment_spec (c := c) hg hly aggregate_hash.frame.C1 (by omega) root slots (hpin ▸ hslots)
      (Array.make 2#usize [pin.opening.log_inv_rate, pin.opening.queries]) (by simpa using hc) as ⟨cm, hcm⟩
    simp only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ] at hcm
    exact Agrees.ok.2 ⟨G, s1, m1, e2, ⟨hg, e1 ▸ hcm⟩, hR⟩

end Refine.FlatRegistered.Code
