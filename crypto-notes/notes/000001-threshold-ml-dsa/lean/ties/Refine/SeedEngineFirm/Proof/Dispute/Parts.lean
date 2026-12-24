import Refine.SeedEngineFirm.Proof.Dispute.Pieces
/-! # The answers to a cut -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}

/-- Part number k of a cut. -/
theorem ends_at (M : Words64) {p z : ℕ} (h : p < z) {ends : Slice Usize} (e : nats ends.val = cuts p z) (k : Usize) (hk : k.val < (cuts p z).length - 1) {β}
    {f : Usize → Usize → Result β} {post} (hf : ∀ i j : Usize, i.val = (cuts p z)[k.val]! → j.val = (cuts p z)[k.val + 1]! → i.val < j.val → j.val ≤ z →
      f i j ⦃ post ⦄) : (do
      let i ← Slice.index_usize ends k
      let n ← k + 1#usize
      let j ← Slice.index_usize ends n
      f i j) ⦃ post ⦄ := by
  have := umax M
  obtain ⟨pw, len, -, last, -⟩ := cuts_facts h
  have le : ends.val.length = (cuts p z).length := by rw [← e]; simp
  have get : ∀ n (hn : n < ends.val.length), ends.val[n].val = (cuts p z)[n]! := fun n hn => by rw [← e, getElem!_pos _ _ (by simpa using hn)]; simp [nats]
  refine spec_bind (Slice.index_usize_spec ends k (by rw [Slice.length]; omega)) fun i ei => spec_bind (Usize.add_spec (by simp; omega)) fun n en => ?_
  have en : n.val = k.val + 1 := by simpa using en
  refine spec_bind (Slice.index_usize_spec ends n (by rw [Slice.length]; omega)) fun j ej => ?_
  have ei : i.val = (cuts p z)[k.val]! := ei ▸ get _ _
  have ej : j.val = (cuts p z)[k.val + 1]! := by rw [← en]; exact ej ▸ get _ _
  have up : ∀ a b, a < b → b < (cuts p z).length → (cuts p z)[a]! < (cuts p z)[b]! := fun a b ab hb => by
    rw [getElem!_pos _ a (by omega), getElem!_pos _ b hb]; exact List.pairwise_iff_getElem.1 pw a b _ hb ab
  refine hf i j ei ej (by rw [ei, ej]; exact up _ _ (by omega) (by omega)) ?_
  refine ej.trans_le (le_of_le_of_eq ?_ last)
  exact (Nat.lt_or_eq_of_le (show k.val + 1 ≤ min 81 (z - p) by omega)).elim (fun c => (up _ _ c (by omega)).le) fun c => c ▸ le_rfl
theorem count_spec' {p z : ℕ} (h : p < z) {l : List Usize} (e : nats l = cuts p z) (m : Usize) (hm : m.val = l.length := by simp) :
    (m - 1#usize : Result Usize) ⦃ n => n.val = (cuts p z).length - 1 ⦄ := by
  have le : l.length = (cuts p z).length := by rw [← e]; simp
  have := (cuts_facts h).2.1
  step as ⟨n, en⟩
  omega
theorem ones_spec {P} (L : Laws C P I) (n : Usize) {β} {f : alloc.vec.Vec Bool → alloc.vec.Vec T → Result β} {post}
    (hf : ∀ p q, IsForm C ⟨p, q, .new _⟩ (.replicate n.val True) (.replicate n.val 1) [] → f p q ⦃ post ⦄) : (do
      let p ← alloc.vec.from_elem core.clone.CloneBool true n
      let t ← I.checkBigInst.WholeInst.node 1#usize
      let q ← alloc.vec.from_elem I.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst t n
      f p q) ⦃ post ⦄ := by
  refine spec_bind (fromElem_spec _ _ rfl n) fun p ep => spec_bind (L.whole.node _ (by simp)) fun t ht => ?_
  refine spec_bind (fromElem_spec _ _ (L.whole.clone t) n) fun q eq => hf p q ⟨?_, ?_, rfl⟩
  · simp [ep, List.forall₂_iff_get]
  · exact eq ▸ are_replicate (L.whole.nodes.2 ▸ ht) _

theorem after_rows_spec (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) {p z : ℕ} (hp : p < z) (hz : z ≤ (rows v).length)
    {ends : Slice Usize} (e : nats ends.val = cuts p z) {c : Slice (alloc.vec.Vec (sums.Value T))} {l}
    (hl : AreClaims C (.replicate ((cuts p z).length - 1) True) c.val l) (hr : ByRank v.P l) : walk.parts.Walk.after_rows I a ends c ⦃ r a' =>
      Moves C v ((firstOf ((cuts p z).length - 1) fun k => (column l k).sum ≠ 0).elim (stop W .order) fun k =>
        onRows v W (cuts p z)[k]! (cuts p z)[k + 1]! (column l k)) r a' cache ⦄ := by
  unfold walk.parts.Walk.after_rows
  refine spec_bind (count_spec' hp e _) fun n en => spec_bind (open_part_spec h.laws hl n (by simp [en])) fun r hr' => ?_
  rw [← en, ← hr']
  cases r with
  | none => exact (spec_ok _).2 (ha.stuck hc)
  | some k =>
    have lt : k.val < n.val := (firstOf_some.1 hr'.symm).1
    refine ends_at h.words hp e k (en ▸ lt) fun i j ei ej ij jz => spec_bind (column_spec hl k (by rw [List.length_replicate]; omega)) fun q hq => ?_
    simpa only [ei, ej, Option.map_some, Option.elim_some] using rows_move h ha hc i j ij (jz.trans hz) hq (by simpa [ByRank, column_length] using hr)
theorem after_pair_spec (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (hF : C.whole = .F) {n0 n1 n2 n3 n4 : Usize}
    (en : a.ask.n.val = [n0, n1, n2, n3, n4]) (hU : W.asked = n0.val) (two : (members n0.val).card = 2) (hp : n1.val < n2.val)
    (hz : n2.val ≤ (shared v.P n0.val).length) {ends : Slice Usize} (e : nats ends.val = cuts n1.val n2.val) {c : Slice (alloc.vec.Vec (sums.Value T))} {l}
    (hl : AreClaims C (.replicate ((cuts n1.val n2.val).length - 1) (¬ n2.val - n1.val ≤ 81)) c.val l) (h2 : l.length = 2) :
    walk.parts.Walk.after_pair I a u ends c ⦃ r a' => let lanes := range' (shared v.P n0.val) n1.val n2.val
      Moves C v ((firstOf ((cuts n1.val n2.val).length - 1) fun k => cell l 0 k ≠ cell l 1 k).elim (stop W .order) fun k =>
        if n2.val - n1.val ≤ 81 then toKey v W (summed v.P)[lanes[k]!.1]!.place.val lanes[k]!.2 n0.val W.asked
          (pack 23 (C.coords (cell l 0 k))) (pack 23 (C.coords (cell l 1 k)))
        else put W W.asked 7 [n0.val, (cuts n1.val n2.val)[k]!, (cuts n1.val n2.val)[k + 1]!] (.sum (column l k))) r a' cache ⦄ := by
  have um := umax h.words
  have ea : a.asked.val = W.asked := ha.1.2.2.2.2.2.1
  have lc := hl.length_eq
  have len := (cuts_facts hp).2.1
  have b32 : n0.val < 2 ^ 32 := by rw [← hU, ← ea]; scalar_tac
  unfold walk.parts.Walk.after_pair
  refine spec_bind (count_spec' hp e _) fun n en' => spec_bind (split_part_spec h.laws hl h2 n (by simp [en'])) fun r hr' => ?_
  rw [← en', ← hr']
  cases r with
  | none => exact (spec_ok _).2 (ha.stuck hc)
  | some k =>
    have lt : k.val < n.val := (firstOf_some.1 hr'.symm).1
    simp only [Option.map_some, Option.elim_some]
    step as ⟨m0, e0⟩
    step as ⟨m1, e1⟩
    step as ⟨m2, e2⟩
    obtain ⟨rfl, rfl, rfl⟩ : n0 = m0 ∧ n1 = m1 ∧ n2 = m2 := by simp [e0, e1, e2, en]
    step as ⟨g, eg⟩
    have parts := kinds.2.2.2.2.2.2.2.2.2.2
    split
    · next big =>
      rw [if_neg (by scalar_tac)]
      refine spec_bind (column_spec hl k (by rw [List.length_replicate]; omega)) fun q hq => ends_at h.words hp e k (en' ▸ lt) fun i j ei ej ij jz => ?_
      exact put_spec ha hc _ _ _ ea kinds.2.2.2.2.2.2.2.1 (by simp [nats, ei, ej]) hq (ha.ok (by simp) ha.2.ask.2.2 (.inr (.inr
        ⟨rfl, hF, hU, by simpa [put] using two, by simp [column_length, h2], by simpa [put, ← ei, ← ej] using ij, by simpa [put, ← ej] using jz.trans hz⟩)))
    next big =>
    have raw : n2.val - n1.val ≤ 81 := by scalar_tac
    rw [if_pos raw]
    have ec : (UScalar.cast .U32 n0).val = n0.val := by rw [UScalar.cast_val_eq]; simp; omega
    simp only [lift, bind_tc_ok]
    have := n2.hBounds
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun i ei => ?_
    rw [h.plan]
    refine spec_bind (shared_lane_spec h.words h.facts _ i (by rw [ec]; omega)) ?_
    rintro ⟨p, lane⟩ ⟨ep, el, p32, l32⟩
    have at' : (range' (shared v.P n0.val) n1.val n2.val)[k.val]! = (shared v.P n0.val)[i.val]! := by
      simp [range', List.getElem!_eq_getElem?_getD, List.getElem?_take, show k.val < n2.val - n1.val by omega, ei]
    rw [ec] at ep el
    obtain ⟨l0, -, h0⟩ := hl.at (j := 0) (by omega)
    obtain ⟨l1, -, h1⟩ := hl.at (j := 1) (by omega)
    simp only [List.length_replicate] at l0 l1
    have small : ∀ {s t}, IsValue C ((List.replicate ((cuts n1.val n2.val).length - 1) (¬ n2.val - n1.val ≤ 81)).getD k.val True) s t → C.IsPt s.small t :=
      fun hs => by simpa [show k.val < (cuts n1.val n2.val).length - 1 by omega, raw] using hs.2
    step as ⟨s, es⟩
    subst es
    step as ⟨s0, es0⟩
    refine spec_bind (residue_spec h.words h.laws hF (small (es0 ▸ h0 k.val (by omega)))) fun b0 ⟨g0, k0⟩ => ?_
    step as ⟨s, es⟩
    subst es
    step as ⟨s1, es1⟩
    refine spec_bind (residue_spec h.words h.laws hF (small (es1 ▸ h1 k.val (by omega)))) fun b1 ⟨g1, k1⟩ => ?_
    rw [at', ← ep, ← el, ← g0, ← g1, ← ea]
    exact quarrel_move h ha hc _ (by simp [nats]) (by simp; omega) _ (by rw [ea]; exact ⟨hU ▸ two, ha.2.ask.2.2⟩) _ _ ⟨k0, k1⟩
theorem after_cut_spec [X : Ext] {aes} (A : Aes X aes) (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (ho : IsOuter J o v.toSeen)
    {n0 n1 n2 n3 n4 : Usize} (en : a.ask.n.val = [n0, n1, n2, n3, n4]) (hU : W.asked = preparers v.P) {S} (eS : sumOf C v n0.val n1.val n2.val = some S)
    (ok : n4.val - n3.val ≤ 81 → S.Ok C v.toSeen) (hp : n3.val < n4.val) (hz : n4.val ≤ S.terms.length) {ends : Slice Usize}
    (e : nats ends.val = cuts n3.val n4.val) {reads : Slice Read} {c : Slice (alloc.vec.Vec (sums.Value T))} {l} (hr : ByRank v.P l) :
    let terms := range' S.terms n3.val n4.val; let count := (cuts n3.val n4.val).length - 1
    reads.val.map atOf = (if n4.val - n3.val ≤ 81 then terms.map (·.1) else []) →
    AreClaims C (if n4.val - n3.val ≤ 81 then terms.map (WholeAt v.P ·.1) else .replicate count True) c.val l →
    walk.parts.Walk.after_cut I J a u cache o (ends, reads) c ⦃ r a' c' => Moves C v (if n4.val - n3.val ≤ 81 then
      (terms.zipIdx.find? fun t => ¬ FitsAt C v t.1.1 (column l t.2)).elim (stop W .order) fun t => descend C v W t.1.1 (column l t.2)
      else (firstOf count fun k => ¬ Fits C v (column l k)).elim (stop W .order) fun k =>
        put W W.asked 2 [n0.val, n1.val, n2.val, (cuts n3.val n4.val)[k]!, (cuts n3.val n4.val)[k + 1]!] (.sum (column l k))) r a' c' ⦄ := by
  intro terms count er hl
  have ea : a.asked.val = W.asked := ha.1.2.2.2.2.2.1
  have len := (cuts_facts hp).2.1
  have lt : terms.length = n4.val - n3.val := range'_length _ hz
  have cl : ∀ k, ByRank v.P (column l k) := fun k => by simpa [ByRank, column_length] using hr
  unfold walk.parts.Walk.after_cut
  simp only [uncurry_apply_pair, h.plan]
  refine spec_bind (count_spec' hp e _) fun n en' => ?_
  by_cases raw : n4.val - n3.val ≤ 81
  · simp only [if_pos raw] at er hl ⊢
    have nm : ∀ k ∈ terms.map (·.1), Named C v.toSeen k := fun k m => by
      obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m
      exact (ok raw).2 t (List.mem_of_mem_drop (List.mem_of_mem_take mt))
    have lr : reads.val.length = terms.length := by simpa using congrArg List.length er
    refine spec_bind (unfit_part_spec h ha reads er nm hl hr n (by simp; omega)) fun r hr' => ?_
    have gd : ∀ k, (terms.map (·.1)).getD k (.carried 0) = (terms.getD k (.carried 0, 0)).1 := fun k => List.getD_map terms (.carried 0, 0) (·.1)
    simp only [find_zip terms (.carried 0, 0), decide_eq_true_eq, ← gd, show terms.length = n.val by omega, ← hr']
    cases r with
    | none => exact (spec_ok _).2 (ha.stuck hc)
    | some k =>
      have lk : k.val < n.val := (firstOf_some.1 hr'.symm).1
      simp only [core.slice.Slice.is_empty, bind_tc_ok, Option.map_some, Option.elim_some]
      rw [if_neg (by simp; exact List.ne_nil_of_length_pos (by omega))]
      refine spec_bind (Slice.index_usize_spec reads k (by rw [Slice.length]; omega)) fun q eq => ?_
      have eq' : atOf q = (terms.getD k.val (.carried 0, 0)).1 := by
        rw [← gd, ← er, List.getD_eq_getElem _ _ (by simp; omega), eq]; simp
      rw [← eq']
      refine descend_move A h ha hc ho q (eq ▸ nm _ (er ▸ List.mem_map_of_mem (List.getElem_mem _))) hl hr k (by simp; omega) ?_
      rw [eq', List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_map]
  simp only [if_neg raw] at er hl ⊢
  refine spec_bind (unfit_part_spec h ha reads er (by simp) hl hr n (by simp [en', count])) fun r hr' => ?_
  simp only [List.getD_nil, FitsAt] at hr'
  rw [show count = n.val from en'.symm, ← hr']
  cases r with
  | none => exact (spec_ok _).2 (ha.stuck hc)
  | some k =>
    have lk : k.val < n.val := (firstOf_some.1 hr'.symm).1
    simp only [core.slice.Slice.is_empty, bind_tc_ok, Option.map_some, Option.elim_some]
    rw [if_pos (by simpa using er)]
    step as ⟨m0, e0⟩
    step as ⟨m1, e1⟩
    step as ⟨m2, e2⟩
    obtain ⟨rfl, rfl, rfl⟩ : n0 = m0 ∧ n1 = m1 ∧ n2 = m2 := by simp [e0, e1, e2, en]
    refine ends_at h.words hp e k (en' ▸ lk) fun i j ei ej ij jz => spec_bind (column_spec hl k (by rw [List.length_replicate]; omega)) fun q hq => ?_
    rw [← ei, ← ej]
    refine spec_bind (put_spec ha hc _ _ _ ea kinds.2.2.1 (l := [n0.val, n1.val, n2.val, i.val, j.val]) (y := .sum _) (by simp [nats]) hq (ha.ok (by simp) ha.2.ask.2.2 (.inl
      ⟨rfl, hU, cl _, S, by simpa [put] using eS, by simpa [put] using ij, by simpa [put] using jz.trans hz⟩))) ?_
    exact fun ⟨_, _⟩ hm => (spec_ok _).2 hm

/-- The steps between the form and the move that ends the turn. -/
theorem parts_middle (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (hx : Answered x y) (hy : y.length = (members W.asked).card)
    {f forms factors lanes} (hf : IsForm C f forms factors lanes) (lf : factors.length = forms.length) {before} {l : Slice T} (hl : C.Are l.val before)
    (lb : before.length = y.length) {k : List (List R) → Out R}
    (g : alloc.vec.Vec (alloc.vec.Vec (sums.Value T)) → Result (core.result.Result firm.dispute.Next firm.dispute.Next × walk.Walk T × sums.Cache))
    (hg : ∀ c z, AreClaims C forms c.val z → z.length = y.length → g c ⦃ r a' c' => Moves C v (k z) (either r) a' c' ⦄) : (do
      let r1 ← I.RING
      let base ← field.Base.of u.plan.terms r1
      let r2 ← walk.Walk.read I a base x f.whole.deref
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | .Continue c =>
        let i2 ← walk.parts.false_sums I a.asked f.factors.deref c.deref l
        let r3 ← walk.named i2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | .Continue _ => g c
        | .Break residual =>
          let r4 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual firm.dispute.Next
            (core.convert.FromSame firm.dispute.Next) residual
          ok (r4, a, cache)
      | .Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual firm.dispute.Next
          (core.convert.FromSame firm.dispute.Next) residual
        ok (r3, a, cache)) ⦃ r a' c' => Moves C v (reading C W y forms fun z =>
      naming W (names W.asked fun j => dot factors (z.getD j []) ≠ before.getD j 0) (k z)) (either r) a' c' ⦄ := by
  have ea : a.asked.val = W.asked := ha.1.2.2.2.2.2.1
  simp only [h.laws.rings.1, bind_tc_ok]
  refine spec_bind h.base fun base hb => read_step h ha hc hb hx hy _ (by simpa using hf.1) _ (fun e => by simp only [from_err, bind_tc_ok]) fun c z hz lz => ?_
  refine spec_bind (false_sums_spec h.laws _ (f := f.factors.deref) (by simpa using hf.2.1) (c := c.deref) (by simpa using hz) lf (by rw [ea]; omega) hl
    (by omega)) fun bad eb => ?_
  exact named_step ha hc bad (ea ▸ eb) _ (fun e => by simp only [from_err, bind_tc_ok]) (hg c z hz lz)

theorem parts_step [X : Ext] {aes} (A : Aes X aes) (h : Turn C I d v a W cache x y) (ho : IsOuter J o v.toSeen) {before} {l : Slice T}
    (hw : W.wait = .sum before) (hl : C.Are l.val before) :
    walk.parts.Walk.parts I J a d.v cache o l x ⦃ r a' c => Moves C v (onParts C v W before y) (either r) a' c ⦄ := by
  have H := h.toOnTest
  have ha := h.idle
  have hc := h.cache
  have hcap := cap_eq
  obtain ⟨hx, hy⟩ := h.answers
  obtain ⟨n0, n1, n2, n3, n4, en, eW, ek⟩ := ha.numbers
  have wait := h.ok.wait
  have ea : a.asked.val = W.asked := ha.1.2.2.2.2.2.1
  obtain ⟨k2, k3, k7, parts⟩ : asks.CUT.val = 2 ∧ asks.ROWS.val = 3 ∧ asks.PAIR.val = 7 ∧ asks.PARTS.val = 81 :=
    ⟨kinds.2.2.1, kinds.2.2.2.1, kinds.2.2.2.2.2.2.2.1, kinds.2.2.2.2.2.2.2.2.2.2⟩
  have at' : ∀ (i : Usize) (m : Usize), [n0, n1, n2, n3, n4][i.val]? = some m → Array.index_usize a.ask.n i = ok m := fun i m e => by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, en, e]
  simp only [hw, eW, List.getElem!_cons_zero, List.getElem!_cons_succ] at wait
  unfold walk.parts.Walk.parts walk.parts.Walk.form walk.parts.range onParts
  simp only [eW, List.getElem!_cons_zero, List.getElem!_cons_succ, at' 0#usize n0 rfl, at' 1#usize n1 rfl, at' 2#usize n2 rfl, at' 3#usize n3 rfl,
    at' 4#usize n4 rfl, bind_tc_ok]
  rcases wait with ⟨kd, all, hb, S, eS, hp, hz⟩ | ⟨kd, all, hb, hp, hz⟩ | ⟨kd, hF, hU, two, hb, hp, hz⟩
  · have n3' : ¬ a.ask.kind = asks.ROWS := fun e => by rw [e] at ek; omega
    have n7 : ¬ a.ask.kind = asks.PAIR := fun e => by rw [e] at ek; omega
    have sum := public_sum A H ha.1.1 hc ho (Array.make 3#usize [n0, n1, n2])
    simp only [show nats (Array.make 3#usize [n0, n1, n2]).val = [n0.val, n1.val, n2.val] by simp [nats], List.getElem!_cons_zero, List.getElem!_cons_succ,
      Option.mem_def.1 eS] at sum
    have ok : S.Ok C v.toSeen := (spec_imp_exists sum).choose_spec.2.2.1 S rfl
    have := ok.1
    simp only [ek, kd, n3', n7, Option.mem_def.1 eS, uncurry_apply_pair, bind_tc_ok, Nat.reduceEqDiff, if_false, ne_eq, not_false_eq_true, and_true,
      decide_false, Bool.or_false, Option.elim_some, decide_eq_true_eq]
    refine spec_bind (cuts_spec h.words n3 n4 hp (by omega)) fun ends e => spec_bind (count_spec' hp e _) fun n en' => ?_
    simp only [bind_assoc]
    step as ⟨g, eg⟩
    have rb : ∀ z : List (List R), z.length = y.length → ByRank v.P z := fun z lz => by rw [ByRank, lz, hy, all]
    have len := (cuts_facts hp).2.1
    split
    · next big =>
      have raw : ¬ n4.val - n3.val ≤ 81 := by scalar_tac
      simp only [bind_assoc]
      refine ones_spec h.laws n fun p q hf => ?_
      simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, ← en', if_neg raw, ek, kd]
      refine parts_middle H ha hc hx hy hf (by simp) hl (by rw [hy, all]; exact hb) _ fun c z hz' lz => ?_
      have := after_cut_spec A H ha hc ho en all eS (fun _ => ok) hp hz (ends := ends.deref) (by simpa using e) (reads := (alloc.vec.Vec.new Read).deref)
        (c := c.deref) (rb z lz) (by simp [raw]) (by simpa [raw, en'] using hz')
      simp only [if_neg raw, ← en'] at this
      exact spec_bind this fun ⟨_, _, _⟩ hm => (spec_ok _).2 hm
    next big =>
    have raw : n4.val - n3.val ≤ 81 := by scalar_tac
    simp only [bind_assoc]
    refine spec_bind sum ?_
    rintro ⟨r, known, c1⟩ ⟨h1, -, h3, h4⟩
    obtain ⟨s, rfl, hs⟩ : ∃ s, r = some s ∧ IsSum C s S := by cases h1; exact ⟨_, rfl, ‹_›⟩
    simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_assoc, h.plan]
    refine spec_bind (lanes_spec H.toOn hs ok n3 n4 hp.le hz) fun f hf => ?_
    simp only [bind_tc_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, if_pos raw, ek, kd, ← h.plan]
    simp only [h.plan]
    have ha' := ha.known h3
    refine h.plan ▸ parts_middle H ha' h4 hx hy hf (by simp) hl (by rw [hy, all]; exact hb) _ fun c z hz' lz => ?_
    have := after_cut_spec A H ha' h4 ho en all eS (fun _ => ok) hp hz (ends := ends.deref) (by simpa using e) (reads := f.reads.deref)
      (c := c.deref) (rb z lz) (by simpa [raw] using hf.2.2) (by simpa [raw] using hz')
    simp only [if_pos raw] at this
    exact spec_bind this fun ⟨_, _, _⟩ hm => (spec_ok _).2 hm
  · have := rows_under_cap H
    have e3 : a.ask.kind = asks.ROWS := UScalar.eq_of_val_eq (by omega)
    simp only [kd, e3, k3, if_true, uncurry_apply_pair, bind_tc_ok, ne_eq, not_true_eq_false, and_false, if_false, decide_true, Bool.or_true]
    refine spec_bind (cuts_spec h.words n0 n1 hp (by omega)) fun ends e => spec_bind (count_spec' hp e _) fun n en' => ?_
    simp only [bind_assoc]
    step
    refine ones_spec h.laws n fun p q hf => ?_
    simp only [bind_tc_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, ← en']
    refine parts_middle H ha hc hx hy hf (by simp) hl (by rw [hy, all]; exact hb) _ fun c z hz' lz => ?_
    have := after_rows_spec H ha hc hp hz (ends := ends.deref) (by simpa using e) (c := c.deref) (l := z) (by simpa [en'] using hz')
      (by rw [ByRank, lz, hy, all])
    simp only [← en'] at this
    simp only [e3, k3]
    exact spec_bind this fun ⟨_, _⟩ hm => (spec_ok _).2 hm
  · have n3' : ¬ a.ask.kind = asks.ROWS := fun e => by rw [e] at ek; omega
    have e7 : a.ask.kind = asks.PAIR := UScalar.eq_of_val_eq (by omega)
    have b32 : n0.val < 2 ^ 32 := by rw [← hU, ← ea]; scalar_tac
    have ec : (UScalar.cast .U32 n0).val = n0.val := by rw [UScalar.cast_val_eq]; simp; omega
    have few : (shared v.P n0.val).length < cap := ec ▸ (spec_imp_exists (shared_spec h.words h.facts (UScalar.cast .U32 n0))).choose_spec.2.2.2
    have lb : before.length = y.length := by rw [hy, hU, two, hb]
    simp only [ek, kd, n3', if_pos e7, uncurry_apply_pair, bind_tc_ok, Nat.reduceEqDiff, if_false, if_true, ne_eq, not_false_eq_true, and_true,
      decide_false, Bool.or_false, decide_eq_true_eq]
    refine spec_bind (cuts_spec h.words n1 n2 hp (by omega)) fun ends e => spec_bind (count_spec' hp e _) fun n en' => ?_
    simp only [bind_assoc]
    step as ⟨g, eg⟩
    have len := (cuts_facts hp).2.1
    split
    · next big =>
      have raw : ¬ n2.val - n1.val ≤ 81 := by scalar_tac
      simp only [bind_assoc]
      refine ones_spec h.laws n fun p q hf => ?_
      simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, ← en', if_neg raw, ek, kd]
      refine parts_middle H ha hc hx hy hf (by simp) hl lb _ fun c z hz' lz => ?_
      have := after_pair_spec H ha hc hF en hU two hp hz (ends := ends.deref) (by simpa using e) (c := c.deref) (by simpa [raw, en'] using hz') (by omega)
      simp only [if_neg raw, ← en'] at this
      exact spec_bind this fun ⟨_, _⟩ hm => (spec_ok _).2 hm
    next big =>
    have raw : n2.val - n1.val ≤ 81 := by scalar_tac
    simp only [bind_assoc, lift, bind_tc_ok]
    refine spec_bind (pair_weights_spec A H.toOn hc hF _ n1 n2 hp (ec ▸ hz)) ?_
    rintro ⟨_, c1⟩ ⟨h4, w, rfl, hw'⟩
    rw [ec] at hw'
    simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_assoc]
    refine spec_bind (fromElem_spec _ _ rfl n) fun p ep => ?_
    simp only [bind_tc_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, ← en', if_pos raw, ek, kd]
    refine parts_middle H ha h4 hx hy (f := ⟨p, w, .new _⟩) (lanes := []) ⟨by simp [ep, List.forall₂_iff_get], hw', rfl⟩
      (by simp [range'_length _ hz]; omega) hl lb _ fun c z hz' lz => ?_
    have := after_pair_spec H ha h4 hF en hU two hp hz (ends := ends.deref) (by simpa using e) (c := c.deref) (by simpa [raw, en'] using hz') (by omega)
    simp only [if_pos raw, ← en'] at this
    exact spec_bind this fun ⟨_, _⟩ hm => (spec_ok _).2 hm

end Refine.SeedEngineFirm.Dispute
