import Refine.MoulinMajority.Proof.Coordinator.Columns
import Refine.MoulinMajority.Proof.Open.Spec
open Common MoulinMajority
/-! # The tests after the commit point -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {l : Link G} {m : Party G → ByteBlame.Parts G} {g : group.Group} {c : wire.Field} {f : MoulinMajority.Field G}

/-- The bytes that the coordinator keeps of a spread: the symbols of all parties, each row of the form x. -/
def dueBytes (t : MoulinMajority.Task G) (x : Bool × ℕ) (d : Vals) : Bytes := t.partyList.flatMap fun j => MoulinMajority.pack [x] (codeword t.f d (G.point j))
/-- The bytes that the coordinator keeps after the field f, whose values opened as d. -/
def keptOf (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) (d : Vals) : Bytes := match f with | .batched _ x => dueBytes t (x.1, t.groups x.2) d | _ => []
/-- due holds the symbols of the values d that the round before spread, if any. The entries of this round have the form F. -/
def DueIs (t : MoulinMajority.Task G) (F : Form) (due : Bytes) : Option Vals → Prop
  | none => due = []
  | some d => ∃ x, F = [x] ∧ x.2 ≠ 0 ∧ due = dueBytes t x d ∧ ∀ e, cut (span x) (codeword t.f d e) = codeword t.f d e
theorem block_flatMap {α : Type} (φ : α → Bytes) {w : ℕ} : ∀ (s : List α), (∀ a ∈ s, (φ a).length = w) → ∀ i (hi : i < s.length),
    ((s.flatMap φ).drop (w * i)).take w = φ s[i]
  | a :: s, h, 0, _ => by simp [← h a (by simp)]
  | a :: s, h, i + 1, hi => by
    rw [List.getElem_cons_succ, ← block_flatMap φ s (fun b hb => h b (by simp [hb])) i (by simpa using hi), List.flatMap_cons,
      Nat.mul_succ, Nat.add_comm, ← h a (by simp), List.drop_append]
    simp
/-- The test against the symbols that are due. -/
theorem due_spec (hg : GroupIs g l.task) (hn : l.task.receivers = ∅) {cuts : Slice wire.Cut} {y : Party G → Bytes} (hc : RowsIn cuts.val l.task.partyList y)
    {F : Form} (hy : ∀ j ∈ l.task.partyList, ∃ v, y j = MoulinMajority.pack F v) (h24 : ∀ x ∈ F, x.2 < 2 ^ 24) {due : alloc.vec.Vec U8} {d : Option Vals}
    (hd : DueIs l.task F (bytes due.val) d) {found : select.Findings} (h0 : found.cheaters.val = []) {row k : Usize}
    (hr : row.val = due.val.length / cuts.val.length) (hk : k.val = if due.val = [] then 0 else cuts.val.length) :
    coordinator.consistent_loop0 ⟨0#usize, k⟩ g.kind g.old g.new g.f g.new_f g.k g.holders g.joining cuts due found row ⦃ r =>
      r = { found with cheaters := r.cheaters } ∧ nats r.cheaters.val =
        (l.task.partyList.filter fun j => ∃ e ∈ d, MoulinMajority.unpack F (y j) ≠ codeword l.task.f e (G.point j)).map G.point ⦄ := by
  have s := hg.sound; have mx := s.max; have lo := s.olds_le; have lp := s.olds_pos; have len := hc.length_eq
  unfold coordinator.consistent_loop0
  cases d with
  | none =>
    have e : due.val = [] := List.length_eq_zero_iff.1 (by rw [← bytes_length, show bytes due.val = [] from hd]; rfl)
    rw [if_pos e] at hk
    refine index_loop _ (fun _ r => r = found) _ _ _ _ (by simp) rfl (fun _ _ _ _ c => absurd c (by omega)) ?_
    rintro it it' _ e rfl
    simp only [coordinator.consistent_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simp [h0, nats]⟩
  | some z =>
    obtain ⟨x, rfl, hx, e, hz⟩ := hd
    have pieces : ∀ j ∈ l.task.partyList, (MoulinMajority.pack [x] (codeword l.task.f z (G.point j))).length = Form.size [x] := fun _ _ => Byte.pack_length ..
    have ld : due.val.length = Form.size [x] * l.task.partyList.length := by
      rw [← bytes_length, e, dueBytes, List.length_flatMap, List.map_congr_left pieces]; simp [Nat.mul_comm]
    have pos : 0 < Form.size [x] := by
      have := (width_le x.1).1; have := Nat.mul_pos (Nat.pos_of_ne_zero hx) this
      simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    have sz := size_le_six [x]
    have := h24 x (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at sz
    rw [if_neg fun c => by rw [c] at ld; exact absurd ld.symm (Nat.mul_pos pos (by omega)).ne', len] at hk
    rw [ld, len, Nat.mul_div_cancel _ (by omega)] at hr
    refine index_loop _ (fun p r => r = { found with cheaters := r.cheaters } ∧ nats r.cheaters.val =
      ((l.task.partyList.take p).filter fun j => ∃ e ∈ some z, MoulinMajority.unpack [x] (y j) ≠ codeword l.task.f e (G.point j)).map G.point) _ _ _ _ (by simp)
      ⟨rfl, by simp [h0, nats]⟩ ?_ ?_
    · rintro p it it' r hp n ⟨J1, J2⟩
      rw [hk] at hp
      have lr : r.cheaters.val.length ≤ p.val := by
        have := congrArg List.length J2
        rw [nats_length, List.length_map] at this
        exact this ▸ (List.length_filter_le ..).trans (by simp)
      have b1 : row.val * (p.val + 1) ≤ row.val * l.task.partyList.length := Nat.mul_le_mul_left _ hp
      have b2 : row.val * l.task.partyList.length ≤ 6 * 2 ^ 24 * 128 := Nat.mul_le_mul (by omega) lo
      have b3 := Nat.mul_add_one row.val p.val
      simp only [coordinator.consistent_loop0.body, n, bind_tc_ok]
      step as ⟨c, ec⟩
      subst ec
      refine spec_bind ((List.forall₂_iff_get.1 hc).2 p.val (by omega) hp) fun a ha => ?_
      simp only [List.get_eq_getElem] at ha
      refine spec_bind (Usize.mul_spec (x := row) (y := p) (by omega)) fun i3 e3 => ?_
      step as ⟨i4, e4⟩
      refine spec_bind (Usize.mul_spec (x := row) (y := i4) (by rw [e4]; omega)) fun i5 e5 => ?_
      rw [e4] at e5
      step as ⟨u, eu⟩
      have eu : bytes u.val = MoulinMajority.pack [x] (codeword l.task.f z (G.point l.task.partyList[p.val])) := by
        rw [eu, List.slice, bytes_take, bytes_drop, e, e3, show i5.val - row.val * p.val = row.val by omega, hr]
        exact block_flatMap _ _ pieces _ hp
      obtain ⟨v, ev⟩ := hy _ (List.getElem_mem hp)
      have same : bytes a.val = bytes u.val ↔ MoulinMajority.unpack [x] (y l.task.partyList[p.val]) = codeword l.task.f z (G.point l.task.partyList[p.val]) := by
        rw [ha, eu, ev, Byte.unpack_pack]
        exact ⟨fun c => by rw [← Byte.unpack_pack, c, Byte.unpack_pack, span_one, hz], fun c => by rw [← c, Byte.pack_cut]⟩
      rw [Code.slice_ne, bind_tc_ok, List.take_succ_eq_append_getElem hp, List.filter_append, List.map_append, ← J2]
      split
      · have : ¬ bytes a.val = bytes u.val := of_decide_eq_true ‹_›
        refine spec_bind (hg.point_party (j := l.task.partyList[p.val]) (List.mem_append_left _ (List.getElem_mem hp)) ?_) fun i6 e6 => ?_
        · rw [placeOf, parties_olds hn, good_olds.1.idxOf_getElem]
        step as ⟨v3, e3⟩
        refine ⟨_, rfl, by rw [J1], ?_⟩
        simp [e3, nats, e6, mt same.2 this]
      · have : bytes a.val = bytes u.val := not_not.1 fun c => ‹¬ _› (decide_eq_true c)
        exact (spec_ok _).2 ⟨_, rfl, J1, by simp [same.1 this]⟩
    · rintro it it' r n ⟨J1, J2⟩
      simp only [coordinator.consistent_loop0.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, J1, by rwa [List.take_of_length_le hk.ge] at J2⟩
/-- The last step keeps the symbols of a spread. -/
def keeping (c : wire.Field) (g : group.Group) (values : alloc.vec.Vec U8) :
    Result (core.result.Result (alloc.vec.Vec U8) coordinator.Failure × alloc.vec.Vec U8) := do
  let b ← wire.Route.Insts.CoreCmpPartialEqRoute.eq c.route .Spread
  if b then
    let s ← wire.Field.spread c g values.deref
    let v ← secret.Secret.Insts.CoreOpsDerefDeref.deref (alloc.vec.Vec.Insts.Moulin_coreSecretWipe moulin_majority.U8.Insts.ZeroizeDefaultIsZeroes) s
    let due ← alloc.slice.Slice.to_vec core.clone.CloneU8 v.deref
    ok (.Ok values, due)
  else ok (.Ok values, alloc.vec.Vec.new U8)
theorem keeping_spec (ok' : RoundOk l) (hf : f ∈ l.fields) (hc : FieldIs l c f) (hg : GroupIs g l.task) {F : Form} {j} (hF : valueForm l.task j f = F)
    {values : alloc.vec.Vec U8} {z : Vals} (hv : bytes values.val = MoulinMajority.pack F z) (hz : cut (Form.span F) z = z) : keeping c g values ⦃ r =>
      r.1 = .Ok values ∧ bytes r.2.val = keptOf l.task f z ⦄ := by
  unfold keeping
  rw [route_eq, bind_tc_ok, hc.route]
  split
  · obtain ⟨w, x, rfl⟩ : ∃ w x, f = .batched w x := by cases f <;> simp_all [routeOf]
    subst hF
    refine spec_bind (field_spread_spec ok' hf hc hg (z := z) (by rwa [deref_val])) fun s hs => ?_
    erw [secret_deref, bind_tc_ok]
    refine spec_bind (to_vec_any _ (fun _ => rfl) _) fun v ev => (spec_ok _).2 ⟨rfl, ?_⟩
    rw [ev, deref_val, hs, ← span_one, show cut (Form.span [x]) z = z from hz]; rfl
  · exact (spec_ok _).2 ⟨rfl, by cases f <;> first | rfl | simp_all [routeOf]⟩
theorem fit_cut (s : Sound l.task) {n : ℕ × ℕ} {w : Party G → Vals} (hw : ∀ j, cut n (w j) = w j) {a} (e : fit G.point l.task.parties l.task.f w = some a) :
    cut n (a 0) = a 0 :=
  (fit_unique ((point_injOn s.setup _).mono s.task.1) (fun j _ => (point_le s.setup j).2) (by have := f_bounds s.setup s.task; omega) e
    (c' := fun k => cut n (a k)) (fun j hj => by rw [curve_cut, ← fit_spec e j hj, hw]) 0 (Nat.zero_le _)).symm
/-- The test of fit on a vector in the half b. -/
theorem opening_spec {T : Type} {I : field.Scalar T} {b : Bool} [Fact (modulus b).Prime] {L : Laws I (modulus b)}
    (S : Side L b) {mk : alloc.vec.Vec T → decode.Column} (hm : ∀ v, Goods L v.val → ColIs b (mk v) (v.val.map fun a => (L.val a).val))
    (ok' : RoundOk l) (hf : f ∈ l.fields) (hc : FieldIs l c f) (hg : GroupIs g l.task) {n j} (hF : valueForm l.task j f = [(b, n)]) (hn : n < 2 ^ 24)
    {cuts : Slice wire.Cut} {y : Party G → Bytes} (hr : RowsIn cuts.val l.task.partyList y) (hy : ∀ j ∈ l.task.partyList, ∃ v, y j = MoulinMajority.pack [(b, n)] v)
    {found : select.Findings} (h0 : found.cheaters.val = []) (h1 : found.disputes.val = []) (h2 : found.silent.val = []) (due : alloc.vec.Vec U8)
    {cols : Usize → alloc.vec.Vec T → Result (alloc.vec.Vec decode.Column)}
    (hl : ∀ k rows, cols k rows = loop (fun (it, out) => columnsBody I mk cuts rows it out) (⟨0#usize, k⟩, alloc.vec.Vec.new _))
    {other} {go : alloc.vec.Vec T → Option (alloc.vec.Vec T) → Result _}
    (g0 : ∀ rows, go rows none = do
      let k ← rows.len / cuts.len
      let misfit ← cols k rows
      let e ← alloc.vec.Vec.is_empty Global misfit
      if e then keeping c g (alloc.vec.Vec.new U8) else do
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 g.old
        ok (core.result.Result.Err (coordinator.Failure.Found { found with misfit := some ⟨v, g.f, misfit⟩ }), due))
    (g1' : ∀ rows opened, go rows (some opened) = do
      let values ← pack.write_values I opened.deref
      let e ← alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new decode.Column)
      if e then keeping c g values else other) :
    (do let rows ← coordinator.rows I cuts
        let fit ← shamir.Fit.at_zero I g.old.deref g.f
        let o ← shamir.Fit.open I fit rows.deref
        go rows o) ⦃ r =>
      match fit G.point l.task.parties l.task.f fun j => MoulinMajority.unpack [(b, n)] (y j) with
      | none => ∃ u, r.1 = .Err (.Found u) ∧ Tells l.task u { misfit := some fun j => MoulinMajority.unpack [(b, n)] (y j) }
      | some a => ∃ v, r.1 = .Ok v ∧ bytes v.val = MoulinMajority.pack [(b, n)] (a 0) ∧ cut (Form.span [(b, n)]) (a 0) = a 0 ∧
          bytes r.2.val = keptOf l.task f (a 0) ⦄ := by
  let _ : moulin_core.Ext := ⟨0, 0, 0, 0, 0⟩
  have s := hg.sound; have mx := s.max; have lo := s.olds_le; have len := hr.length_eq
  obtain ⟨a1, -, a3, a4, a5⟩ := olds_facts s
  set w : Party G → Vals := fun j => MoulinMajority.unpack [(b, n)] (y j)
  have cw (j) : cut (span (b, n)) (w j) = w j := by rw [← span_one]; exact cut_unpack _ _ le_rfl
  have fits : (fit G.point l.task.parties l.task.f w).isSome ↔ FitsIn b l.task.parties l.task.f n w := by
    rw [fit_iff_halves (m := span (b, n)) fun j _ => (cw j).symm]
    cases b <;> simp [span, fitsIn_zero]
  refine spec_bind (rows_spec S mx hr lo hn fun j hj => by obtain ⟨v, e⟩ := hy j hj; rw [e, Byte.pack_length]) fun rows ⟨g1, g2⟩ => ?_
  refine spec_bind (points_Fit_at_zero_spec L g.old.deref g.f (by rw [deref_val, hg.old_length, hg.f]; omega)) fun ft hft => ?_
  rw [deref_val, show g.old.val.map (·.val) = l.task.partyList.map G.point from hg.old, hg.f] at hft
  refine spec_bind (open_rows (w := w) s.wide lo a4 hn (by simp) hft rows.deref (by rwa [deref_val]) (by rwa [deref_val])) fun o ⟨e, ho⟩ => ?_
  have A := atZero_open (h := b) (n := n) (w := w) s.setup a1 a3 a4
  have O := opened_of (L := L) (out := (· 0)) A.1 A.2 e ho
  rw [a5] at O
  cases o with
  | none =>
    have no : ¬ FitsIn b l.task.parties l.task.f n w := O.2
    rw [Option.not_isSome_iff_eq_none.1 (mt fits.1 no)]
    have lr : rows.val.length = n * l.task.partyList.length := by rw [← List.length_map L.val, g2, rowsL_length]
    rw [g0]
    step as ⟨k, ek⟩
    have ek : k.val = n := by
      rw [ek]; simp only [alloc.vec.Vec.len_val, Slice.len_val, alloc.vec.Vec.length, Slice.length, lr, len]; exact Nat.mul_div_cancel _ (by omega)
    rw [hl]
    refine spec_bind (columns_spec mx hm g1 g2 lo hn len ek) fun cols hcols => ?_
    step as ⟨e', he⟩
    have : cols.val ≠ [] := fun c => by
      have := hcols.length_eq; rw [c, List.length_range] at this; exact no (this ▸ fitsIn_zero)
    rw [if_neg (by simp [he, this]), vec_clone' _ fun _ => rfl, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, tells_misfit hg (y := { found with misfit := some ⟨g.old, g.f, cols⟩ }) h0 h1 h2 rfl hcols cw⟩
  | some v =>
    obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 (fits.2 O.1)
    have ca := fit_cut s cw ea
    rw [← span_one] at ca
    rw [ea, g1']
    refine spec_bind (S.write_spec (s := v.deref) (by rw [deref_val]; exact O.2 a (onCurve_of_fit ea _ _)) (by omega)) fun values hv => ?_
    step as ⟨e', he⟩
    rw [if_pos (by simp [he])]
    exact spec_mono (keeping_spec ok' hf hc hg hF hv ca) fun r hr => ⟨_, hr.1, hv, ca, hr.2⟩
/-- The tests on the first field f, which all parties send with one form F of one vector at most. -/
theorem consistent_spec (ok : RoundOk l) (hn : l.task.receivers = ∅) (hf : l.fields[0]? = some f) (hc : FieldIs l c f) (hg : GroupIs g l.task)
    (hv : isValued f) (hs : f.senders l.task = l.task.partyList) {F : Form} (hF : ∀ j, valueForm l.task j f = F) (h1 : F.length ≤ 1)
    (h24 : ∀ x ∈ F, x.2 < 2 ^ 24) {cuts : Slice wire.Cut} (hm : CutsAre l cuts.val m) {due : alloc.vec.Vec U8} {d : Option Vals}
    (hd : DueIs l.task F (bytes due.val) d) : coordinator.consistent c g cuts due ⦃ r =>
      let points (j : Party G) := MoulinMajority.unpack F (entryOf (m j) 0)
      let names := l.task.partyList.filter fun j => ∃ e ∈ d, points j ≠ codeword l.task.f e (G.point j)
      if names ≠ [] then ∃ y, r.1 = .Err (.Found y) ∧ Tells l.task y { blamed := names } else
      match fit G.point l.task.parties l.task.f points with
      | none => ∃ y, r.1 = .Err (.Found y) ∧ Tells l.task y { misfit := points }
      | some a => ∃ v, r.1 = .Ok v ∧ bytes v.val = MoulinMajority.pack F (a 0) ∧ cut (Form.span F) (a 0) = a 0 ∧
          bytes r.2.val = keptOf l.task f (a 0) ⦄ := by
  have s := hg.sound; have lp := s.olds_pos; have so := parties_olds hn; have mf := List.mem_of_getElem? hf
  have len : cuts.val.length = l.task.partyList.length := so ▸ hm.length
  have hr : RowsIn cuts.val l.task.partyList fun j => entryOf (m j) 0 :=
    (show List.Forall₂ (fun c j => MsgIs l j c (m j)) _ l.task.partyList from so ▸ id hm).imp fun c j h => h.entry_spec (List.length_pos_of_mem mf) rfl
  have hy (j) (hj : j ∈ l.task.partyList) : ∃ v, entryOf (m j) 0 = MoulinMajority.pack F v :=
    hF j ▸ ((hm.at (so ▸ hj)).2.1.entry_values hf (hs ▸ hj) hv).1
  obtain ⟨h0, sh⟩ : ∃ h : 0 < c.entry.val.length, List.Forall₂ FormIs c.entry.val[0].val F := by
    obtain ⟨j, ej⟩ : ∃ j, (partyList l.task)[0]? = some j := ⟨_, List.getElem?_eq_getElem (by rw [so]; omega)⟩
    obtain ⟨h, a⟩ := forall₂_at hc.entry ej
    exact ⟨h, forms_of_shapes (by rwa [shape_valued hv, hF] at a)⟩
  unfold coordinator.consistent select.Findings.Insts.CoreDefaultDefault.default
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step as ⟨row, er⟩
  step as ⟨e, he⟩
  have k : (if e = true then .ok 0#usize else .ok cuts.len : Result Usize) ⦃ k => k.val = if due.val = [] then 0 else cuts.val.length ⦄ := by
    split <;> refine (spec_ok _).2 ?_
    · rw [if_pos (List.isEmpty_iff.1 (he ▸ ‹_›))]; rfl
    · rw [if_neg fun c => ‹¬ _› (he ▸ List.isEmpty_iff.2 c)]; rfl
  refine spec_bind k fun k hk => spec_bind (due_spec hg hn hr hy h24 hd rfl (by simpa using er) hk) fun found ⟨f1, f2⟩ => ?_
  have d1 : found.disputes.val = [] := by rw [f1]; rfl
  have d2 : found.silent.val = [] := by rw [f1]; rfl
  step as ⟨e1, he1⟩
  split
  swap
  · have : found.cheaters.val ≠ [] := fun c => ‹¬ _› (he1 ▸ List.isEmpty_iff.2 c)
    refine (spec_ok _).2 ?_
    dsimp only
    rw [if_pos fun c => this (by rw [c] at f2; simpa [nats] using f2)]
    exact ⟨_, rfl, tells_names hg f2 (List.filter_subset_self _) d1 d2 (by rw [f1])⟩
  have c0 : found.cheaters.val = [] := List.isEmpty_iff.1 (he1 ▸ ‹_›)
  rw [c0] at f2
  simp only [if_neg (not_not.2 (List.map_eq_nil_iff.1 f2.symm))]
  step as ⟨v, ev⟩
  step as ⟨e2, he2⟩
  rw [← ev] at sh
  rcases F with _ | ⟨⟨b, n⟩, _ | _⟩
  · have v0 : v.val = [] := List.forall₂_nil_right_iff.1 sh
    rw [if_pos (by simp [he2, v0])]
    step as ⟨v1, ev1⟩
    step as ⟨e3, he3⟩
    rw [if_pos (by simp [he3, ev1, ← ev, v0])]
    step as ⟨e4, he4⟩
    rw [if_pos (by simp [he4])]
    obtain ⟨a, ea⟩ := fit_of_curve (x := G.point) (s := l.task.parties) (f := l.task.f) (l := fun j => MoulinMajority.unpack [] (entryOf (m j) 0)) (c := 0)
      fun j _ => by simp [curve]; rfl
    have ca := fit_cut s (n := Form.span []) (fun j => cut_unpack _ _ (by simp)) ea
    simp only [ea]
    exact spec_mono (keeping_spec ok mf hc hg (hF l.party) (values := alloc.vec.Vec.new U8) rfl ca) fun r hr => ⟨_, hr.1, rfl, ca, hr.2⟩
  · obtain ⟨x, v0, hx⟩ : ∃ x, v.val = [x] ∧ FormIs x (b, n) := by
      generalize v.val = u at sh; cases sh with | cons a r => cases r; exact ⟨_, rfl, a⟩
    have hn' := h24 (b, n) (by simp)
    rw [if_neg (by simp [he2, v0])]
    step as ⟨v1, ev1⟩
    obtain rfl : v1 = v := ev1.trans ev.symm
    step as ⟨x', ex⟩
    obtain rfl : x' = x := by simp [ex, v0]
    refine spec_bind fpLaws.modulus fun md hmd => ?_
    have mo : x'.modulus.val = modulus b := hx.2.2
    have : Fact (modulus false).Prime := inferInstanceAs (Fact Moulin.P.Prime)
    have : Fact (modulus true).Prime := inferInstanceAs (Fact q.Prime)
    cases b
    · rw [if_pos (UScalar.eq_of_val_eq (mo.trans hmd.symm))]
      exact opening_spec side_p col_p ok mf hc hg (hF l.party) hn' hr hy c0 d1 d2 due
        (cols := fun k rows => coordinator.consistent_loop2 ⟨0#usize, k⟩ cuts (alloc.vec.Vec.new _) rows) (fun _ _ => rfl) (fun _ => rfl) fun _ _ => rfl
    · rw [if_neg fun c => by rw [c, hmd] at mo; exact absurd mo (by decide)]
      step as ⟨v3, ev3⟩
      step as ⟨e3, he3⟩
      rw [if_neg (by simp [he3, ev3, ← ev, v0])]
      exact opening_spec side_q col_q ok mf hc hg (hF l.party) hn' hr hy c0 d1 d2 due
        (cols := fun k rows => coordinator.consistent_loop3 ⟨0#usize, k⟩ cuts (alloc.vec.Vec.new _) rows) (fun _ _ => rfl) (fun _ => rfl) fun _ _ => rfl
  · simp at h1
end Refine.Moulin.Coordinator
