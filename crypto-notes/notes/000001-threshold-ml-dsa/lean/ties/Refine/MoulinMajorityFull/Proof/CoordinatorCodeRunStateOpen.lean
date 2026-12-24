import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunState
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateFit
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
open Common MoulinMajority
open _root_.Rust MoulinMajority moulin_majority_full.coordinator.Relay.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {F : Type} {m : ℕ} [Fact m.Prime] {d : coordinator.Relay}
variable {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool} {x : Vals} {y : Party G → Vals} {count : ℕ}
open Finset
namespace AtRunState'
theorem halfRow_getD (zero : ∀ n, count ≤ n → x n = 0) (k) : (halfRow h x count).getD k 0 = h.get (x k) := by
  by_cases u : k < count
  · simp [halfRow, List.getD_eq_getElem?_getD, u]
  · rw [List.getD_eq_default _ _ (by simpa [halfRow] using u), zero k (by omega), h.zero]
theorem symbols_rows (S : Sided OpI L h q') (oth : ∀ n, h.other (x n)) (zero : ∀ n, count ≤ n → x n = 0) :
    symbolsL (halfRow h x count) (numL (t.partyList.map G.point)) t.f = rowsOf h t (fun j => codeword t.f x (G.point j)) (groupsN count t.f) := by
  simp only [symbolsL, rowsOf, numL, List.flatMap_map, halfRow_length]
  refine List.flatMap_congr fun j _ => List.map_congr_left fun g _ => ?_
  rw [weighL_take_drop_pow, (S.sym t.f x _ g oth).2]
  exact Finset.sum_congr rfl fun k _ => by rw [halfRow_getD zero]
theorem symbols_zero (S : Sided OpI L h q') (oth : ∀ n, h.other (x n)) (zero : ∀ n, count ≤ n → x n = 0) (e g) (hg : groupsN count t.f ≤ g) :
    codeword t.f x e g = 0 := by
  have := mt PointsSym.lt_groupsN.2 (not_lt.2 hg)
  refine S.ext _ _ (S.sym _ x e g oth).1 (zero count le_rfl ▸ oth count) ?_
  rw [(S.sym _ x e g oth).2, h.zero]
  exact Finset.sum_eq_zero fun k _ => by rw [zero _ (by omega), h.zero, mul_zero]
theorem rows_eq (S : Sided OpI L h q') {a b : Vals} {g} (oa : ∀ n, h.other (a n)) (ob : ∀ n, h.other (b n)) (za : ∀ n, g ≤ n → a n = 0)
    (zb : ∀ n, g ≤ n → b n = 0) : (∀ k < g, h.get (a k) = h.get (b k)) ↔ a = b :=
  ⟨fun u => funext fun k => if c : k < g then S.ext _ _ (oa k) (ob k) (u k c) else by rw [za k (by omega), zb k (by omega)], fun e _ _ => e ▸ rfl⟩
theorem rowsOf_get {g p k} (hp : t.partyList[p]? = some j) (hk : k < g) : (rowsOf h t y g)[g * p + k]? = some (h.get (y j k)) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  have := congrArg (·.getD p 0) (colL_rowsOf h t y hk)
  have l : g * p + k < (rowsOf h t y g).length := by
    rw [rowsOf_length]; have : g * (p + 1) ≤ g * t.partyList.length := Nat.mul_le_mul_left _ lt
    rw [Nat.mul_succ] at this; omega
  simp only [colL, rowsOf_length, Nat.mul_div_cancel_left _ (show 0 < g by omega), List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range lt, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem l, Option.map_some, Option.getD_some] at this
  rw [List.getElem?_eq_getElem l, this]
variable [X : Rust.Ext]
omit X in
theorem differs_spec (L : Laws OpI.fieldScalarInst m) (a b : Slice F) (first len : Usize) (ha : first.val + len.val ≤ a.val.length)
    (hb : first.val + len.val ≤ b.val.length) : open.differs OpI.fieldScalarInst a b first len ⦃ r =>
      r = true ↔ ∃ k < len.val, a.val[first.val + k]? ≠ b.val[first.val + k]? ⦄ := by
  have := a.property
  unfold open.differs
  step as ⟨i1, e1⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨ea, e2⟩
  step as ⟨i3, e3⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨eb, e4⟩
  rw [show (ea != eb) = false by simp [UScalar.eq_of_val_eq (e2.trans e4.symm)]]
  unfold open.differs_loop
  refine Plan.span_loop _ (fun k r => r = true ↔ ∃ i < k - first.val, a.val[first.val + i]? ≠ b.val[first.val + i]?) _ _ _ _ (by omega) (by simp) ?_ ?_
  · intro k it it' r h1 h2 nx hr
    have st : (∃ i < k.val + 1 - first.val, a.val[first.val + i]? ≠ b.val[first.val + i]?) ↔
        (∃ i < k.val - first.val, a.val[first.val + i]? ≠ b.val[first.val + i]?) ∨ a.val[k.val]? ≠ b.val[k.val]? := by
      rw [show k.val + 1 - first.val = k.val - first.val + 1 by omega, Nat.exists_lt_succ_right, show first.val + (k.val - first.val) = k.val by omega]
    simp only [open.differs_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    split
    · rename_i u; exact (spec_ok _).2 ⟨rfl, by rw [st]; simp [hr.1 u]⟩
    · rename_i u
      step as ⟨p, ep⟩
      step as ⟨p', ep'⟩
      refine spec_bind (L.ne p p') fun z ez => ?_
      have e : a.val[k.val]? ≠ b.val[k.val]? ↔ p ≠ p' := by
        rw [List.getElem?_eq_getElem (show k.val < a.val.length by omega), List.getElem?_eq_getElem (show k.val < b.val.length by omega), ep, ep']; simp
      split <;> rename_i w <;> refine (spec_ok _).2 ⟨rfl, ?_⟩ <;> rw [st, e, ← ez, ← hr] <;> simp [u, w]
  · intro it r nx hr
    simp only [open.differs_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rwa [e2, Nat.add_sub_cancel_left] at hr
end AtRunState'
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
variable [X : Rust.Ext]
theorem meet_spec (S : Sided OpI L h q') (hc : QuorumFits d.quorum.val t) (listed values : Slice F) (gl : Goods L listed.val) (gv : Goods L values.val)
    (el : listed.val.map L.val = rowsOf h t y (groupsN count t.f)) (ev : values.val.map L.val = halfRow h x count)
    (oy : ∀ j n, h.other (y j n)) (zy : ∀ j n, groupsN count t.f ≤ n → y j n = 0) (ox : ∀ n, h.other (x n)) (zx : ∀ n, count ≤ n → x n = 0)
    (few : count < 2 ^ 22) (pos : count ≠ 0) (none' : d.found.cheaters.val.length ≤ 128) :
    Moulin_majority_fullOpenOpener.meet OpI.fieldScalarInst d listed values ⦃ r d' =>
      let names := t.partyList.filter fun j => y j ≠ codeword t.f x (G.point j)
      r = (if names = [] then .Ok () else .Err .BadMessage) ∧ d' = { d with found := d'.found } ∧
        toldOf d'.found = { toldOf d.found with blamed := (toldOf d.found).blamed ++ names.map G.point } ⦄ := by
  have hf := f_lt_olds hc.batch.1
  have n128 := Out.few hc
  have big := Out.wide hc.wide
  have vl : values.val.length = count := by simpa [halfRow_length] using congrArg List.length ev
  set g := groupsN count t.f with eg
  have g0 : 0 < g := PointsSym.lt_groupsN.2 (by omega)
  have gle : g ≤ count := by
    by_contra u; have := PointsSym.lt_groupsN.1 (show count < groupsN count t.f by omega); nlinarith
  have ll : listed.val.length = g * t.partyList.length := by simpa [rowsOf_length] using congrArg List.length el
  have top : g * t.partyList.length ≤ 2 ^ 22 * 128 := Nat.mul_le_mul (by omega) n128
  have ol := old_length hc.is
  unfold Moulin_majority_fullOpenOpener.meet
  simp only [plain, bind_tc_ok]
  refine spec_bind (points_symbols_spec L values d.quorum.val.old.deref d.quorum.val.f gv (by rw [hc.is.f]; omega)
    (by rw [Plan.deref_val, ol, vl, hc.is.f, ← eg, mul_comm]; omega)) fun due ⟨gd, ed⟩ => ?_
  rw [Plan.deref_val, hc.is.old, hc.is.f, ev, symbols_rows S ox zx, ← eg] at ed
  have dl : (alloc.vec.Vec.val due).length = g * t.partyList.length := by simpa [rowsOf_length] using congrArg List.length ed
  refine spec_bind (points_groups_spec values.len d.quorum.val.f (by rw [hc.is.f]; omega)) fun len e => ?_
  have e : len.val = g := by rw [e, hc.is.f, eg, ← vl]; rfl
  let P (j : Party G) : Bool := decide (y j ≠ codeword t.f x (G.point j))
  refine then_at (fun w => nats w.val = (t.partyList.filter P).map t.partyList.idxOf) ?_ fun w ew => ?_
  · unfold Moulin_majority_fullOpenOpener.meet_loop
    refine loop.spec_decr_nat (fun z => t.partyList.length - z.2.val) (fun z => z.2.val ≤ t.partyList.length ∧ z.1.val.length ≤ z.2.val ∧
      nats z.1.val = ((t.partyList.take z.2.val).filter P).map t.partyList.idxOf) _ _ _ ?_ ⟨by simp, by simp, rfl⟩
    rintro ⟨w, p⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have mp : len.val * p.val ≤ g * t.partyList.length := e ▸ Nat.mul_le_mul_left _ a1
    simp only [Moulin_majority_fullOpenOpener.meet_loop.body, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨i1, e1⟩
    by_cases c : p.val < t.partyList.length
    · have up : len.val * p.val + len.val ≤ g * t.partyList.length := by rw [← Nat.mul_succ, e]; exact Nat.mul_le_mul_left _ c
      rw [if_pos (by scalar_tac)]
      step as ⟨i2, e2⟩
      rw [if_pos (by scalar_tac)]
      step as ⟨i4, e4⟩
      refine spec_bind (differs_spec L listed due.deref i4 len (by omega) (by rw [Plan.deref_val]; omega)) fun b eb => ?_
      have at' : t.partyList[p.val]? = some t.partyList[p.val] := List.getElem?_eq_getElem c
      have eP : b = P t.partyList[p.val] := by
        refine Bool.eq_iff_iff.2 (eb.trans ?_)
        simp only [P, decide_eq_true_eq, ne_eq]
        rw [← rows_eq S (oy _) (fun n => (S.sym _ x _ n ox).1) (zy _) (symbols_zero S ox zx _), Plan.deref_val, e4, e]
        push Not
        refine exists_congr fun k => and_congr_right fun hk => not_congr ?_
        have u1 := rowsOf_get (h := h) (y := y) at' hk
        have u2 := rowsOf_get (h := h) (y := fun j => codeword t.f x (G.point j)) at' hk
        rw [← el, List.getElem?_map] at u1
        rw [← ed, List.getElem?_map] at u2
        obtain ⟨v1, b1, c1⟩ := Option.map_eq_some_iff.1 u1
        obtain ⟨v2, b2, c2⟩ := Option.map_eq_some_iff.1 u2
        rw [b1, b2, ← c1, ← c2, Option.some_inj]
        exact ⟨fun z => z ▸ rfl, L.inj (gl _ (List.mem_of_getElem? b1)) (gd _ (List.mem_of_getElem? b2))⟩
      have tk : t.partyList.take (p.val + 1) = t.partyList.take p.val ++ [t.partyList[p.val]] := List.take_succ_eq_append_getElem c
      have ix : t.partyList.idxOf t.partyList[p.val] = p.val := (olds_nodup t).idxOf_getElem _ _
      refine then_at (fun w' => w'.val.length ≤ p.val + 1 ∧ nats w'.val = ((t.partyList.take (p.val + 1)).filter P).map t.partyList.idxOf) ?_ fun w' ⟨b1, b2⟩ => ?_
      · rw [tk, List.filter_append, List.map_append, ← a3, List.filter_singleton, ← eP]
        cases b
        · exact (spec_ok _).2 ⟨by omega, by simp⟩
        · simp only [if_true]; step as ⟨w', ew'⟩; simp [ew', nats, ix]; omega
      · step as ⟨p', ep⟩
        exact ⟨by omega, by omega, by rw [ep]; exact b2, by omega⟩
    · have : p.val = t.partyList.length := by omega
      rw [if_neg (by rw [this, e] at e1; scalar_tac)]
      exact (spec_ok _).2 (a3.trans (by rw [this, List.take_length]))
  · refine spec_bind (name_spec hc w.deref (l := t.partyList.filter P) (List.filter_subset_self _) (by simpa using ew)
      (by have := List.length_filter_le P t.partyList; omega)) fun d' k => ?_
    have em : w.val.isEmpty = decide (t.partyList.filter P = []) := by
      have := congrArg List.length ew
      cases u : t.partyList.filter P <;> cases u' : w.val <;> simp_all [nats]
    simp only [alloc.vec.Vec.is_empty, holds, bind_tc_ok, em, decide_eq_true_eq]
    split_ifs with z <;> exact (spec_ok _).2 ⟨by simp only [P] at z; simp [z], k⟩
theorem append_spec (S : Sided OpI L h q') (hw : System.Platform.numBits = 64) (out : alloc.vec.Vec F) (s : Slice U8) (hs : s.val.length = Form.size [(q', count)])
    (few : count < 2 ^ 22) (room : out.val.length + count ≤ Usize.max) : open.append OpI.fieldScalarInst out s ⦃ r =>
      ∃ l, r.val = out.val ++ l ∧ Goods L l ∧ l.map L.val = halfRow h (_root_.MoulinMajority.unpack [(q', count)] (bytes s.val)) count ⦄ := by
  obtain ⟨b, hB, eb⟩ := S.bits
  have big := Out.wide hw
  have w : width q' ≤ 44 ∧ 0 < width q' := by unfold width; split_ifs <;> omega
  have : count * width q' ≤ 2 ^ 22 * 44 := Nat.mul_le_mul few.le w.1
  unfold open.append
  refine spec_bind (Bits.read_values_spec L hB (by omega) (by omega) s (by rw [hs, Bits.size_one]; omega)) fun v ⟨gv, ev⟩ => ?_
  rw [eb, hs, Bits.count_of_size, S.taken _ _ (by simpa [bytes] using hs)] at ev
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have vl : v.val.length = count := by simpa [halfRow_length] using congrArg List.length ev
  exact spec_mono (pts_secret_extend_spec _ S.copy out v.deref (by simpa [vl] using room)) fun r e => ⟨v.val, by simpa using e, gv, ev⟩
theorem held_rows (S : Sided OpI L h q') (hc : QuorumFits c t) (held : Slice (alloc.vec.Vec U8)) {e : Party G → Bytes} (eh : owned held.val = t.partyList.map e)
    (len : ∀ j ∈ t.partyList, (e j).length = Form.size [(q', count)]) (few : count < 2 ^ 22) (start : alloc.vec.Vec F) (s0 : start.val = []) :
    Moulin_majority_fullOpenOpener.spread_rows_loop OpI.fieldScalarInst ⟨0#usize, held.len⟩ held start ⦃ r =>
      Goods L (alloc.vec.Vec.val r) ∧ (alloc.vec.Vec.val r).map L.val = rowsOf h t (fun j => _root_.MoulinMajority.unpack [(q', count)] (e j)) count ⦄ := by
  have n128 := Out.few hc
  have big := Out.wide hc.wide
  have hl : held.val.length = t.partyList.length := by simpa [owned] using congrArg List.length eh
  unfold Moulin_majority_fullOpenOpener.spread_rows_loop
  refine Plan.span_loop _ (fun k r => Goods L (alloc.vec.Vec.val r) ∧ (alloc.vec.Vec.val r).length = count * k ∧ (alloc.vec.Vec.val r).map L.val =
    (t.partyList.take k).flatMap fun j => halfRow h (_root_.MoulinMajority.unpack [(q', count)] (e j)) count) _ _ _ _ (by simp) ⟨by simp [s0, Goods], by simp [s0], by simp [s0]⟩ ?_ ?_
  · rintro k it it' r _ hk nx ⟨a1, a2, a3⟩
    have hk : k.val < t.partyList.length := by simpa [hl] using hk
    simp only [Moulin_majority_fullOpenOpener.spread_rows_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, ev⟩
    have ee : bytes v.val = e t.partyList[k.val] := by simpa [owned, ev, hl, hk] using congrArg (·[k.val]?) eh
    have : count * k.val ≤ 2 ^ 22 * 128 := Nat.mul_le_mul few.le (by omega)
    refine spec_bind (append_spec S hc.wide r v.deref (by simpa [← ee, bytes] using len _ (List.getElem_mem hk)) few (by omega)) fun r' ⟨l, b1, b2, b3⟩ => ?_
    rw [Plan.deref_val, ee] at b3
    refine (spec_ok _).2 ⟨rfl, fun z u => (List.mem_append.1 (b1 ▸ u)).elim (a1 z) (b2 z), ?_, ?_⟩
    · have := congrArg List.length b3; simp only [List.length_map, halfRow_length] at this
      rw [b1, List.length_append, a2, this, Nat.mul_succ]
    · rw [b1, List.map_append, a3, b3, List.take_succ_eq_append_getElem hk, List.flatMap_append]; simp
  · rintro it r nx ⟨a1, -, a3⟩
    simp only [Moulin_majority_fullOpenOpener.spread_rows_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨a1, by rw [a3, show held.len.val = t.partyList.length by simp [hl], List.take_length]; rfl⟩
omit X in
theorem AtRunState'.flat_range {α} (s : ℕ) (f : ℕ → ℕ → α) : ∀ g, ((List.range g).flatMap fun a => (List.range (s + 1)).map (f · a)) =
    (List.range (g * (s + 1))).map fun k => f (k % (s + 1)) (k / (s + 1))
  | 0 => by simp
  | g + 1 => by
    rw [List.range_succ (n := g), List.flatMap_append, flat_range s f g, Nat.succ_mul, List.range_add (n := g * (s + 1)), List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine congrArg _ (List.map_congr_left fun k u => ?_)
    have := List.mem_range.1 u
    simp only [Function.comp, Nat.mul_comm g, Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div (Nat.succ_pos s), Nat.div_eq_of_lt this, add_zero]
theorem runState_opened (S : Sided OpI L h q') (hc : QuorumFits d.quorum.val t) (sy : open.Symbols F) (listed : alloc.vec.Vec F) (gl : Goods L listed.val)
    (gv : Goods L (alloc.vec.Vec.val sy.values)) (el : listed.val.map L.val = rowsOf h t y (groupsN count t.f))
    (ev : (alloc.vec.Vec.val sy.values).map L.val = halfRow h x count) (ec : sy.count.val = count)
    (oy : ∀ j n, h.other (y j n)) (zy : ∀ j n, groupsN count t.f ≤ n → y j n = 0) (ox : ∀ n, h.other (x n)) (zx : ∀ n, count ≤ n → x n = 0)
    (few : count < 2 ^ 22) (pos : count ≠ 0) (none' : d.found.cheaters.val.length ≤ 128) :
    open.Symbols.opened OpI Moulin_majority_fullOpenOpener sy d listed ⦃ r d' =>
      let names := t.partyList.filter fun j => y j ≠ codeword t.f x (G.point j)
      d' = { d with found := d'.found } ∧ toldOf d'.found = { toldOf d.found with blamed := (toldOf d.found).blamed ++ names.map G.point } ∧
      if names = [] then ∃ c v, fit G.point t.parties t.f y = some c ∧ r = .Ok v ∧ Goods L v.val ∧
        v.val.map L.val = halfRow h (fun k => c (k % (t.f + 1)) (k / (t.f + 1))) count else r = .Err .BadMessage ⦄ := by
  have hf := f_lt_olds hc.batch.1
  have n128 := Out.few hc
  have big := Out.wide hc.wide
  unfold open.Symbols.opened
  simp only [Moulin_majority_fullPrepRunning.quorum, plain, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (meet_spec S hc listed.deref _ (by simpa using gl) (by simpa using gv) (by simpa using el) (by simpa using ev) oy zy ox zx few pos
    none') ?_
  rintro ⟨r, d'⟩ ⟨er, k1, k2⟩
  by_cases z : (t.partyList.filter fun j => y j ≠ codeword t.f x (G.point j)) = []
  swap
  · rw [if_neg z] at er; subst er
    simp only [plain, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨k1, k2, by rw [if_neg z]⟩
  rw [if_pos z] at er; subst er
  obtain ⟨c, ec'⟩ : ∃ c, fit G.point t.parties t.f y = some c := Option.isSome_iff_exists.1 (fit_isSome.2 ⟨_, fun j u =>
    show _ = codeword t.f x (G.point j) by simpa using List.filter_eq_nil_iff.1 z j (olds_mem.2 u)⟩)
  set g := groupsN count t.f with eg
  have gle : g ≤ count := by
    by_contra u; have := PointsSym.lt_groupsN.1 (show count < groupsN count t.f by omega); nlinarith
  have cov : count ≤ g * (t.f + 1) := by
    by_contra u; have := PointsSym.lt_groupsN.2 (show (t.f + 1) * g < count by rw [mul_comm]; omega); omega
  have ll : listed.val.length = g * t.partyList.length := by simpa [rowsOf_length] using congrArg List.length el
  have top : g * t.partyList.length ≤ 2 ^ 22 * 128 := Nat.mul_le_mul (by omega) n128
  have hold : d.quorum.val.old.deref.val.map (fun x => x.val) = t.partyList.map G.point := by simpa using hc.is.old
  have hol : d.quorum.val.old.deref.val.length = t.partyList.length := by simpa using congrArg List.length hold
  have hf1 := hc.is.f
  simp only [plain, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (points_Fit_coefficients_spec L d.quorum.val.old.deref d.quorum.val.f (by omega) (by omega)) fun ft e => ?_
  rw [hold, hf1] at e
  have s1 : ft.parties.val = t.partyList.length := by rw [e.1]; simp [FitL.coefficients, FitL.new]
  have s2 : ft.weights.val.length ≤ t.partyList.length := by
    have := congrArg List.length e.2.2.1
    simp only [List.length_map] at this
    rw [this]
    simp only [FitL.coefficients, FitL.new, List.length_append, coefL, List.length_range, List.length_map, List.length_drop, numL]
    omega
  have s3 : ft.opens.val = t.f + 1 := by rw [e.2.1]; simp only [FitL.coefficients, FitL.new, coefL, List.length_map, List.length_range]
  refine spec_bind (points_Fit_read_spec L ft _ e listed.deref (by simpa using gl) (by omega) (by omega) (by omega)
    (by rw [Plan.deref_val, s1, ll, Nat.mul_div_cancel _ (show 0 < t.partyList.length by omega)]) (by rw [Plan.deref_val]; omega)
    (by rw [Plan.deref_val, ll]; exact (Nat.mul_le_mul top (s2.trans n128)).trans (by omega))) ?_
  rintro ⟨values, misfit⟩ ⟨g1, g2, g3⟩
  rw [Plan.deref_val, el] at g2 g3
  have mn : misfit = none := Option.map_eq_none_iff.1 (g3.trans ((land_coef_none h hc.ok hc.batch.1 oy zy).2 (by rw [ec']; rfl)))
  subst mn
  have vv := g2.trans (land_coef_values h hc.ok hc.batch.1 oy ec')
  rw [flat_range t.f fun r a => h.get (c r a)] at vv
  simp only [core.option.Option.is_none, Option.isNone_none, moulin_majority_full.check, holds, plain, bind_tc_ok, if_true, uncurry_apply_pair, alloc.vec.Vec.truncate,
    spec_ok]
  refine ⟨k1, k2, ?_⟩
  rw [if_pos z]
  refine ⟨c, _, ec', rfl, fun a u => g1 a (List.mem_of_mem_take (by simpa using u)), ?_⟩
  dsimp only at vv
  rw [show (alloc.vec.Vec.from (values.val.take sy.count.val) _).val = values.val.take sy.count.val by simp, List.map_take, vv, ec, halfRow, ← List.map_take, List.take_range, min_eq_left cov]
end Refine.MoulinMajorityFull.Coordinator
