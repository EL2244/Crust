import Refine.MoulinMajorityFull.Proof.AuditCoordinator
import Refine.MoulinMajorityFull.Proof.AuditLaws
open Common MoulinMajority MoulinMajority.Packed
open _root_.Rust moulin_majority_full.coordinator moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}
structure Audits (D : RunState G) (c : quorum.Quorum) (first told : Received) : Prop where
  group : QuorumIs c D.l.task
  nonce : ∀ i : Usize, i.val < #D.l.task.rounders → first.entry 0#usize i ⦃ x =>
    bytes x.val = ((D.past.getD 0 {}).common.drop (64 * i.val)).take 64 ⦄
  hashes : Received.impl.held first 1#usize ⦃ h => owned h.val = (D.past.getD 0 {}).held.getD 1 [] ⦄
  seeds : Received.impl.held told 1#usize ⦃ h => owned h.val = (D.past.getD 3 {}).held.getD 1 [] ⦄
  rows : Received.impl.held told 2#usize ⦃ h => owned h.val = (D.past.getD 3 {}).held.getD 2 [] ⦄
  hashes_length : ∀ i ∈ D.l.task.rounders, ((D.past.getD 0 {}).entry D.l.task 1 i).length = 192 * D.l.task.candidates
  seeds_length : ∀ i ∈ D.l.task.rounders, ((D.past.getD 3 {}).entry D.l.task 1 i).length = 64 * D.l.task.audits
  rows_count : ((D.past.getD 3 {}).held.getD 2 []).length = #D.l.task.parties
  rows_length : ∀ e ∈ ((D.past.getD 3 {}).held.getD 2 []).take #D.l.task.signers, e.length = 335

omit X in
theorem places_filter {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) (p : ι → Bool) : ∀ {R : ℕ}, R ≤ l.length →
    ((l.take R).filter p).map l.idxOf = (List.range R).filter fun i => l[i]?.elim false p
  | 0, _ => by simp
  | R + 1, h => by
    rw [List.take_add_one, List.range_succ, List.filter_append, List.filter_append, List.map_append, places_filter hl p (by omega),
      List.getElem?_eq_getElem (show R < l.length by omega)]
    cases e : p l[R] <;> simp [e, List.getElem?_eq_getElem (show R < l.length by omega), hl.idxOf_getElem]
omit X in
theorem rounders_take (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) : t.rounders.sort (· ≤ ·) = t.partyList.take #t.rounders := by
  rw [rounders_card hG ht, Task.rounders, Task.partyList]
  exact (List.toFinset_sort _ ((sort_nodup _ _).sublist (List.take_sublist _ _))).2 ((pairwise_sort _ _).sublist (List.take_sublist _ _))
omit X in
theorem told_halves (e : Bytes) : (∀ n < 40, (MoulinMajority.unpack [(false, 40), (true, 40)] e n).1 = readP ((e.drop 0).take 220) n ∧
    (MoulinMajority.unpack [(false, 40), (true, 40)] e n).2 = readQ ((e.drop 220).take 115) n) ∧ ∀ n ≥ 40, MoulinMajority.unpack [(false, 40), (true, 40)] e n = 0 := by
  have s1 : Form.size [(false, 40)] = 220 := by decide
  have s2 : Form.size [(true, 40)] = 115 := by decide
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp [readP, readQ, MoulinMajority.unpack, cat, span, s1, s2, hn, List.take_take]
  · simp [MoulinMajority.unpack, cat, span, Nat.not_lt.2 hn, Prod.ext_iff]
omit X in
theorem rowsL_congr {ι κ K : Type} (l : List ι) (g : ι → κ) {v : κ → ℕ → K} {w : ι → ℕ → K} (h : ∀ j, ∀ n < 40, v (g j) n = w j n) :
    rowsL (l.map g) v = rowsL l w := by
  rw [rowsL, List.flatMap_map, rowsL]
  exact List.flatMap_congr fun j _ => List.map_congr_left fun n hn => h j n (List.mem_range.1 hn)
omit X in
theorem tab_of_map {F : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {l : List F} {n f} (hg : ∀ x ∈ l, L.good x)
    (h : l.map L.val = (List.range n).map f) : Tab (Is L) l n f := by
  have e : l.length = n := by simpa using congrArg List.length h
  refine ⟨e, fun i hi => ⟨hg _ (List.getElem_mem _), ?_⟩⟩
  simpa [hi, e ▸ hi] using congrArg (·[i]?) h

open Classical in
theorem test_spec {D : RunState G} (hG : G.Ok) (ht : D.l.task.Ok) (hK : D.l.task.attempts ≠ 0) (hA : D.l.audited = D.drawn.audited) {d : audit.Drawn}
    (hd : DrawnIs d D.l.task D.drawn.audited D.drawn.rows) (desk : coordinator.Relay) (on : audit.Rounding) (first told : Received)
    (h : Audits D desk.quorum.val first told) (ho : RoundingIs on D.l.task D.l.sid D.l.ditherSalt)
    (dy : Slice field.Fq) (hy : Tab IsQ dy.val (2816 * D.l.task.candidates) D.dy) {Named : List ℕ → coordinator.Relay → Prop}
    (names : ∀ s : Slice Usize, (∀ x ∈ s.val, x.val < #D.l.task.rounders) → s.val.length ≤ 128 →
      desk.name s ⦃ e => e.quorum = desk.quorum ∧ Named (nats s.val) e ⦄) :
    d.test desk on first dy told ⦃ r => let names := (D.l.task.rounders.sort (· ≤ ·)).filter (failsAt X.toTables D)
      Named (names.map D.l.task.partyList.idxOf) r.2 ∧
        r.1 = if names = [] ∧ PassesAt X.toTables D then .Ok () else .Err (.Failed .AuditedRounding) ⦄ := by
  have nd : D.l.task.partyList.Nodup := sort_nodup _ _
  have len : D.l.task.partyList.length = #D.l.task.parties := length_sort _
  have hR : #D.l.task.rounders ≤ D.l.task.partyList.length := by have := f_bounds hG ht; rw [rounders_card hG ht]; omega
  have hK' : #D.l.audited = D.l.task.audits := hA ▸ hd.card
  have hK0 : D.l.task.audits ≠ 0 := by unfold Task.audits; split <;> omega
  replace hd := hd.toDrawnOf
  have mem (p) (hp : p < #D.l.task.rounders) : D.l.task.partyList[p] ∈ D.l.task.rounders := by
    rw [← mem_sort (· ≤ ·), rounders_take hG ht]; exact List.mem_take_iff_getElem.2 ⟨p, by omega, rfl⟩
  have entry (c : Cargo) (n p) (hp : p < D.l.task.partyList.length) : c.entry D.l.task n D.l.task.partyList[p] = (c.held.getD n []).getD p [] := by
    rw [Cargo.entry, nd.idxOf_getElem]
  have aud {c : Cargo} {s : Slice (alloc.vec.Vec U8)} {k} (hk : k ≠ 0) (e : owned s.val = c.held.getD 1 [])
      (hl : ∀ i ∈ D.l.task.rounders, (c.entry D.l.task 1 i).length = 64 * k) : Audited s #D.l.task.rounders k ((c.held.getD 1 []).getD · []) := by
    intro p hp
    have l := hl _ (mem p hp)
    rw [entry _ _ _ (by omega), ← e] at l
    have : p < s.val.length := by
      by_contra c
      rw [List.getD_eq_default _ _ (by simp [owned]; omega)] at l
      simp at l; omega
    exact ⟨this, by rw [← e]; simp [owned, this], e ▸ l⟩
  have old : nats desk.quorum.val.old.val = D.l.task.partyList.map G.point := h.group.old
  unfold audit.Drawn.test
  refine spec_bind h.seeds fun seeds hs => spec_bind h.rows fun rows hw => ?_
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have hs := aud hK0 hs h.seeds_length
  step with failing_spec hd (rounders_of h.group hG ht) first seeds hs (nonce := fun i => ((D.past.getD 0 {}).common.drop (64 * i)).take 64) h.nonce
    (spec_mono h.hashes fun s e => aud (by omega) e fun i hi => by rw [h.hashes_length i hi, Task.candidates]; omega) as ⟨named, hn'⟩
  have en : nats named.val = ((D.l.task.rounders.sort (· ≤ ·)).filter (failsAt X.toTables D)).map D.l.task.partyList.idxOf := by
    rw [hn', rounders_take hG ht, places_filter nd _ hR]
    refine List.filter_congr fun p hp => ?_
    have hp := List.mem_range.1 hp
    rw [List.getElem?_eq_getElem (by omega), Option.elim_some, Option.elim_some, Bool.eq_iff_iff, decide_eq_true_eq, ← Bool.not_eq_false,
      failsAt_false _ hK']
    dsimp only
    rw [entry _ _ _ (by omega), entry _ _ _ (by omega), nd.idxOf_getElem, hA]
  have lt : ∀ x ∈ named.val, x.val < #D.l.task.rounders := fun x hx => by
    have : x.val ∈ nats named.val := List.mem_map_of_mem hx
    rw [hn'] at this; exact List.mem_range.1 (List.mem_filter.1 this).1
  have ln : named.val.length ≤ 128 := by
    have := congrArg List.length hn'
    rw [nats_length] at this
    exact this ▸ (List.length_filter_le ..).trans (by simpa using (rounders_of h.group hG ht).most)
  step with names named.deref (by simpa [deref_val] using lt) (by simpa [deref_val] using ln) as ⟨desk1, hc, hN⟩
  rw [deref_val, en] at hN
  simp only [alloc.vec.Vec.is_empty, moulin_majority_full.check, holds, bind_tc_ok, hc]
  by_cases c : named.val = []
  swap
  · have : (D.l.task.rounders.sort (· ≤ ·)).filter (failsAt X.toTables D) ≠ [] := fun e => c (by simpa [e, nats] using en)
    simp [c, this, hN, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  have none : (D.l.task.rounders.sort (· ≤ ·)).filter (failsAt X.toTables D) = [] := by simpa [c, nats] using en.symm
  simp only [c, List.isEmpty_nil, if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (middle_spec _ (by simp [audit.ROWS])) fun v hv => spec_bind hv fun middle hm => ?_
  have lo : desk.quorum.val.old.val.length = D.l.task.partyList.length := by simpa using congrArg List.length old
  have lr : rows.val.length = desk.quorum.val.old.val.length := by rw [lo, len, ← h.rows_count, ← hw]; simp [owned]
  set W := holders D.l.task true with hW
  have kW : W = D.l.task.partyList.take #D.l.task.signers := signers_sort _
  have cw := h.group.w
  have wo : desk.quorum.val.w.val ≤ desk.quorum.val.old.val.length := by rw [cw, lo]; exact signers_le _
  have l128 : desk.quorum.val.w.val ≤ 128 := wo.trans (by rw [lo, len]; exact olds_le hG ht)
  have lf : desk.quorum.val.f.val + 1 ≤ desk.quorum.val.w.val := by
    have := h.group.base; have := f_bounds hG ht; rw [cw, h.group.f]; omega
  have each (e) (he : e ∈ rows.val.take desk.quorum.val.w.val) : e.val.length = 335 := by
    rw [← bytes_length]; refine h.rows_length _ ?_
    rw [← hw, ← cw, owned, ← List.map_take]; exact List.mem_map_of_mem he
  have er : owned (rows.val.take desk.quorum.val.w.val) = W.map ((D.past.getD 3 {}).entry D.l.task 2) := by
    have all : owned rows.val = D.l.task.partyList.map ((D.past.getD 3 {}).entry D.l.task 2) := by
      refine List.ext_getElem (by simp [owned, lr, lo]) fun p h1 h2 => ?_
      rw [List.getElem_map, entry, ← hw, List.getD_eq_getElem]
    rw [kW, List.map_take, ← all, owned, owned, List.map_take, cw]
  replace old : nats (desk.quorum.val.old.val.take desk.quorum.val.w.val) = W.map G.point := by
    rw [kW, List.map_take, ← old, nats, nats, List.map_take, cw]
  refine spec_bind (at_zero_spec (opens_p (fits_of _ lf wo l128)) le_rfl rows 0#usize (by simp) (lr ▸ wo) wo l128
    fun e he => by simp [each e he]) ?_
  rintro ⟨a, off⟩ ⟨a1, a2, a3⟩
  refine spec_bind (at_zero_spec (opens_q (fits_of _ lf wo l128)) (by decide) rows middle hm.le (lr ▸ wo) wo l128
    fun e he => by simp [each e he, hm]) ?_
  rintro ⟨b, off'⟩ ⟨b1, b2, b3⟩
  dsimp only at a1 a2 a3 b1 b2 b3
  simp only [uncurry_apply_pair]
  have e1 : rowsL (W.map ((D.past.getD 3 {}).entry D.l.task 2)) (fun e => readP ((e.drop 0).take 220)) =
      rowsL W fun j n => (toldAt D j n).1 := rowsL_congr _ _ fun j n hn => ((told_halves _).1 n hn).1.symm
  have e2 : rowsL (W.map ((D.past.getD 3 {}).entry D.l.task 2)) (fun e => readQ ((e.drop 220).take 115)) =
      rowsL W fun j n => (toldAt D j n).2 := rowsL_congr _ _ fun j n hn => ((told_halves _).1 n hn).2.symm
  rw [old, h.group.f, er, show (0#usize : Usize).val = 0 from rfl, e1] at a2 a3
  rw [old, h.group.f, er, hm, e2] at b2 b3
  have ndW : W.Nodup := sort_nodup _ _
  have inj : Set.InjOn G.point {j | j ∈ W} := (point_injOn hG D.l.task.committee).mono fun j hj =>
    old_subset ht ((mem_sort _).1 (List.mem_of_mem_take (kW ▸ hj)))
  have hf : D.l.task.f + 1 ≤ W.length := by rw [← h.group.f, hW, holders, length_sort, if_pos rfl, ← cw]; exact lf
  have fits := fit_halves ndW inj (fun j _ => (point_le hG j).2) hf (l := toldAt D) fun j => (told_halves _).2
  have os : W.toFinset = D.l.task.signers := sort_toFinset ..
  rw [← a3, ← b3, os] at fits
  have pass := passesAt_iff X.toTables hA hK'
  dsimp only at pass
  cases e : fit G.point D.l.task.signers D.l.task.f (toldAt D) with
  | none =>
    have np : ¬ PassesAt X.toTables D := by rw [pass, e]; simp
    have : ¬ (off = .none ∧ off' = .none) := by simpa [e] using fits
    clear fits pass a3 b3
    cases off <;> cases off' <;> first | exact absurd ⟨rfl, rfl⟩ this | simp [np, hN,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some y =>
    obtain ⟨rfl, rfl⟩ : off = .none ∧ off' = .none := by simpa [e] using fits
    obtain ⟨v1, v2⟩ := fit_values ndW inj (fun j _ => (point_le hG j).2) hf (os.symm ▸ e)
    simp only [Option.isNone_none, if_true, bind_tc_ok]
    refine spec_bind (rows_small_spec hd (rounders_of h.group hG ht) on (ho.thins hG ht) dy hy seeds hs a.deref b.deref (tab_of_map a1 (a2.trans v1)).deref
      (tab_of_map b1 (b2.trans v2)).deref) fun r er => ?_
    have : r = true ↔ PassesAt X.toTables D := by
      rw [er, pass, e, ho.sid, ho.nu, Draw.thin_narrow hG ht]
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
      refine Eq.to_iff (congrArg (Small _ _ _ _ _ · _ _) (funext fun n => sum_congr rfl fun p hp => ?_))
      have hp := mem_range.1 hp
      beta_reduce
      rw [rounders_take hG ht, List.getElem?_take_of_lt hp, List.getElem?_eq_getElem (by omega)]
      simp only [Option.elim_some, entry]
    cases r
    · rw [if_neg Bool.false_ne_true, if_neg fun c => Bool.false_ne_true (this.2 c.2), bind_tc_ok]
      exact (spec_ok _).2 ⟨hN, rfl⟩
    · rw [if_pos rfl, if_pos ⟨none, this.1 rfl⟩, bind_tc_ok]
      exact (spec_ok _).2 ⟨hN, rfl⟩
end Refine.MoulinMajorityFull.Audit
