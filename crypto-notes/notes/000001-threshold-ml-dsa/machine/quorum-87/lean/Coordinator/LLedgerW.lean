import Coordinator.LLedgerV
/-! The coordinator's record follows a process of the game through all its calls. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {U : Setup}

/-- After m calls of first and step, the process has ended, lags and does not get ready, or is in step with the coordinator's record. -/
def Track (o : Ops) (c : Lot) (xs : List Bytes) (m : Nat) (P : SP) : Prop := (SInv c.U P ∧ P.hd = c.hd ∧ c.hd.kind = .batch) ∧ (Stuck P ∨
  rank (pub P) < m ∧ (rank (pub P) ≤ 18 ∨ rank (pub P) = 19 ∧ ∃ v r, ComOk v ∧ xs[19]? = some (encC v ++ r) ∧ (v.ents (c.R.S.headD 0)).p = []) ∨
  ∃ B j, ledgerAt o c (xs.take j) = some B ∧ Follows o c B P ∧ B.round = j + 1 ∧ j ≤ m ∧ min m 19 ≤ j)
theorem bw_call {xs m e a} (h : Track o c xs m P) (he : e ∈ [Entry.first, .step]) (hx : xs[min m 19]? = some x) (n : Noted c m y x) :
    Track o c xs (m + 1) (call o c.U P e y a).2.1 := by
  obtain ⟨⟨hI, eh, kb⟩, h⟩ := h
  refine ⟨⟨sinv_call hI .., (call_keeps hI ..).2.1.trans eh, kb⟩, ?_⟩
  by_cases st : call o c.U P e y a = still P
  · rw [st]
    refine h.imp_right fun h => h.elim (fun s => .inl ⟨Nat.lt_succ_of_lt s.1, s.2⟩) fun ⟨B, j, b, f, r⟩ => ?_
    have := f.rank
    exact if z : j < 19 then .inl ⟨show rank (pub P) < _ by omega, .inl (show rank (pub P) ≤ _ by omega)⟩ else .inr ⟨B, j, b, f, by omega⟩
  rcases h with s | ⟨s, t⟩ | ⟨B, j, b, f, r, j1, j2⟩
  · exact absurd (stuck_call hI s ..) st
  · have u := bw_rank (o := o) hI e y a
    refine .inr (.inl ⟨by omega, if z : rank (pub P) < 18 then .inl (by omega) else ?_⟩)
    rw [Noted, if_neg (by omega)] at n
    obtain ⟨v, _, _, n1, n2, n3, -⟩ := n
    rw [Nat.min_eq_right (by omega), n3, List.append_assoc] at hx
    have k := bw_com hI (eh ▸ kb) (by omega) he st n1 (n2.trans (List.append_assoc ..))
    rw [eh] at k
    rcases t with t | ⟨t, v', _, t1, t2, t3⟩
    · exact (Nat.lt_or_ge 18 _).symm.imp_right fun _ => ⟨by omega, v, _, n1, hx, k.1 (by omega)⟩
    · rw [(encC_pre ⟨n1.1, n1.2.1, n1.2.2.1⟩ ⟨t1.1, t1.2.1, t1.2.2.1⟩ (Option.some.inj (hx.symm.trans t2))).2.1] at k
      have := k.2 t3; omega
  have nx : ∀ B', note o c B x = some B' → ∀ Q, Follows o c B' Q →
      ∃ B j, ledgerAt o c (xs.take j) = some B ∧ Follows o c B Q ∧ B.round = j + 1 ∧ j ≤ m + 1 ∧ min (m + 1) 19 ≤ j := fun B' z Q q => by
    have := note_frame z
    exact ⟨B', j + 1, by rw [List.take_add_one, show j = min m 19 by omega, hx, ledgerAt, List.foldl_append, ← ledgerAt, ← show j = min m 19 by omega, b]; exact z,
      q, by omega⟩
  have d : ¬ P.dead = true := by rw [f.live.1]; decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  by_cases z : m = 0
  · subst z
    rcases he with rfl | rfl
    · cases (show x = y from n)
      rcases fo_begin (y := x) f (by omega) a with s | ⟨-, B', s, t⟩
      · exact .inl (.inl (by rw [s]; rfl))
      · exact .inr (.inr (nx _ s _ t))
    · exact absurd (by unfold call stepPlan; simp only [if_neg d, f.round.2.2.1.1 (by omega), Option.bind_none]) st
  · rcases he with rfl | rfl
    · exact absurd (by unfold call; simp only [if_neg d, (f.ids (by omega)).1, Option.isSome_some, if_true]) st
    · obtain ⟨B', s, t⟩ := ((fo_step (y := y) (x := x) f (by omega) a).resolve_left st).2.2 (by
        unfold Noted at n ⊢
        simpa only [show B.round - 1 = 0 ↔ m = 0 by omega, show B.round - 1 < 18 ↔ m < 18 by omega] using n)
      exact t.elim (fun t => .inl t.stuck) fun t => .inr (.inr (nx _ s _ t))
theorem bw_skip {xs m e a} (h : Track o c xs m P) (he : e ∉ [Entry.first, .step]) : Track o c xs m (call o c.U P e y a).2.1 := by
  have i := sinv_call (o := o) h.1.1 e y a
  by_cases s : Stuck P
  · rw [stuck_call h.1.1 s]; exact h
  obtain ⟨d, u, k, φ, z⟩ := bw_other (o := o) (U := c.U) (P := P) he y a
  rw [z] at i ⊢
  refine ⟨⟨i, h.1.2⟩, ?_⟩
  cases d
  · exact .inr ((h.2.resolve_left s).imp id fun ⟨B, j, b, f, r⟩ => ⟨B, j, b, ⟨f.task, i, ⟨rfl, f.live.2⟩, f.round, f.ids, f.w⟩, r⟩)
  · exact .inl (.inl rfl)
def taken (l : List Call) : List Bytes := (l.filter (·.e ∈ [Entry.first, .step])).map (·.inp)
theorem bw_walk {xs : List Bytes} : ∀ (l : List Call) (m : Nat) (P : SP), Track o c xs m P →
    (∀ n y, (taken l)[n]? = some y → ∃ x, xs[min (m + n) 19]? = some x ∧ Noted c (m + n) y x) → Track o c xs (m + (taken l).length) (after c.U o P l)
  | [], _, _, h, _ => h
  | v :: l, m, P, h, k => by
    by_cases e : v.e ∈ [Entry.first, .step]
    · have t : taken (v :: l) = v.inp :: taken l := by rw [taken, List.filter_cons_of_pos (by simpa using e)]; rfl
      rw [t] at k ⊢
      obtain ⟨x, a, b⟩ := k 0 _ rfl
      have := bw_walk l (m + 1) _ (bw_call (a := v.msg) h e a b) fun n y z => by rw [Nat.add_right_comm]; exact k (n + 1) y z
      rwa [Nat.add_right_comm] at this
    · have t : taken (v :: l) = taken l := by rw [taken, List.filter_cons_of_neg (by simpa using e)]; rfl
      rw [t] at k ⊢
      exact bw_walk l m _ (bw_skip h e) k
theorem reads_task {task file : Bytes} (h : c.Reads task file) : SetOk (c.W c.d) task ∧ task.getD 66 0 ≤ (setOf task).length ∧ task.getD 65 0 ≠ 0 ∧
    c.hd = ⟨.batch, task.getD 64 0, c.d, toFin (setOf task), c.d, some c.x.key, task.getD 65 0, task.getD 66 0⟩ := by
  obtain ⟨e, t⟩ := Option.ite_none_right_eq_some.1 h.2.2.2
  exact ⟨e.1, e.2.2.2.2.2.2.2, by have := e.2.2.2.2.1; omega, (Prod.mk.inj (Option.some.inj t)).1.symm⟩
theorem reads_sets {task file : Bytes} (h : c.Reads task file) : c.R.places.map (·.val) = setOf task ∧ c.R.S.map (·.val) = holders task ∧
    c.R.places.length = task.getD 67 0 ∧ c.R.S.length = task.getD 66 0 := by
  obtain ⟨s, l, k, e⟩ := reads_task h
  have sv : ((toFin (setOf task)).map oldId).map (·.val) = setOf task := by
    rw [List.map_map]; exact toFin_val fun i x => Nat.lt_of_lt_of_le (s.2.1 i x) (c.fit _).2.2.2.1
  have w : c.hd.W = (toFin (setOf task)).take (task.getD 66 0) := by rw [e]; exact if_pos ⟨rfl, k⟩
  have a : c.R.S.map (·.val) = holders task := by
    show (c.hd.W.map oldId).map _ = _
    rw [w, List.map_take, List.map_take, sv]; rfl
  have b : c.R.places.map (·.val) = setOf task := by
    show (c.hd.W.map oldId ++ ite _ _ _).map _ = _
    rw [if_neg (by rw [e]; nofun), ← List.map_append, w, show c.hd.S = toFin (setOf task) by rw [e], List.length_take,
      Nat.min_eq_left (by rw [toFin, List.length_map]; exact l), List.take_append_drop, sv]
  exact ⟨b, a, by rw [← s.2.2.2, ← b, List.length_map], by rw [← List.length_map (f := (·.val)), a, holders, List.length_take]; omega⟩
theorem noted_of {r : Record} {ys : List Bytes} (h : c.Reads r.task r.file) (n : r.Notes ys) (k : Nat) (y : Bytes) (e : ys[k]? = some y) :
    ∃ x, r.xs[min k 19]? = some x ∧ Noted c k y x := by
  obtain ⟨x, a, b⟩ := n k y e
  refine ⟨x, a, ?_⟩
  unfold Noted
  rwa [show (if k < 18 then c.R.places else c.R.S).length = r.task.getD (if k < 18 then 67 else 66) 0 by
    split; exact (reads_sets h).2.2.1; exact (reads_sets h).2.2.2]
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {Ω : Pt → Big} {b : BK} {Q : Proc Store} {r : Record}
/-- The task of a process that has taken the record, with the key in its store. -/
theorem start_lot (s : Started (setup W hW) W Ω b Q P) (t : r.Took W Q) (k : ∀ k, P.hd.kh = some k → cut Q.store.1 1 8736 = k.pk ++ encQ k.t) :
    (∃ x hd, Lot.Reads ⟨W, hW, Q.who.1, x, hd⟩ r.task r.file) ∧ ∀ x hd, let c : Lot := ⟨W, hW, Q.who.1, x, hd⟩
      c.Reads r.task r.file → Track o c r.xs (taken Q.calls).length (after c.U o P Q.calls) := by
  obtain ⟨file, _, ht, -, hf⟩ := s.task
  obtain ⟨t1, t2, t3, t4, t5⟩ := t
  rw [t1, t2] at ht
  rw [t2] at hf
  obtain ⟨f, rfl, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨e, ht⟩ := Option.ite_none_right_eq_some.1 ht
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
  obtain ⟨f1, f2, -⟩ := hf f rfl
  rw [cut_is, k f.key (by rw [← e1]), ← f1, ← List.append_assoc] at t4
  refine ⟨⟨f, P.hd, f2, f1, ⟨r.file[8812], ?_⟩, ?_⟩, fun x hd => ?_⟩
  · rw [← t4, ← List.take_succ_eq_append_getElem, List.take_of_length_le (Nat.le_of_eq t3)]
  · simp only [taskOf, Option.bind_some]
    refine (if_pos ⟨e.1, ?_, e.2.2⟩).trans (by rw [e1])
    have := e.2.1
    cases h : setOf r.task with
    | nil => rw [h] at this; cases this
    | cons => exact List.mem_cons_self
  intro c rd
  obtain ⟨v, ev⟩ := rd.2.2.1
  have n : x.name = f.name := bytesOf_inj (rd.2.1.trans f1.symm)
  have ek : x.key = f.key := by
    have l := congrArg List.length ev
    rw [List.length_append, t3] at l
    rw [ev, List.take_left' (Nat.succ.inj l).symm, ← n] at t4
    replace t4 := List.append_cancel_right t4
    rw [List.append_assoc, List.append_assoc] at t4
    exact lb_key (List.append_cancel_left t4)
  have eh : P.hd = c.hd := by rw [(reads_task rd).2.2.2, ← e1, ← ek]
  have kb : c.hd.kind = .batch := by rw [(reads_task rd).2.2.2]
  have fr := s.inv.fresh s.fresh.1
  have ok : c.R.Ok := show (c.U.par c.hd).Ok from eh ▸ s.inv.ok
  have := bw_walk (o := o) (c := c) (xs := r.xs) Q.calls 0 P ⟨⟨s.inv, eh, kb⟩, .inr (.inr ⟨{}, 0, rfl, ⟨⟨eh, by rw [← e2, ← n], kb, by rw [(reads_task rd).2.2.2],
    (ok.P_ok (Hon.kind_bt ok kb).1).2.2.1⟩, s.inv, ⟨s.fresh.2.2.2.1, by rw [fr.1]; rfl⟩, ⟨fr.2.2, Nat.le_refl _, ⟨fun _ => s.fresh.1, fun _ => rfl⟩,
    fun _ z => by rw [fr.2.1] at z; cases z⟩, fun z => absurd z (by decide), fun _ _ _ _ => ⟨fun z => absurd z (by decide), nofun⟩⟩, rfl, Nat.le_refl _, Nat.le_refl _⟩)⟩
    fun n y z => by rw [Nat.zero_add]; exact noted_of rd t5 n y z
  rwa [Nat.zero_add] at this
/-- A living process past the commit point has taken its replies in order. -/
theorem Track.past {xs m cs} (h : Track o c xs m P) (d : P.dead = false) (e : P.cs = some cs) (l : m ≤ cs.length + 1 ∨ cs.length = 19) :
    ∃ B, ledgerAt o c (xs.take (cs.length + 1)) = some B ∧ Follows o c B P ∧ B.round = cs.length + 2 ∧ cs.length + 1 ≤ m := by
  rcases h.2 with s | s | ⟨B, j, b, f, r⟩
  · rcases s with s | s
    · rw [d] at s; cases s
    · rw [e] at s; cases s.1
  · rw [rank, if_neg (show ¬ (pub P).rid = none from Option.isSome_iff_ne_none.1 (rid_of_cs h.1.1 e)), show (pub P).cs = some cs from e, Option.getD_some] at s
    have := s.2.imp_right And.left; omega
  · have := f.round.2.2.2 cs e
    exact ⟨B, (show j = cs.length + 1 by omega) ▸ b, f, this, by omega⟩
end Threshold.Moulin.Out.L
