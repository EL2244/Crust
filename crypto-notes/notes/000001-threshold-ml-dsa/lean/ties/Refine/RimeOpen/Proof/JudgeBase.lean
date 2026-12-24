import Refine.RimeOpen.Proof.JudgeNeeds
import Refine.Rime.Proof.Coordinator.Base
/-! # judge.rs: turns, and the least signer that fails -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Rime.Open Sess
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
  {t : Record φ κ} {x : judge.OpenSession}

instance recordInhabited : Inhabited judge.Record := ⟨⟨0#u16, default, default, default, default, default, default, default, default, default⟩⟩
theorem signers (S : SignerSet (G φ κ)) : (listOf S.1).length = ℓ.t := (listOf_length S.1).trans S.2
theorem signer_mem {S : SignerSet (G φ κ)} {m : ℕ} (hm : m < (listOf S.1).length) : (listOf S.1)[m] ∈ S.1 :=
  (mem_listOf ..).1 (List.getElem_mem hm)
theorem entry_get {n : ℕ} {S : Finset (Fin n)} {v : List (alloc.vec.Vec U8)} (h : v.length = (listOf S).length) {m : ℕ}
    (hm : m < (listOf S).length) : entry v (listOf S) (listOf S)[m] = bytes (v[m]!).val := by
  rw [entry, (listOf_nodup S).idxOf_getElem, getElem!_pos v m (by omega)]
  simp [owned, show m < v.length by omega]
theorem pairs_get {α β : Type} [Inhabited α] {P : α → β → Prop} {a : List α} {b : List β} :
    List.Forall₂ P a b ↔ a.length = b.length ∧ ∀ m (hm : m < b.length), P a[m]! b[m] := by
  rw [List.forall₂_iff_get]
  refine and_congr_right fun e => ⟨fun h m hm => ?_, fun h m h1 h2 => ?_⟩
  · rw [getElem!_pos a m (by omega)]; exact h m (by omega) hm
  · have := h m h2; rw [getElem!_pos a m h1] at this; exact this
theorem each_of {ι : Type} {v : List (alloc.vec.Vec U8)} {l : List ι} {f : ι → Bytes} (h : v.length = l.length)
    (e : ∀ m (hm : m < l.length), bytes (v[m]!).val = f l[m]) : Each v l f :=
  List.ext_getElem (by simp [owned, h]) fun m h1 h2 => by
    have := e m (by simpa using h2)
    rw [getElem!_pos v m (by simpa [owned] using h1)] at this
    simpa [owned] using this

theorem same_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (I : ℕ → σ → Prop) (n : Usize) (s : σ) (h0 : I 0 s)
    (hs : ∀ (i : Usize) it it' s, i.val < n.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) : loop body (⟨0#usize, n⟩, s) ⦃ I n.val ⦄ :=
  index_loop body I _ _ _ _ (by simp) h0 hs fun it it' x e h => by rw [hd it it' x e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The number of the first among the first k parties of l that meets P, or 0. -/
def failedNo {n : ℕ} (l : List (Fin n)) (P : Fin n → Prop) (k : ℕ) : ℕ := ((l.take k).find? fun j => decide (P j)).elim 0 (·.val + 1)
theorem failedNo_succ {n : ℕ} {l : List (Fin n)} (P : Fin n → Prop) {k : ℕ} (hk : k < l.length) :
    failedNo l P (k + 1) = if failedNo l P k = 0 ∧ P l[k] then l[k].val + 1 else failedNo l P k := by
  have e : failedNo l P (k + 1) = (((l.take k).find? fun j => decide (P j)).or ([l[k]].find? fun j => decide (P j))).elim 0 (·.val + 1) := by
    rw [failedNo, List.take_succ_eq_append_getElem hk, List.find?_append]
  rw [e]; unfold failedNo
  generalize ((l.take k).find? fun j => decide (P j)) = o
  cases o <;> by_cases h : P l[k] <;> simp [h]
theorem sets_first_spec (failed j : U16) (passes : Bool) :
    sets.first failed j passes ⦃ r => r.val = if failed.val = 0 ∧ passes = false then j.val else failed.val ⦄ := by
  unfold sets.first
  split_ifs with h1 h2 <;> simp_all [UScalar.eq_equiv]
theorem first_no {n : ℕ} {l : List (Fin n)} {P : Fin n → Prop} {k : ℕ} (hk : k < l.length) {f j : U16} (hf : f.val = failedNo l P k)
    (hj : IsParty j l[k]) {b : Bool} (hb : b = false ↔ P l[k]) : sets.first f j b ⦃ r => r.val = failedNo l P (k + 1) ⦄ :=
  spec_mono (sets_first_spec f j b) fun r h => by rw [h, failedNo_succ P hk, hf, show j.val = _ from hj]; simp only [hb]
theorem failing_spec (hq : IsSet x.quiet t.quiet) {l : List (Fin ℓ.n)} {P : Fin ℓ.n → Prop} {k : ℕ} (hk : k < l.length) {f j : U16}
    (hf : f.val = failedNo l (fun j => j ∉ t.quiet ∧ P j) k) (hj : IsParty j l[k]) {b : Bool} (hb : b = false ↔ P l[k]) :
    judge.OpenSession.failing x f j b ⦃ r => r.val = failedNo l (fun j => j ∉ t.quiet ∧ P j) (k + 1) ⦄ := by
  unfold judge.OpenSession.failing
  cases b
  · refine spec_bind (has_spec _ _) fun c hc => first_no hk hf hj ?_
    rw [hc, show j.val = _ from hj, show x.quiet.val = _ from hq, Nat.add_sub_cancel]
    have := testBit_setNo t.quiet l[k].val
    simp only [Fin.is_lt, Fin.eta, exists_const] at this
    simp [← this, hb.1 rfl]
  · simp only [if_true, bind_tc_ok]
    exact first_no hk hf hj (by simp [show ¬ P l[k] from fun c => nomatch hb.2 c])
theorem convict_spec {n : ℕ} {l : List (Fin n)} {P : Fin n → Prop} {f : U16} (hf : f.val = failedNo l P l.length)
    (p : Fin n → Bool) (hp : ∀ j, p j = true ↔ P j) : judge.convict f ⦃ r => (l.find? p).elim (r = .Ok ()) fun j => ∃ e, r = .Err e ∧ why e = .party (j.val + 1) ⦄ := by
  rw [failedNo, List.take_length, show (fun j => decide (P j)) = p from funext fun j => by simp [← hp]] at hf
  unfold judge.convict
  generalize l.find? p = o at hf
  cases o
  · rw [if_pos (by simp at hf; scalar_tac)]; exact (spec_ok _).2 rfl
  · rw [if_neg (by simp at hf; scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, congrArg Why.party hf⟩
theorem judge_spec (hq : IsSet x.quiet t.quiet) {P : Fin ℓ.n → Prop} {f : U16}
    (hf : f.val = failedNo (listOf t.S.1) (fun j => j ∉ t.quiet ∧ P j) (listOf t.S.1).length) :
    judge.OpenSession.judge x f ⦃ r => (t.verdict P).elim (r = .Ok ()) fun w => ∃ e, r = .Err e ∧ why e = w ⦄ := by
  unfold judge.OpenSession.judge Record.verdict
  refine spec_bind (convict_spec hf (fun j => decide (j ∉ t.quiet ∧ P j)) (by simp)) fun r hr => ?_
  generalize ((listOf t.S.1).find? fun j => decide (j ∉ t.quiet ∧ P j)) = o at hr
  cases o
  · subst hr
    have e : x.quiet = 0#u16 ↔ t.quiet = ∅ := by
      rw [UScalar.eq_equiv, show x.quiet.val = _ from hq]
      exact ⟨fun a => by rw [← bitsOf_setNo t.quiet, a]; simp [bitsOf], fun a => by rw [a]; rfl⟩
    refine try_ok _ _ ?_
    by_cases c : t.quiet = ∅
    · dsimp only; rw [if_pos (e.2 c), if_pos c]; exact (spec_ok _).2 rfl
    · dsimp only; rw [if_neg (e.not.2 c), if_neg c]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · obtain ⟨e, rfl, he⟩ := hr
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual]; exact (spec_ok _).2 ⟨_, rfl, he⟩
theorem verdict_good {P : Fin ℓ.n → Prop} (h : t.verdict P = none) {m : ℕ} (hm : m < (listOf t.S.1).length) : ¬ P (listOf t.S.1)[m] := by
  unfold Record.verdict at h
  cases hf : (listOf t.S.1).find? fun j => decide (j ∉ t.quiet ∧ P j) <;> rw [hf] at h
  · have hq : t.quiet = ∅ := by by_contra c; rw [if_neg c] at h; cases h
    simpa [hq] using List.find?_eq_none.1 hf _ (List.getElem_mem hm)
  · cases h
/-- The session with its records taken out. -/
def taken (x : judge.OpenSession) : judge.OpenSession := { x with step := core.num.U8.MAX, records := alloc.vec.Vec.new _ }
theorem gid_ne (a b : Array U8 64#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (dig a ≠ dig b)) := by
  rw [array_ne]; congr 2; exact propext (not_congr ⟨congrArg _, fun e => Aeneas.Std.Array.ext _ _ (dig_inj.2 e)⟩)
theorem turn_other {x : judge.OpenSession} {y : group.Group} (h : dig x.gid ≠ dig y.gid) (k : U8) (n : Usize) :
    judge.OpenSession.turn x y k n = ok (.Err .Refused, x) := by
  unfold judge.OpenSession.turn; rw [gid_ne, bind_tc_ok, if_pos (decide_eq_true h)]
theorem turn_eq {x : judge.OpenSession} {y : group.Group} (hg : dig x.gid = dig y.gid) (k : U8) (n : Usize) : judge.OpenSession.turn x y k n =
    ok (if x.step.val ≠ k.val ∨ n.val ≠ x.records.val.length then (.Err .Refused, x) else (.Ok x.records, taken x)) := by
  unfold judge.OpenSession.turn
  rw [gid_ne, bind_tc_ok, if_neg (by simp [hg])]
  by_cases a : x.step.val = k.val
  · by_cases b : n.val = x.records.val.length
    · rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by simp [a, b])]
      simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default, taken]
    · rw [if_neg (by scalar_tac), if_pos (by scalar_tac), if_pos (.inr b)]
  · rw [if_pos (by scalar_tac), if_pos (.inl a)]
theorem IsJ.at (h : IsJ O g x t) {k : ℕ} (e : t.step = k) (hk : k ≤ 4) : x.records.val.length = (listOf t.S.1).length ∧
    ∀ m (hm : m < (listOf t.S.1).length), IsRec O g t.S k (listOf t.S.1)[m] (t.batch (listOf t.S.1)[m]) x.records.val[m]! ∧
      (k = 4 → Outs x.records.val[m]! (t.outs (listOf t.S.1)[m])) := e ▸ pairs_get.1 (h.records (e ▸ hk))
theorem asked_eq (hl : ℓ ∈ lines) {c} (h : ∀ j ∈ t.S.1, (t.batch j).asked = some c) : t.asked = some c := by
  have := line_sizes ℓ hl; have hm : 0 < (listOf t.S.1).length := by rw [signers]; omega
  rw [Record.asked, List.head?_eq_getElem?, List.getElem?_eq_getElem hm, Option.bind_some, h _ (signer_mem hm)]
theorem ArePicks.marks {l : alloc.vec.Vec (Option rime.steer.Pick)} {mu W p} (h : ArePicks g l.val mu W p) :
    Marks ℓ.K l.val (Finset.univ.filter fun m => (p m).isSome).card := by
  refine ⟨h.1.le, ?_⟩
  rw [h.1, Finset.card_filter, Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [← ArePicks.isSome (picks := l.deref) (by rw [deref_val]; exact h) k, deref_val]
theorem made_early (hl : ℓ ∈ lines) (h : IsJ O g x t) (e : t.step ≤ 2) : t.made O g = 0 := by
  have := line_sizes ℓ hl; have hm : 0 < (listOf t.S.1).length := by rw [signers]; omega
  exact if_neg fun c => by simpa [(h.knows.none e).2] using c _ (signer_mem hm)
theorem IsJ.marks (hl : ℓ ∈ lines) (h : IsJ O g x t) : Marks ℓ.K x.picks.val (t.made O g) := by
  by_cases e : t.step ≤ 2
  · rw [made_early hl h e, (h.knows.none e).1]; exact ⟨Nat.zero_le _, rfl⟩
  by_cases e' : 4 < t.step
  · exact (h.ended e').2
  obtain ⟨q, q1, -, -, -, -, -, -, q8⟩ := h.knows.asked (by omega) (by omega)
  rw [Record.made, if_pos fun j hj => ?_, asked_eq hl q1]
  · exact (q8 (by omega)).marks
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf _ j).2 hj)
    obtain ⟨_, -, -, -, -, a⟩ := ((h.at rfl (by omega)).2 m hm).1.kept (by omega)
    obtain ⟨_, a, -⟩ := a (by omega)
    rw [show (t.batch _).sd = some _ from a]; rfl
theorem IsJ.over (h : IsJ O g x t) (p) (hp : Marks ℓ.K p.val (t.made O g)) : IsJ O g { taken x with picks := p } t.ended :=
  ⟨⟨h.knows.gid, h.knows.set, h.knows.quiet, h.knows.sets, nofun, fun _ => nofun⟩, rfl, nofun, fun _ => ⟨rfl, hp⟩⟩
theorem turn_on_err {x : judge.OpenSession} {y k} {v : Slice (alloc.vec.Vec U8)} (h : judge.OpenSession.turn x y k v.len = ok (.Err .Refused, x)) :
    judge.OpenSession.turn_on x y k v = ok (.Err .Refused, x) := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (show judge.OpenSession.turn_on x y k v ⦃ z => z = (.Err .Refused, x) ⦄ by
    unfold judge.OpenSession.turn_on; dsimp only; rw [h, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok])
  exact e
theorem turn_on_ok {x x' : judge.OpenSession} {y k rs q} {v : Slice (alloc.vec.Vec U8)} (h : judge.OpenSession.turn x y k v.len = ok (.Ok rs, x'))
    (hq : judge.empty rs.deref v = ok q) : judge.OpenSession.turn_on x y k v = ok (.Ok rs, { x' with quiet := x'.quiet ||| q }) := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (show judge.OpenSession.turn_on x y k v ⦃ z => z = (.Ok rs, { x' with quiet := x'.quiet ||| q }) ⦄ by
    unfold judge.OpenSession.turn_on; dsimp only; rw [h, bind_tc_ok]
    refine try_ok _ _ ?_
    dsimp only; rw [hq]; simp only [bind_tc_ok, Std.lift, spec_ok])
  exact e
theorem turn_on_other {x : judge.OpenSession} {y : group.Group} (h : dig x.gid ≠ dig y.gid) (k : U8) (v) :
    judge.OpenSession.turn_on x y k v = ok (.Err .Refused, x) := turn_on_err (turn_other h k _)
theorem empty_spec (hn : ℓ.n ≤ 16) {S : SignerSet (G φ κ)} (rs : alloc.vec.Vec judge.Record) (v : Slice (alloc.vec.Vec U8))
    (hr : rs.val.length = (listOf S.1).length) (hv : v.val.length = ℓ.t)
    (hp : ∀ m (hm : m < (listOf S.1).length), IsParty (rs.val[m]!).l (listOf S.1)[m]) :
    judge.empty rs.deref v ⦃ r => IsSet r (S.1.filter fun j => entry v.val (listOf S.1) j = []) ⦄ := by
  have lS := signers S
  have en (m : ℕ) (hm : m < (listOf S.1).length) := entry_get (v := v.val) (by omega) hm
  unfold judge.empty judge.empty_loop
  refine spec_mono (same_loop _ (fun k (s : U16) => ∀ b, s.val.testBit b ↔ ∃ a, ∃ ha : a < (listOf S.1).length, a < k ∧
    (listOf S.1)[a].val = b ∧ entry v.val (listOf S.1) (listOf S.1)[a] = []) _ _ (by simp) ?_ fun it it' s e => ?_) fun r h => ?_
  · intro i it it' s hi e h
    have hi : i.val < (listOf S.1).length := by simpa [hr] using hi
    have lt : (listOf S.1)[i.val].val < ℓ.n := (listOf S.1)[i.val].isLt
    have pc : (rs.val[i.val]!).l.val = _ := hp _ hi
    unfold judge.empty_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index v i (by omega)) fun u hu => spec_bind (alloc.vec.Vec.is_empty_spec _ u) fun c hc => ?_
    have ec : c = true ↔ entry v.val (listOf S.1) (listOf S.1)[i.val] = [] := by rw [hc, hu, en _ hi]; simp [bytes]
    refine spec_ite (fun d => spec_bind (slice_index rs.deref i (by rw [deref_val]; omega)) fun r hr => ?_) fun d => (spec_ok _).2
      ⟨_, rfl, fun b => (h b).trans ⟨fun ⟨a, ha, c1, c2⟩ => ⟨a, ha, by omega, c2⟩, fun ⟨a, ha, c1, c2⟩ =>
        ⟨a, ha, (Nat.lt_succ_iff_lt_or_eq.1 c1).resolve_right fun e => d (ec.2 (by subst e; exact c2.2)), c2⟩⟩⟩
    rw [deref_val] at hr
    subst hr
    step as ⟨j, hj⟩
    step as ⟨w, hw⟩
    have ew : w.val = 2 ^ (listOf S.1)[i.val].val := by
      rw [hw, hj, pc, Nat.add_sub_cancel, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (show _ < 16 by omega)) (by simp [U16.size, U16.numBits]))
    refine ⟨_, rfl, fun b => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, h, ew, Nat.testBit_two_pow, decide_eq_true_iff]
    exact ⟨fun c => c.elim (fun ⟨a, ha, c1, c2⟩ => ⟨a, ha, by omega, c2⟩) fun c => ⟨_, hi, by omega, c, ec.1 d⟩,
      fun ⟨a, ha, c1, c2⟩ => (Nat.lt_succ_iff_lt_or_eq.1 c1).elim (fun c => .inl ⟨a, ha, c, c2⟩) fun e => .inr (by subst e; exact c2.1)⟩
  · unfold judge.empty_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · refine Nat.eq_of_testBit_eq fun b => ?_
    rw [Bool.eq_iff_iff, h, testBit_setNo, show (Slice.len rs.deref).val = (listOf S.1).length by simpa using hr]
    refine ⟨fun ⟨a, ha, _, c2, c3⟩ => c2 ▸ ⟨_, Finset.mem_filter.2 ⟨signer_mem ha, c3⟩⟩, fun ⟨hb, c⟩ => ?_⟩
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 c
    obtain ⟨a, ha, ea⟩ := List.getElem_of_mem ((mem_listOf ..).2 c1)
    exact ⟨a, ha, ha, by rw [ea], by rw [ea]; exact c2⟩
theorem heard_eq {v} {P : Fin ℓ.n → Prop} (h : (t.heard v).verdict P = none) : t.heard v = t := by
  have q : (t.heard v).quiet = ∅ := by
    by_contra c
    unfold Record.verdict at h
    rw [if_neg c] at h
    cases hf : List.find? _ _ <;> rw [hf] at h <;> cases h
  have q' : t.quiet = ∅ := (Finset.union_eq_empty.1 q).1
  cases t
  simp only [Record.heard, Record.mk.injEq, true_and, and_true] at q q' ⊢
  rw [q, q']
/-- A call at the step k: it refuses out of turn, and else runs on the session with its records taken out and empty values noted. -/
theorem at_step {α : Type} (hn : ℓ.n ≤ 16) (h : IsJ O g x t) {y : group.Group} (hy : dig y.gid = g.gid) (k : U8) (hk : k.val ≤ 4)
    (v : Slice (alloc.vec.Vec U8)) {kind} (next : Record φ κ → Res α → judge.OpenSession → Prop)
    (f : alloc.vec.Vec judge.Record → judge.OpenSession → Result (Res α × judge.OpenSession))
    (hf : ∀ x t, IsJ O g x t → t.step = k.val → v.val.length = ℓ.t → f x.records (taken x) ⦃ r x' => (t.verdict fun j => t.Fails O g kind j
      (entry v.val (listOf t.S.1) j)).elim (next t r x') fun w => Refuses r w ∧ IsJ O g x' t.ended ⦄) :
    (do let (r, x1) ← judge.OpenSession.turn_on x y k v
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => f val x1
        | .Break e => do
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame Abort) e
          ok (r1, x1)) ⦃ r x' => AtStep O g t (IsJ O g) k.val v r x' kind (next t r x') ⦄ := by
  have e : (x.step.val ≠ k.val ∨ v.len.val ≠ x.records.val.length) ↔ (t.step ≠ k.val ∨ v.length ≠ ℓ.t) := by
    rw [h.step]
    by_cases c : t.step = k.val
    · rw [(h.at c hk).1, signers]; simp [c]
    · simp [c]
  have turn := turn_eq (h.knows.gid.trans hy.symm) k v.len
  unfold AtStep
  by_cases c : t.step ≠ k.val ∨ v.length ≠ ℓ.t
  · simp only [turn_on_err (turn.trans (congrArg ok (if_pos (e.2 c)))), if_pos c, bind_tc_ok]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, h⟩
  · have s : t.step = k.val := by omega
    have lv : v.val.length = ℓ.t := by simpa using (not_or.1 c).2
    obtain ⟨l1, l2⟩ := h.at s hk
    obtain ⟨q, eq, hq⟩ := spec_imp_exists (empty_spec hn x.records v l1 lv fun m hm => (l2 m hm).1.party)
    simp only [turn_on_ok (turn.trans (congrArg ok (if_neg (e.not.2 c)))) eq, if_neg c, bind_tc_ok]
    have j : IsJ O g { x with quiet := x.quiet ||| q } (t.heard v) :=
      ⟨⟨h.knows.gid, h.knows.set, Nat.eq_of_testBit_eq fun b => by
        rw [UScalar.val_or, Nat.testBit_or, show x.quiet.val = _ from h.knows.quiet, show q.val = _ from hq, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, testBit_setNo, Record.heard, Finset.mem_union]
        exact ⟨fun a => a.elim (fun ⟨b, c⟩ => ⟨b, .inl c⟩) fun ⟨b, c⟩ => ⟨b, .inr c⟩,
          fun ⟨b, a⟩ => a.elim (fun c => .inl ⟨b, c⟩) fun c => .inr ⟨b, c⟩⟩, h.knows.sets, h.knows.none, h.knows.asked⟩,
        h.step, h.records, h.ended⟩
    refine try_ok _ _ (spec_mono (hf _ _ j s lv) ?_)
    rintro ⟨r, x'⟩ p
    change ((t.heard v).verdict fun j => t.Fails O g kind j (entry v.val (listOf t.S.1) j)).elim _ _ at p
    change ((t.heard v).verdict fun j => t.Fails O g kind j (entry v.val (listOf t.S.1) j)).elim _ _
    rcases hw : (t.heard v).verdict _ with _ | w <;> rw [hw] at p
    · exact heard_eq hw ▸ p
    · exact p

/-- After k turns of a loop that judges: the later records are as they were, f names the first signer that failed, and if none
failed, the records and the values so far meet P. -/
structure Turns {α : Type} [Inhabited α] (t : Record φ κ) (F : Fin ℓ.n → Prop) (P : Fin ℓ.n → α → judge.Record → Prop)
    (orig : List judge.Record) (k : ℕ) (rs : List judge.Record) (out : List α) (f : U16) : Prop where
  len : rs.length = orig.length
  later : ∀ m, k ≤ m → rs[m]! = orig[m]!
  failed : f.val = failedNo (listOf t.S.1) (fun j => j ∉ t.quiet ∧ F j) k
  few : out.length ≤ k
  good : (∀ m (hm : m < (listOf t.S.1).length), m < k → ¬ F (listOf t.S.1)[m]) →
    out.length = k ∧ ∀ m (hm : m < (listOf t.S.1).length), m < k → P (listOf t.S.1)[m] out[m]! rs[m]!
section
variable {α : Type} [Inhabited α] {F : Fin ℓ.n → Prop} {P : Fin ℓ.n → α → judge.Record → Prop} {orig rs : List judge.Record} {k : ℕ}
  {out : List α} {f f' : U16}
theorem set_get (c : judge.Record) (hk : k < rs.length) (m : ℕ) : (rs.set k c)[m]! = if m = k then c else rs[m]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases e : k = m
  · subst e; simp [hk]
  · simp [e, Ne.symm e]
theorem Turns.zero : Turns t F P orig 0 orig [] 0#u16 := ⟨rfl, fun _ _ => rfl, rfl, le_rfl, fun _ => ⟨rfl, fun _ _ => nofun⟩⟩
theorem Turns.bad (h : Turns t F P orig k rs out f) (hk : k < (listOf t.S.1).length) (hl : k < rs.length) (c : judge.Record)
    (hb : F (listOf t.S.1)[k]) (hf : f'.val = failedNo (listOf t.S.1) (fun j => j ∉ t.quiet ∧ F j) (k + 1)) :
    Turns t F P orig (k + 1) (rs.set k c) out f' :=
  ⟨by simp [h.len], fun m hm => by rw [set_get c hl, if_neg (by omega)]; exact h.later m (by omega), hf, h.few.trans (by omega),
    fun a => absurd hb (a k hk (by omega))⟩
theorem Turns.fine (h : Turns t F P orig k rs out f) (hk : k < (listOf t.S.1).length) (hl : k < rs.length) {c : judge.Record} {a : α}
    (hp : P (listOf t.S.1)[k] a c) (hf : f'.val = failedNo (listOf t.S.1) (fun j => j ∉ t.quiet ∧ F j) (k + 1)) :
    Turns t F P orig (k + 1) (rs.set k c) (out ++ [a]) f' := by
  refine ⟨by simp [h.len], fun m hm => by rw [set_get c hl, if_neg (by omega)]; exact h.later m (by omega), hf, by simpa using h.few,
    fun g => ?_⟩
  obtain ⟨g1, g2⟩ := h.good fun m hm b => g m hm (by omega)
  refine ⟨by simp [g1], fun m hm b => ?_⟩
  rw [set_get c hl]
  by_cases e : m = k
  · subst e; rw [if_pos rfl, getElem!_pos _ m (by simp [g1]), List.getElem_append_right (by omega)]; simpa [g1] using hp
  · rw [if_neg e, getElem!_pos _ m (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos out]; exact g2 m hm (by omega)
theorem Turns.same (h : Turns t F P orig k rs out f) (hk : k < (listOf t.S.1).length) (hb : ¬ F (listOf t.S.1)[k]) :
    f.val = failedNo (listOf t.S.1) (fun j => j ∉ t.quiet ∧ F j) (k + 1) := by
  rw [failedNo_succ _ hk, if_neg fun c => hb c.2.2, h.failed]
/-- The body of the loops of committed and revealed, for a test of one record. -/
def judging (x : judge.OpenSession) (v : Slice (alloc.vec.Vec U8)) (test : judge.Record → Slice U8 → Result (Res α × judge.Record))
    (it : Span) (rs : alloc.vec.Vec judge.Record) (out : alloc.vec.Vec α) (f : U16) :
    Result (ControlFlow (Span × alloc.vec.Vec judge.Record × alloc.vec.Vec α × U16) (alloc.vec.Vec judge.Record × alloc.vec.Vec α × U16)) := do
  let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
  match o with
  | none => ok (done (rs, out, f))
  | some m =>
    let (r, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice judge.Record) rs m
    let b ← Slice.index_usize v m
    let (r1, r2) ← test r (alloc.vec.Vec.deref b)
    match r1 with
    | .Ok a =>
      let out1 ← alloc.vec.Vec.push out a
      ok (cont (it1, back r2, out1, f))
    | .Err _ =>
      let r3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice judge.Record) (back r2) m
      let f1 ← judge.OpenSession.failing x f r3.l false
      ok (cont (it1, back r2, out, f1))
theorem judging_loop (hq : IsSet x.quiet t.quiet) (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = ℓ.t) (test) (rs : alloc.vec.Vec judge.Record)
    (hr : rs.val.length = (listOf t.S.1).length) (ht : ∀ m (hm : m < (listOf t.S.1).length), test rs.val[m]! (v.val[m]!).deref ⦃ r c =>
      IsParty c.l (listOf t.S.1)[m] ∧ if F (listOf t.S.1)[m] then ∃ e, r = .Err e else ∃ a, r = .Ok a ∧ P (listOf t.S.1)[m] a c ⦄) :
    loop (fun (it, rs, out, f) => judging x v test it rs out f) (⟨0#usize, rs.len⟩, rs, alloc.vec.Vec.new α, 0#u16) ⦃ r =>
      Turns t F P rs.val (listOf t.S.1).length r.1.val r.2.1.val r.2.2 ⦄ := by
  have hl := signers t.S
  refine index_loop _ (fun k (s : alloc.vec.Vec judge.Record × alloc.vec.Vec α × U16) => Turns t F P rs.val k s.1.val s.2.1.val s.2.2)
    _ _ _ _ (by simp) Turns.zero ?_ ?_
  · rintro i it it' ⟨s, out, f⟩ hi e h
    have hi : i.val < (listOf t.S.1).length := by simpa [hr] using hi
    have hs : i.val < s.val.length := by have := h.len; dsimp only at this; omega
    unfold judging
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (Steer.vec_put s i hs) ?_
    rintro ⟨c, back⟩ ⟨c1, c2⟩
    refine spec_bind (slice_index v i (by omega)) fun b hb => ?_
    rw [← getElem!_pos, show s.val[i.val]! = _ from h.later _ le_rfl] at c1
    subst hb c1
    refine spec_bind (ht _ hi) ?_
    rintro ⟨r, c'⟩ ⟨p1, p2⟩
    dsimp only at p1 p2
    split_ifs at p2 with bad
    · obtain ⟨_, rfl⟩ := p2
      refine spec_bind (vec_index _ i (by rw [c2]; simpa using hs)) fun r3 h3 => ?_
      rw [c2, set_get _ hs, if_pos rfl] at h3
      subst h3
      exact spec_bind (failing_spec hq hi h.failed p1 (by simp [bad])) fun f1 h1 => (spec_ok _).2 ⟨_, rfl, by
        dsimp only; rw [c2]; exact h.bad hi hs _ bad h1⟩
    · obtain ⟨a, rfl, pa⟩ := p2
      have := h.few
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by dsimp only at this; scalar_tac)) fun o1 h1 => (spec_ok _).2 ⟨_, rfl, by
        dsimp only; rw [c2, h1]; exact h.fine hi hs pa (h.same hi bad)⟩
  · rintro it it' ⟨s, out, f⟩ e h
    unfold judging
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hr] using h⟩
end
end Rime.Tie.OpenTie
