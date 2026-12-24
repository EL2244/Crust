import Graupel.Turns.Crew.Proof.FollowApprove
/-! # Graupel by turns: the first online round keeps the relation -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans} {table : Table} {handle : Digest}
  {c w : Config (scheme F Z)} {u u' : Late} {γ γ' : Ghost E} {d : Low F Z} {side : Side E}

theorem input_opening {p x S rid I msg} (h : input Z p x = some (.opening S rid I msg)) : ∃ cmd, x = .inl cmd ∧
    Crew.asked cmd = some (S, msg, rid, I) ∧ (p.id ∈ S → cmd = .sign ⟨holding Z p.table.pk, S, msg, .opening rid I⟩) := by
  unfold input at h
  split at h <;> first | (split_ifs at h with e; cases h) | cases h
  · exact ⟨_, rfl, rfl, fun _ => by rw [e.1]⟩
  · exact ⟨_, rfl, rfl, fun m => (e m).elim⟩
theorem firstOf_mu {l : List (Bytes × Bytes)} {pk msg} (h : ∀ y ∈ l, y.1 = muOf g pk y.2) :
    muOf g pk (firstOf l (muOf g pk msg) msg) = muOf g pk msg := by
  unfold firstOf
  cases e : l.find? fun y => decide (y.1 = muOf g pk msg) with
  | none => rfl
  | some y =>
    exact (h y (List.mem_of_find?_eq_some e)).symm.trans
      (of_decide_eq_true (List.find?_some (p := fun y : Bytes × Bytes => decide (y.1 = muOf g pk msg)) e))
theorem firstOf_last (l : List (Bytes × Bytes)) (μ msg) : firstOf (l ++ [(μ, msg)]) μ msg = firstOf l μ msg := by
  unfold firstOf
  rw [List.find?_append]
  cases l.find? fun y => decide (y.1 = μ) <;> simp
/-- Graupel's first online round. -/
theorem sign_value {s : State E} {r t rid view x kept I m} (run : s.run r = .idle) (batch : s.batch rid = some (.ready t view x kept))
    (ok : I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome) (e : Record) (he : e.party = s.secrets.id ∧ e.crew = t.signers ∧ e.first = view ∧
      e.attempts = I ∧ e.μ = muOf g s.secrets.table.pk m) : NoDraw (Graupel.step s r (.sign t.signers rid I m)) ∧
    eval (told F C (oraOf g) (cellOf g) s.secrets) (Graupel.step s r (.sign t.signers rid I m)) = (.openers (F.hash e.low)
      (fun a => if a ∈ I then some (xor (((kept a).map (·.opener)).getD 0) (maskOf F C g s.secrets e a)) else none)
      (gatesOf F C g s.secrets e id), (s.put r (.opened t rid (F.hash e.low) e.μ x fun a => if a ∈ I then kept a else none)).store rid
        (.ready t view x fun a => if a ∈ I then none else kept a)) := by
  obtain ⟨i, _, A, _, first, I', _, μ, _⟩ := e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  have each {n β γ} (L : Fin n → Option β) (f : Fin n → β → Graupel.Code E γ) (h : ∀ k v, NoDraw (f k v)) : NoDraw (forEach L f) :=
    noDraw_each fun k => by cases L k; exacts [trivial, noDraw_map _ (h ..)]
  simp only [Graupel.step, run, batch]
  rw [if_pos ⟨trivial, ok⟩]
  refine ⟨?_, ?_⟩
  · refine noDraw_bind (p := digest ..) (fun _ _ => trivial) fun _ => noDraw_bind (fun _ => trivial) fun _ =>
      noDraw_bind ?_ fun _ => trivial
    unfold gated
    refine noDraw_bind (each _ _ ?_) fun _ => noDraw_bind (each _ _ ?_) fun _ => noDraw_map _ (each _ _ ?_) <;>
      exact fun _ _ _ => trivial
  have gates (v) (towards : Party → Party) : eval (told F C (oraOf g) (cellOf g) s.secrets) (forEach
      (fun j => if j ∈ t.signers.erase s.secrets.id then some () else none) fun j _ =>
        call (Call.prf j (.gate (min s.secrets.id j) (max s.secrets.id j) v (towards j)))) = fun j =>
      if j ∈ t.signers.erase s.secrets.id then some (told F C (oraOf g) (cellOf g) s.secrets
        (.prf j (.gate (min s.secrets.id j) (max s.secrets.id j) v (towards j)))) else none := by
    rw [forEach, eval_each]; funext j; split_ifs <;> rfl
  have mu : eval (told F C (oraOf g) (cellOf g) s.secrets) (digest shake s.secrets.table.pk m) = muOf g s.secrets.table.pk m := rfl
  have hash (y) : eval (told F C (oraOf g) (cellOf g) s.secrets) (Graupel.hash y) = F.hash y := rfl
  simp only [eval_bind, eval_pure, gated, eval_map, gates, mu, hash, Record.low, Prod.mk.injEq, Graupel.Output.openers.injEq, true_and,
    and_true]
  refine ⟨?_, rfl⟩
  rw [forEach, eval_each]; funext a
  by_cases m : a ∈ I'
  · obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (ok.2 a m)
    simp only [m, if_true, e]
    erw [gates _ fun _ => s.secrets.id]
    rfl
  · simp only [m, if_false]; rfl
theorem lowered_opened (s : State E) (v : ℕ → Digest) (r t rid a b μ x k y) : ((lowered s v).put r (.opened t rid a μ x k)).store rid y =
    lowered ((s.put r (.opened t rid b μ x k)).store rid y) (update v r a) := by
  refine congrArg (fun z => (⟨s.secrets, z, update s.batch rid (some y)⟩ : State E)) (funext fun r' => ?_)
  by_cases e : r' = r
  · subst e; simp only [State.put, State.store, update_self]; rfl
  · simp only [State.put, State.store, update_of_ne e]; rfl
theorem bare_opened (s : State E) (r rid x y) : bare C ((s.put r x).store rid y) = ((bare C s).put r (bareRun x)).store rid (bareBatch y) := by
  refine congrArg₂ (fun z z' => (⟨bareSecrets C s.secrets, z, z'⟩ : State E)) (funext fun r' => ?_) (funext fun r' => ?_)
  · exact apply_update (fun _ => bareRun) s.run r x r'
  · exact apply_update (fun _ => Option.map bareBatch) s.batch rid (some y) r'

/-! ## The states after the round -/
section
variable (F C) (e : Record) (t : Task) (x : Bodies) (kept : ByAttempt (Kept E))
def stateAfter (s : State E) (v : Digest) : State E := (s.put e.run (.opened t e.rid v e.μ x fun a =>
  if a ∈ e.attempts then kept a else none)).store e.rid (.ready t e.first x fun a => if a ∈ e.attempts then none else kept a)
def gatesSent : List Piece := (e.crew.erase e.party \ C).toList.map fun j => .gate (min e.party j) (max e.party j) (F.hash e.high) j
def lateAfter (u : Late) : Late where
  signers := update u.signers e.party (update (u.signers e.party) e.run e.signers)
  sent := gatesSent F C e ++ u.sent
  touched := e.attempts.toList.map (e.session F, ·) ++ u.touched
  hides := update u.hides (e.session F) fun a => if (e.session F, a) ∈ u.touched then u.hides (e.session F) a else
    (if a ∈ e.attempts then kept a else none).elim (u.hides (e.session F) a) (·.opener)
def ghostAfter (γ : Ghost E) : Ghost E := ⟨update γ.under e.party (update (γ.under e.party) e.run (F.hash e.low)),
  e.low :: e.high :: γ.hashed, e :: γ.opened, γ.seen ++ [(e.μ, e.msg)]⟩
def sideMid (side : Side E) (y : Digest × ByAttempt Opener × ByParty Key) : Side E := { side with
  below := update side.below e.party (update (side.below e.party) (F.hash e.high) y)
  sent := gatesSent F C e ++ side.sent
  signers := update side.signers e.party (update (side.signers e.party) e.run e.signers)
  view := update side.view e.party (update (side.view e.party) e.run (F.hash e.high))
  seen := side.seen ++ [(e.μ, e.msg)], hashed := e.low :: e.high :: side.hashed }
def sideAfter (side : Side E) (y : Digest × ByAttempt Opener × ByParty Key) : Side E :=
  let new := e.attempts.toList.map (e.session F, ·)
  { sideMid F C e side y with touched := new ++ side.touched, flipped := new.filter (· ∉ side.touched) ++ side.flipped }
def lowSent (g : (c : Cells) → c.Ans) (p : Secrets) : Digest × ByAttempt Opener × ByParty Key := (F.hash e.low, fun a =>
  if a ∈ e.attempts then some (xor (((kept a).map (·.opener)).getD 0) (maskOf F C g p e a)) else none, gatesOf F C g p e id)
def request (Z : Sizes) (table : Table) (seen : List (Bytes × Bytes)) : Command Graupel.types ⊕ Graupel.Input :=
  .inl (.sign ⟨⟨table.pk, committee (Z.f + 1) Z.N⟩, e.crew, firstOf seen e.μ e.msg, .inr (e.rid, e.attempts)⟩)
end
section
variable {e : Record} {t : Task} {x : Bodies} {kept : ByAttempt (Kept E)} {cmd : Command types}
theorem attempts_open (h : Logs F Z C table handle c u γ d) (asks : Crew.asked cmd = some (e.signers, e.msg, e.rid, e.attempts)) (y n y') :
    Graupel.attempts F.toPrimitives _ _ (d.log.add (.step e.party e.run (request e Z table γ.seen) y n)) ⊆
      attempts F Z (c.log.add (.step e.party e.run (.inl cmd) y' [])) := by
  rintro z ⟨j, run, q, I, ⟨o, n, m⟩, aux, mem⟩
  rcases List.mem_cons.1 m with m | m
  · cases m
    obtain ⟨a, b⟩ := Prod.mk.inj (Sum.inr.inj aux)
    exact ⟨_, _, cmd, _, _, _, ⟨_, _, List.mem_cons_self ..⟩, a ▸ asks, b ▸ mem⟩
  · exact attempts_add _ _ (h.attempts ⟨j, run, q, I, ⟨o, n, m⟩, aux, mem⟩)
variable (h : Rel F Z C g table handle c u γ d w side) (batch : (c.state e.party : State E).batch e.rid = some (.ready t e.first x kept))
  (full : e.attempts.Nonempty ∧ ∀ a ∈ e.attempts, (kept a).isSome)
include h batch full
theorem Rel.fresh {e' : Record} (m : e' ∈ γ.opened) (p : e'.party = e.party) (q : e'.rid = e.rid) {a} (ha : a ∈ e.attempts) :
    a ∉ e'.attempts := fun v => by
  have := (h.sound.records e' m).2.2.2.2.2.2.2.2
  rw [p, q, batch] at this
  have k := full.2 a ha
  rw [this a v] at k; cases k
theorem Rel.unread {a} (ha : a ∈ e.attempts) : u.hides (e.session F) a = 0 ∧ (e.session F, a) ∉ side.flipped ∧
    ((e.session F, a) ∈ u.touched → u.Open C handle (e.session F)) := by
  have no : ¬ ∃ e' ∈ γ.opened, e.session F = e'.session F ∧ a ∈ e'.attempts := fun ⟨e', m, q, v⟩ =>
    h.fresh batch full m (congrArg (·.party) q).symm (congrArg (·.rid) q).symm ha v
  exact ⟨(h.sound.hides _ a).resolve_right no, fun v => no (h.flipped _ _ v), fun v => (h.sound.touched _ a v).resolve_right no⟩
variable (one : OneSet) (hi : e.party ∉ C)
  (sound : Sound F Z C handle (update c.state e.party (stateAfter e t x kept (c.state e.party) (F.hash e.high)))
    (lateAfter F C e kept u) (ghostAfter F e γ)) (apart : Apart F.toPrimitives (e.low :: e.high :: side.hashed))
include one sound apart
omit batch full one sound in
theorem Rel.apart' : Apart F.toPrimitives (ghostAfter F e γ).hashed :=
  have sub := List.cons_subset_cons e.low (List.cons_subset_cons e.high h.hashed.1)
  fun x a y b => apart x (sub a) y (sub b)
theorem Rel.other {e' : Record} (m : e' ∈ γ.opened) (p : e'.party = e.party) : F.hash e'.high ≠ F.hash e.high := fun v => by
  obtain ⟨-, q, same, -⟩ := (one E F Z C handle _ _ _ sound (h.apart' apart) e' (List.mem_cons_of_mem _ m) e
    (List.mem_cons_self ..)).1 v
  obtain ⟨a, ha⟩ := full.1
  exact h.fresh batch full m p q ha (same ▸ ha)
theorem Rel.below_old {e' : Record} (m : e' ∈ γ.opened) (y) :
    (sideMid F C e side y).below e'.party (F.hash e'.high) = side.below e'.party (F.hash e'.high) := by
  show update side.below _ _ _ _ = _
  by_cases p : e'.party = e.party
  · rw [p, update_self, update_of_ne (h.other batch full one sound apart m p)]
  · erw [update_of_ne p]
omit h batch full one sound apart in
theorem secrets_after (j : Party) : ((update c.state e.party (stateAfter e t x kept (c.state e.party) (F.hash e.high)) j :
    (scheme F Z).State) : State E).secrets = (c.state j : State E).secrets := by
  by_cases p : j = e.party
  · subst p; erw [update_self]; rfl
  · erw [update_of_ne p]
include hi in
theorem Rel.opened (crew : e.crew = t.signers) (mu : e.μ = muOf g table.pk e.msg) (ok : Allowed F Z c.log e.party e.run (.inl cmd))
    (asks : Crew.asked cmd = some (e.signers, e.msg, e.rid, e.attempts))
    (signs : e.party ∈ e.signers → cmd = .sign ⟨holding Z table.pk, e.signers, e.msg, .opening e.rid e.attempts⟩)
    (grow : Grows u γ (lateAfter F C e kept u) (ghostAfter F e γ)) (m k) :
    let y := lowSent F C e kept g (c.state e.party : State E).secrets
    Rel F Z C g table handle
      (after F Z c e.party e.run (.inl cmd) (.openers (F.hash e.high) e.crew m k, stateAfter e t x kept (c.state e.party) (F.hash e.high)))
      (lateAfter F C e kept u) (ghostAfter F e γ) (Out.after F.toPrimitives _ _ d e.party e.run (request e Z table γ.seen)
        (.openers y.1 y.2.1 y.2.2, stateAfter e t x kept (d.state e.party) (F.hash e.low)))
      (after F Z w e.party e.run (.inl cmd) (.openers (F.hash e.high) e.crew m k,
        stateAfter e t x (fun a => (kept a).map blank) (w.state e.party) (F.hash e.low))) (sideAfter F C e side y) := by
  intro y
  have seen : ∀ e ∈ γ.opened, (e.μ, e.msg) ∈ γ.seen := fun e he => (h.sound.records e he).2.2.2.2.2.2.2.1
  have l := h.logs
  refine ⟨congrArg (Log.add · _) h.log, ⟨l.pub, ⟨fun j => (corrupt_step ..).trans (l.corrupt.1 j), fun j =>
      Iff.trans ⟨fun m => (List.mem_cons.1 m).elim nofun id, List.mem_cons_of_mem _⟩ (l.corrupt.2 j)⟩,
      fun _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; rfl) (l.quiet _ _ _ _ _), fun j r q ⟨o, n, m⟩ => ?_,
      (Nat.zero_add _).trans_le (l.blocks.trans (blocks_add ..)), attempts_open l asks _ _ _, fun j r q o n m => ?_,
      fun e' m => ?_, fun a ma b mb p q => ?_, fun z m => ?_⟩, sound, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj r => ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨List.cons_subset_cons _ (List.cons_subset_cons _ h.hashed.1), apart⟩, fun e' m => ?_,
    fun z a m => ?_, fun z m => (List.mem_append.1 m).elim (h.seen z) fun m => by rw [List.mem_singleton.1 m]; exact mu⟩
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact ⟨cmd, _, _, List.mem_cons_self ..⟩
    · obtain ⟨q', o, n, m⟩ := l.started j r q ⟨o, n, m⟩; exact ⟨q', o, n, List.mem_cons_of_mem _ m⟩
  · rcases List.mem_cons.1 m with m | m
    · cases m
      exact ⟨rfl, .inr ⟨e, List.mem_cons_self .., rfl, rfl, by rw [ghostAfter, firstOf_last], _, _, rfl⟩⟩
    · exact (l.events j r q o n m).imp_right fun s => s.grown seen grow (List.subset_cons_self ..)
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨cmd, _, _, asks, List.mem_cons_self .., signs⟩
    · obtain ⟨q, o, k, a, b, s⟩ := l.records e' m; exact ⟨q, o, k, a, List.mem_cons_of_mem _ b, s⟩
  · have new {b : Record} (mb : b ∈ γ.opened) (p : b.party = e.party) (q : b.run = e.run) : False :=
      let ⟨k, _, _, _, v, _⟩ := l.records b mb; ok.2.2 rfl k ⟨_, _, p ▸ q ▸ v⟩
    rcases List.mem_cons.1 ma with ea | ma <;> rcases List.mem_cons.1 mb with eb | mb
    exacts [ea.trans eb.symm, (new mb (ea ▸ p.symm) (ea ▸ q.symm)).elim, (new ma (eb ▸ p) (eb ▸ q)).elim, l.unique a ma b mb p q]
  · have old : .approval z ∈ u.sent := (List.mem_append.1 m).resolve_left fun m => by
      obtain ⟨_, -, v⟩ := List.mem_map.1 m; cases v
    obtain ⟨j, run, D, msg, v, a, lo, hi, ne, s⟩ := l.approvals z old
    exact ⟨j, run, D, msg, v, List.mem_cons_of_mem _ a, lo, hi, ne, grow.seen.subset s⟩
  · have := h.sizes j hj
    rwa [← secrets_after (e := e) (t := t) (x := x) (kept := kept)] at this
  · show update d.state _ _ j = Follow.lowered (update c.state _ _ j) (update γ.under _ _ j)
    by_cases p : j = e.party
    · subst p; erw [update_self, update_self, update_self, h.lowered _ hj]; exact lowered_opened ..
    · erw [update_of_ne p, update_of_ne p, update_of_ne p]; exact h.lowered j hj
  · show update w.state _ _ j = bare C (update d.state _ _ j)
    by_cases p : j = e.party
    · subst p; erw [update_self, update_self, h.copies _ hj, stateAfter, stateAfter, bare_opened]
      refine congrArg₂ (fun a b => ((bare C (d.state e.party)).put e.run (.opened t e.rid _ e.μ x a)).store e.rid
        (.ready t e.first x b)) (funext fun a => ?_) (funext fun a => ?_) <;> beta_reduce <;> split_ifs <;> rfl
    · erw [update_of_ne p, update_of_ne p]; exact h.copies j hj
  · show Shows (update side.view _ _ j r) (State.run (update c.state _ _ j) r)
    by_cases p : j = e.party
    · subst p; erw [update_self, update_self]
      show Shows _ (update (c.state e.party : State E).run _ _ r)
      by_cases q : r = e.run
      · subst q; erw [update_self, update_self]; rfl
      · erw [update_of_ne q, update_of_ne q]; exact h.views _ hj r
    · erw [update_of_ne p, update_of_ne p]; exact h.views j hj r
  · exact congrArg (fun s => update s e.party (update (s e.party) e.run e.signers)) h.same.1
  · exact congrArg (_ ++ ·) h.same.2.1
  · exact congrArg (_ ++ ·) h.same.2.2.1
  · exact congrArg (· ++ _) h.same.2.2.2
  · simp only [after]
    erw [secrets_after]
    have flips (z a) : (z, a) ∈ (sideAfter F C e side y).flipped ↔
        (z = e.session F ∧ a ∈ e.attempts ∧ (z, a) ∉ u.touched) ∨ (z, a) ∈ side.flipped := by
      simp only [sideAfter, h.same.2.2.1, List.mem_append, List.mem_filter, List.mem_map, mem_toList, Prod.mk.injEq, decide_eq_true_eq]
      exact or_congr_left ⟨fun ⟨⟨_, m, p, q⟩, v⟩ => ⟨p.symm, q ▸ m, v⟩, fun ⟨p, m, v⟩ => ⟨⟨a, m, p.symm, rfl⟩, v⟩⟩
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨fun a => ((kept a).map (·.opener)).getD 0, 
        (congrFun (update_self e'.party _ side.below) _).trans (update_self ..), fun a ha => ?_⟩
      obtain ⟨zero, no, -⟩ := h.unread batch full ha
      obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 (full.2 a ha)
      simp only [lateAfter, update_self, flips, ha, no, zero, ev, if_true, true_and, or_false]
      split_ifs <;> rfl
    · obtain ⟨o, own, hides⟩ := h.below e' m
      refine ⟨o, (h.below_old batch full one sound apart m y).trans own, fun a ha => ?_⟩
      have ne : e'.session F ≠ e.session F := fun v =>
        h.other batch full one sound apart m (congrArg (·.party) v) (congrArg (·.view) v)
      simp only [lateAfter, update_of_ne ne, flips, ne, false_and, false_or]
      exact hides a ha
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨a', ha, v⟩ := List.mem_map.1 (List.mem_filter.1 m).1
      cases v; exact ⟨e, List.mem_cons_self .., rfl, mem_toList.1 ha⟩
    · obtain ⟨e', m, v⟩ := h.flipped z a m; exact ⟨e', List.mem_cons_of_mem _ m, v⟩
end
end Graupel.Turns.Crew.Follow
