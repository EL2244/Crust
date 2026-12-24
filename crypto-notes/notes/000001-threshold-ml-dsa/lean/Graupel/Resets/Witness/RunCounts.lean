import Graupel.Resets.Witness.Run
import Graupel.Witness.Run
/-! # Graupel under copies: an honest batch, and the rule on opened messages -/
noncomputable section
namespace Graupel.Resets.Control
open Classical Finset Function Common Graupel.Control
variable {E : Evaluator} {F : Primitives E} {T N r : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {w : World E}
  {t : Task} {z : Party → Seed} {D : Dealt} {P : Party → Process E} {x : Input}

/-! ## One process for each signer -/
/-- The world holds the process P j for each signer j. -/
structure Lined (D : Dealt) (t : Task) (w : World E) (P : Party → Process E) : Prop where
  (table : w.table = D.table) (procs : w.procs = t.signers.toList.map P) (party : ∀ j, (P j).start.party = j)
theorem Lined.mem (h : Lined D t w P) {p} : p ∈ w.procs ↔ ∃ j ∈ t.signers, P j = p := by simp [h.procs]
theorem Lined.within (h : Lined D t w P) (short : ∀ j ∈ t.signers, (P j).past.length ≤ 4) : w.Within C := by
  let l := w.procs.flatMap (·.past)
  have n : w.procs.length ≤ 128 := by simpa [h.procs] using card_le_univ t.signers
  have m : l.length ≤ 128 * 4 := by
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 4 fun k u => ?_).trans (by simpa using Nat.mul_le_mul_right 4 n)
    obtain ⟨p, v, rfl⟩ := List.mem_map.1 u
    obtain ⟨j, v', rfl⟩ := h.mem.1 v
    exact short j v'
  have few {β γ : Type} (s : Finset β) (f : Event E × β → γ) {U : Set γ} (u : ∀ y ∈ U, ∃ e ∈ l, ∃ b ∈ s, f (e, b) = y) :
      U.ncard ≤ 128 * 4 * #s := by
    refine (Set.ncard_le_ncard (t := ↑((l.toFinset ×ˢ s).image f)) fun y v => ?_).trans ?_
    · obtain ⟨e, a, b, c, rfl⟩ := u y v
      exact mem_coe.2 (mem_image_of_mem _ (mem_product.2 ⟨List.mem_toFinset.2 a, c⟩))
    · rw [Set.ncard_coe_finset]
      exact card_image_le.trans ((card_product ..).trans_le (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans m)))
  refine ⟨fun t' L j => ?_, (sum_le_card_nsmul _ _ (8 * 512) fun y _ => Nat.mul_le_mul y.task.extra.2 (max_le (by decide) ?_)).trans ?_, ?_⟩
  · obtain ⟨k, a⟩ := j.1
    obtain ⟨y, u⟩ := j.2 k a
    refine ⟨k, a, y, u, fun p b p' b' c c' => .inl ?_⟩
    obtain ⟨i, -, rfl⟩ := h.mem.1 b
    obtain ⟨i', -, rfl⟩ := h.mem.1 b'
    obtain rfl : i = i' := by rw [← h.party i, ← h.party i', c, c']
    exact List.suffix_rfl
  · refine few {()} (fun y => match y.1.input with | .coinCommitments L => L | _ => fun _ => none) ?_
    rintro L ⟨p, a, -, e, b, c, -⟩
    exact ⟨e, List.mem_flatMap.2 ⟨p, a, b⟩, (), mem_singleton_self _, by simp only [c]⟩
  · have := List.toFinset_card_le (w.procs.map (·.start))
    rw [List.length_map] at this
    rw [smul_eq_mul]; omega
  · refine (few univ (fun y => (match y.1.input with | .sign _ rid _ _ => rid | _ => 0, y.2)) ?_).trans (by simp)
    rintro ⟨rid, a⟩ ⟨p, u, e, b, _, _, _, c, -⟩
    exact ⟨e, List.mem_flatMap.2 ⟨p, u, b⟩, a, mem_univ _, by simp only [c]⟩
theorem set_map {α β : Type} [DecidableEq α] {l : List α} (nd : l.Nodup) {j} (m : j ∈ l) (f : α → β) (b : β) :
    (l.map f).set (l.idxOf j) b = l.map (update f j b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    by_cases e : i = j
    · subst e
      simp only [List.idxOf_cons_self, List.map_cons, List.set_cons_zero, update_self]
      exact congrArg _ (List.map_congr_left fun k u => (update_of_ne (fun c : k = i => out (c ▸ u)) ..).symm)
    · simp only [List.idxOf_cons_ne _ e, List.map_cons, List.set_cons_succ, update_of_ne e,
        ih nd ((List.mem_cons.1 m).resolve_left (Ne.symm e))]
theorem plays_then {α β : Type} {p : Player α} {f : α → Player β} {s : World E × Unit} {R R'} (h : Sure g (p.serve (host F C) s) R)
    (h' : ∀ y, R y → Sure g ((f y.1).serve (host F C) y.2) R') : Sure g ((p >>= f).serve (host F C) s) R' :=
  sure_serve_bind.2 (h.mono h')
theorem plays_call {x : Move} {s : World E × Unit} {R} (h : Sure g (host F C x s) R) : Sure g ((call x).serve (host F C) s) R :=
  sure_bind.2 h
theorem round_steps (k : List Party) (nd : k.Nodup) (sub : ∀ j ∈ k, j ∈ t.signers) (h : Lined D t w P)
    (takes : ∀ j ∈ k, Takes ((P j).past.map (·.run)) r x) {Q : Party → Output × State E → Prop} (live : ∀ j y, Q j y → y.1 ≠ .refused)
    (spec : ∀ j ∈ k, Sure (answers F g (P j).state.secrets.keys) (step (P j).state r x) (Q j)) :
    Sure g ((round t.signers.toList r x k).serve (host F C) (w, ())) fun y => ∃ P', Lined D t y.2.1 P' ∧
      (∀ j ∈ k, ∃ o, y.1 j = some o ∧ Q j (o, (P' j).state) ∧ (P' j).past = ⟨r, (P j).state.run r, x, o⟩ :: (P j).past) ∧
      ∀ j ∉ k, y.1 j = none ∧ P' j = P j := by
  induction k generalizing w P with
  | nil => exact ⟨P, h, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons j k ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have m := mem_toList.2 (sub j (.head _))
    have other {i} (u : i ∈ k) : i ≠ j := fun e => out (e ▸ u)
    have one : Sure g (host F C (.feed (t.signers.toList.idxOf j) r x) (w, ())) fun y => ∃ v, Q j v ∧
        y = (v.1, { w with procs := t.signers.toList.map (update P j ((P j).after r x v)) }, ()) := by
      simp only [hosting, h.procs, List.getElem?_map, List.getElem?_idxOf m, Option.map_some, if_pos (takes j (.head _)),
        set_map t.signers.nodup_toList m]
      exact sure_map.2 ((Sure.serve (by rintro (_ | _ | _) <;> rfl) (spec j (.head _))).mono fun y u => ⟨y.1, u.1, rfl⟩)
    refine plays_then (plays_call one) ?_
    rintro _ ⟨v, q, rfl⟩
    have e : (P j).after r x v = ⟨(P j).start, v.2, ⟨r, (P j).state.run r, x, v.1⟩ :: (P j).past⟩ := if_neg (live j v q)
    refine plays_then (ih (P := update P j ((P j).after r x v)) nd (fun i u => sub i (.tail _ u))
      ⟨h.table, rfl, fun i => ?_⟩ (fun i u => ?_) fun i u => ?_) ?_
    · by_cases c : i = j
      exacts [by rw [c, update_self, e]; exact h.party j, by rw [update_of_ne c]; exact h.party i]
    · rw [update_of_ne (other u)]; exact takes i (.tail _ u)
    · rw [update_of_ne (other u)]; exact spec i (.tail _ u)
    rintro y ⟨P', a, b, c⟩
    refine ⟨P', a, fun i u => ?_, fun i u => ?_⟩
    · rcases List.mem_cons.1 u with rfl | u
      · have s := (c i out).2.trans ((update_self ..).trans e)
        exact ⟨v.1, update_self .., s ▸ q, s ▸ rfl⟩
      · obtain ⟨o, s, s'⟩ := b i u
        rw [update_of_ne (other u)] at s'
        exact ⟨o, (update_of_ne (other u) ..).trans s, s'⟩
    · have ne : i ≠ j := fun e => u (e ▸ .head _)
      have s := c i fun v => u (.tail _ v)
      exact ⟨(update_of_ne ne ..).trans s.1, s.2.trans (update_of_ne ne ..)⟩
/-- The past has at most n steps, each in run 0 and none of them a step of signing. -/
def Quiet (p : Process E) (n : ℕ) : Prop :=
  p.past.length ≤ n ∧ ∀ e ∈ p.past, e.run = 0 ∧ (∀ S rid I m, e.input ≠ .sign S rid I m) ∧ ∀ o, e.input ≠ .openers o
/-- A round of the batch with all signers. -/
theorem round_all {n} (h : Lined D t w P) (quiet : ∀ j ∈ t.signers, Quiet (P j) n) (a : ∀ t, x ≠ .start t)
    (b : ∀ S rid I m, x ≠ .sign S rid I m) (c : ∀ o, x ≠ .openers o) {Q : Party → Output × State E → Prop}
    (live : ∀ j y, Q j y → y.1 ≠ .refused)
    (spec : ∀ j ∈ t.signers, Sure (answers F g (P j).state.secrets.keys) (step (P j).state 0 x) (Q j)) :
    Sure g ((round t.signers.toList 0 x t.signers.toList).serve (host F C) (w, ())) fun y => ∃ P', Lined D t y.2.1 P' ∧
      (∀ j ∈ t.signers, Quiet (P' j) (n + 1)) ∧ (∀ j ∈ t.signers, ∃ o, y.1 j = some o ∧ Q j (o, (P' j).state)) ∧
      ∀ j ∉ t.signers, y.1 j = none := by
  refine (round_steps _ t.signers.nodup_toList (fun _ => mem_toList.1) h (fun _ _ => ?_) live fun j m => spec j (mem_toList.1 m)).mono ?_
  · cases x <;> first | exact (a _ rfl).elim | exact (b _ _ _ _ rfl).elim | trivial
  rintro y ⟨P', u, v, s⟩
  refine ⟨P', u, fun j m => ?_, fun j m => (v j (mem_toList.2 m)).imp fun _ e => ⟨e.1, e.2.1⟩, fun j m => (s j (mt mem_toList.1 m)).1⟩
  obtain ⟨o, -, -, e⟩ := v j (mem_toList.2 m)
  rw [Quiet, e]
  exact ⟨Nat.succ_le_succ (quiet j m).1, List.forall_mem_cons.2 ⟨⟨rfl, b, c⟩, (quiet j m).2⟩⟩

/-! ## The batch -/
variable (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
include many good
theorem starts_steps (k : List Party) (sub : ∀ j ∈ k, j ∈ t.signers) (h : w.dealt = D.state E T N) :
    let tid := F.hash (.task D.handle t)
    let u (j : Party) : Opener := F.prf (D.K (min j j, max j j)) (.coins j (z j) .coinOpener ⟨tid, 0, 0⟩)
    let c (j : Party) := (g (.coinCommit tid j (u j))).1
    Sure g ((starts t z k).serve (host F C) (w, ())) fun y => y.2.1 = { w with procs := w.procs ++ k.map fun j =>
        ⟨⟨j, z j, t⟩, (D.state E T N j).put 0 (.coinCommitted t (z j) tid (u j) (c j)), []⟩ } ∧
      (∀ j ∈ k, y.1 j = some (.coinCommitment (c j))) ∧ ∀ j ∉ k, y.1 j = none := by
  intro tid u c
  induction k generalizing w with
  | nil => exact ⟨by simp, nofun, fun _ _ => rfl⟩
  | cons j k ih =>
    have m := sub j (.head _)
    have one : Sure g (host F C (.start ⟨j, z j, t⟩) (w, ())) (· = (.coinCommitment (c j), { w with procs := w.procs ++
        [⟨⟨j, z j, t⟩, (D.state E T N j).put 0 (.coinCommitted t (z j) tid (u j) (c j)), []⟩] }, ())) := by
      simp only [hosting, if_neg (good j m).2]
      rw [h]
      simp only [begin]
      erw [if_pos ⟨m, many, fun i n => (good i n).1⟩]
      exact congrArg (Output.coinCommitment (c j), ·, ()) (if_neg (by nofun))
    refine plays_then (plays_call one) ?_
    rintro _ rfl
    refine plays_then (ih (fun i n => sub i (.tail _ n)) h) ?_
    rintro y ⟨a, b, d⟩
    refine ⟨a.trans (by simp), fun i n => ?_, fun i n => (update_of_ne (fun e : i = j => n (e ▸ .head _)) ..).trans (d i fun v => n (.tail _ v))⟩
    by_cases e : i = j
    exacts [e ▸ update_self .., (update_of_ne e ..).trans (b i ((List.mem_cons.1 n).resolve_left e))]
variable (any : t.signers.Nonempty) (passes : ∀ id, E.passes (E.eval D.table (g (.streams id))))
include any passes
theorem plays_prepare : Sure g ((prepare t z).serve (host F C) (⟨D.table, D.state E T N, []⟩, ())) fun r => ∃ P, Lined D t r.2.1 P ∧
    (∀ j ∈ t.signers, Quiet (P j) 3) ∧ ∃ view x, ∀ j ∈ t.signers, (P j).state.secrets = (D.state E T N j).secrets ∧
      (P j).state.run 1 = .idle ∧ ∃ kept, (P j).state.batch r.1 = some (.ready t view x kept) ∧ ∀ a, (kept a).isSome ↔ t.Has a := by
  obtain ⟨j₀, m₀, head⟩ : ∃ j ∈ t.signers, t.signers.toList.head? = some j := by
    cases e : t.signers.toList with
    | nil => exact (any.ne_empty (toList_eq_nil.1 e)).elim
    | cons j l => exact ⟨j, mem_toList.1 (e ▸ .head _), rfl⟩
  unfold prepare
  refine plays_then (starts_steps many good _ (fun _ => mem_toList.1) rfl) ?_
  generalize F.hash (.task D.handle t) = tid
  generalize (fun j : Party => (F.prf (D.K (min j j, max j j)) (.coins j (z j) .coinOpener ⟨tid, 0, 0⟩) : Opener)) = u
  simp only [mem_toList]
  rintro ⟨r, w, ⟨⟩⟩ ⟨rfl, hr, no⟩
  dsimp only at hr no ⊢
  generalize eL : (fun j => commitmentIn (r j)) = L
  have hL j (m : j ∈ t.signers) : L j = some (g (.coinCommit tid j (u j))).1 := by rw [← eL]; exact congrArg commitmentIn (hr j m)
  have onL : On (· ∈ t.signers) L := on_of (fun j m => by rw [hL j m]; rfl) fun j m => by rw [← eL]; exact congrArg commitmentIn (no j m)
  refine plays_then (round_all (n := 0) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ => ⟨le_rfl, fun _ m => (List.not_mem_nil m).elim⟩) (by nofun) (by nofun) (by nofun)
    (Q := fun j y => y = (.coinOpener (u j), State.put ((D.state E T N j).put 0 (.coinCommitted t (z j) tid (u j) (g (.coinCommit tid j (u j))).1))
      0 (.coinOpened t (z j) tid (u j) L))) (by rintro _ _ rfl; nofun) fun j m => step_commitments rfl ⟨onL, hL j m⟩) ?_
  rintro ⟨r, w', ⟨⟩⟩ ⟨P', sh, qu, yes, no⟩
  have hr j (m : j ∈ t.signers) : r j = some (.coinOpener (u j)) := (yes j m).elim fun _ v => v.1.trans (congrArg (some ·.1) v.2)
  have hw' j (m : j ∈ t.signers) : (P' j).state = State.put ((D.state E T N j).put 0 (.coinCommitted t (z j) tid (u j)
      (g (.coinCommit tid j (u j))).1)) 0 (.coinOpened t (z j) tid (u j) L) := (yes j m).elim fun _ v => congrArg (·.2) v.2
  dsimp only at no sh ⊢
  have id' j (m : j ∈ t.signers) : (P' j).state.secrets = (D.state E T N j).secrets := by rw [hw' j m]; rfl
  generalize eo : (fun j => openerIn (r j)) = o
  have ho j (m : j ∈ t.signers) : o j = some (u j) := by rw [← eo]; exact congrArg openerIn (hr j m)
  have ono : On (· ∈ t.signers) o := on_of (fun j m => by rw [ho j m]; rfl) fun j m => by rw [← eo]; exact congrArg openerIn (no j m)
  generalize erid : batchId F g D.table t tid L o = rid
  refine plays_then (round_all sh qu (by nofun) (by nofun) (by nofun) (by rintro _ _ ⟨_, rfl, -⟩; nofun) fun j m => step_openers (rid := rid)
    (by rw [hw' j m]; rfl) ⟨ono, by rw [id' j m]; exact ho j m⟩ (fun i n => by rw [ho i n]; exact hL i n) (by rw [id' j m]; exact passes)
    (fun _ => by rw [hw' j m]; rfl) (by rw [id' j m]; exact erid.symm)) ?_
  rintro ⟨r, w'', ⟨⟩⟩ ⟨P'', sh, qu, yes, no⟩
  have one j (m : j ∈ t.signers) : ∃ k : ByAttempt (Kept E × Digest × Rounded),
      r j = some (.commitments rid fun a => (k a).map (·.2)) ∧ (P'' j).state = (State.put (P' j).state 0 (.bound rid)).store rid
        (.committed t fun a => (k a).map fun v => (v.1, v.2.1)) ∧ ∀ a, (k a).isSome ↔ t.Has a :=
    (yes j m).elim fun _ u => u.2.imp fun _ e => ⟨u.1.trans (congrArg (some ·.1) e.1), congrArg (·.2) e.1, fun a => (e.2 a).1⟩
  choose! k hr hw'' hk using one
  dsimp only at no sh ⊢
  have hy j (m : j ∈ t.signers) : batchIn (r j) = (rid, fun a => (k j a).map (·.2)) := congrArg batchIn (hr j m)
  have hn j (m : j ∉ t.signers) : batchIn (r j) = (0, fun _ => none) := congrArg batchIn (no j m)
  rw [head, Option.bind_some, hy j₀ m₀]
  generalize ex : (fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1)) : Bodies) = x
  have hx a j (m : j ∈ t.signers) : (x a).2 j = (k j a).map (·.2.1) := by simp [← ex, hy j m, Function.comp_def]
  have same j (m : j ∈ t.signers) : (P'' j).state.secrets = (D.state E T N j).secrets := by rw [hw'' j m]; exact id' j m
  refine plays_then (round_all sh qu (by nofun) (by nofun) (by nofun) (Q := fun j y => y = (.done, (State.put (P'' j).state 0 .idle).store rid
      (.ready t (F.hash (.bodies rid x)) x fun a => (k j a).map (·.1)))) (by rintro _ _ rfl; nofun)
    fun j m => (step_bodies (t := t) (kept := fun a => (k j a).map fun v => (v.1, v.2.1)) (by rw [hw'' j m]; rfl)
      (by rw [hw'' j m]; exact update_self ..) fun a => ⟨fun i => ?_, ?_⟩).mono (by simp [Function.comp_def])) ?_
  · by_cases n : i ∈ t.signers
    · simp [hx a i n, hk i n a, n]
    · simp [← ex, hn i n, n]
  · rw [same j m]
    cases e : k j a with
    | some v => exact (hx a j m).trans (by rw [e]; rfl)
    | none =>
      have out : ¬ t.Has a := fun h => by simpa [e] using (hk j m a).2 h
      show (x a).1 = 0
      rw [← ex]
      dsimp only
      refine sum_eq_zero fun i _ => ?_
      by_cases n : i ∈ t.signers
      · simp [hy i n, Option.not_isSome_iff_eq_none.1 (mt (hk i n a).1 out)]
      · simp [hn i n]
  rintro ⟨r, v, ⟨⟩⟩ ⟨V, sh, qu, yes, -⟩
  refine ⟨V, sh, qu, F.hash (.bodies rid x), x, fun j m => ?_⟩
  have e : (V j).state = (State.put (P'' j).state 0 .idle).store rid (.ready t (F.hash (.bodies rid x)) x fun a => (k j a).map (·.1)) :=
    (yes j m).elim fun _ u => congrArg (·.2) u.2
  dsimp only
  rw [e]
  exact ⟨same j m, by rw [hw'' j m, hw' j m]; rfl, _, update_self .., fun a => by simpa using hk j m a⟩

/-! ## The request -/
theorem plays_request {I : Finset Attempt} {msg} (some : I.Nonempty) (has : ∀ a ∈ I, t.Has a) {S : Finset Party} (sub : S ⊆ t.signers)
    {f : ByParty Output → Player (Bytes × Sig)} {R} (h : ∀ w P rid view u, Lined D t w P → w.Within C →
      (∀ j ∈ S, (P j).Opened ⟨t.signers, rid, I, msg⟩ ⟨view, fun _ _ => none, fun _ => none, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ 1) →
      (∀ j ∈ t.signers, ∀ e ∈ (P j).past, (∀ o, e.input ≠ .openers o) ∧
        ∀ S' rid' I' m, e.input = .sign S' rid' I' m → S' = t.signers ∧ j ∈ S) →
      Sure g ((f u).serve (host F C) (w, ())) R) :
    Sure g ((prepare t z >>= fun rid => round t.signers.toList 1 (.sign t.signers rid I msg) S.toList >>= f).serve (host F C)
      (⟨D.table, D.state E T N, []⟩, ())) R := by
  refine plays_then (plays_prepare many good any passes) ?_
  rintro ⟨rid, w, ⟨⟩⟩ ⟨P, sh, qu, view, x, st⟩
  choose! sec idle kept batch full using st
  refine plays_then (round_steps (r := 1) (x := .sign t.signers rid I msg) _ S.nodup_toList
    (fun j m => sub (mem_toList.1 m)) sh (fun j m => ⟨one_ne_zero, fun c => ?_⟩)
    (Q := fun _ y => ∃ u v, y.1 = .openers (F.hash (.request view I (digestOf g D.table.pk msg))) u v) (by rintro _ _ ⟨_, _, e⟩; rw [e]; nofun)
    fun j m => have n := sub (mem_toList.1 m); (step_sign (μ := digestOf g D.table.pk msg) (idle j n) (batch j n)
      ⟨some, fun a u => (full j n a).2 (has a u)⟩ (by rw [sec j n]; rfl) rfl).mono (by rintro _ rfl; exact ⟨_, _, rfl⟩)) ?_
  · obtain ⟨e, u, v⟩ := List.mem_map.1 c
    exact one_ne_zero (v.symm.trans ((qu j (sub (mem_toList.1 m))).2 e u).1)
  rintro ⟨u, w', ⟨⟩⟩ ⟨P', sh', yes, no⟩
  simp only [mem_toList] at yes no
  refine h w' P' rid (F.hash (.request view I (digestOf g D.table.pk msg))) u sh'
    (sh'.within fun j m => ?_) (fun j m => ?_) fun j m => ?_
  · by_cases n : j ∈ S
    · obtain ⟨_, -, -, e⟩ := yes j n
      rw [e]; exact Nat.succ_le_succ (qu j m).1
    · rw [(no j n).2]; exact (qu j m).1.trans (by decide)
  · obtain ⟨_, -, q, e⟩ := yes j m
    rw [Process.Opened, e]
    exact ⟨_, .head _, rfl, rfl, q⟩
  · have old (e) (v : e ∈ (P j).past) : (∀ o, e.input ≠ .openers o) ∧
        ∀ S' rid' I' m, e.input = .sign S' rid' I' m → S' = t.signers ∧ j ∈ S :=
      ⟨((qu j m).2 e v).2.2, fun _ _ _ _ c => (((qu j m).2 e v).2.1 _ _ _ _ c).elim⟩
    by_cases n : j ∈ S
    · obtain ⟨_, -, -, e⟩ := yes j n
      rw [e]; exact List.forall_mem_cons.2 ⟨⟨nofun, fun _ _ _ _ c => ⟨by cases c; rfl, n⟩⟩, old⟩
    · rw [(no j n).2]; exact old
omit many good any passes
theorem counts : Counts := fun E F T N C t z I msg any many good some has passes => by
  have late (k) (hk : ∀ (p : Process E) q y r d, p.Reached F q y r d k → p.Answered q y r) : forge F T N C k (fun y => do
      let _ ← round t.signers.toList 1 (.sign t.signers (← prepare t z) I msg) t.signers.toList; breaker y.1.pk msg) = 1 :=
    chance_sure (b := true) fun _ D _ o => plays_request many good any (fun _ => passes ..) some has subset_rfl
      fun w P _ _ _ sh ok _ no => (plays_breaker (T := T) (N := N) ..).mono (by
        rintro _ rfl
        rw [← sh.table] at o ⊢
        refine sure_verdict o ?_ (iff_of_true ok rfl)
        rintro ⟨q, y, -, ⟨j, m⟩, all⟩
        obtain ⟨p, n, -, r, a⟩ := all j m
        obtain ⟨i, n', rfl⟩ := sh.mem.1 n
        obtain ⟨e, u, -, v, -⟩ := (hk _ _ _ _ _ a).2.2.1
        exact (no i n' e u).1 _ v)
  refine ⟨chance_sure (b := false) fun _ D _ _ => plays_request many good any (fun _ => passes ..) some has subset_rfl
    fun w P rid view _ sh _ yes _ => (plays_breaker (T := T) (N := N) ..).mono ?_, fun j m => chance_sure (b := true) fun _ D _ o =>
      plays_request many good any (fun _ => passes ..) some has (erase_subset ..)
        fun w P _ _ _ sh ok _ no => (plays_breaker (T := T) (N := N) ..).mono ?_, late _ fun _ _ _ _ _ => id, late _ fun _ _ _ _ _ a => a.1⟩
  · rintro _ rfl
    exact sure_map.2 (sure_all _ fun _ => decide_eq_false fun a => a.2.1 ⟨⟨t.signers, rid, I, msg⟩, _, rfl,
      any.imp fun j m => mem_sdiff.2 ⟨m, (good j m).2⟩,
      fun j m => ⟨P j, sh.mem.2 ⟨j, (mem_sdiff.1 m).1, rfl⟩, sh.party j, 1, yes j (mem_sdiff.1 m).1⟩⟩)
  · rintro _ rfl
    rw [← sh.table] at o ⊢
    refine sure_verdict o ?_ (iff_of_true ok rfl)
    rintro ⟨q, y, -, ⟨i, n⟩, all⟩
    have seen {i} (n : i ∈ q.signers \ C) : q.signers = t.signers ∧ i ∈ t.signers.erase j := by
      obtain ⟨p, a, b, r, e, u, -, v, -⟩ := all i n
      obtain ⟨k, a', rfl⟩ := sh.mem.1 a
      rw [← b, sh.party k]
      exact (no k a' e u).2 _ _ _ _ v
    exact notMem_erase _ _ (seen (mem_sdiff.2 ⟨(seen n).1 ▸ m, (good j m).2⟩)).2
theorem claims : Claims := ⟨begins, won, copies, counts⟩
end Graupel.Resets.Control
