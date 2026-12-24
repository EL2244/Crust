import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreNumbersE
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
open Classical Finset Function Common Common.Hop MoulinMajority
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}
open List (Forall₂)

/-! ## Both games under translate -/
structure Paired (d : Dict G) (σ : Beside G) (d' : Dict G) (σ' : Beside G) : Prop where
  (tasks' : d'.tasks = d.tasks) (rids' : d'.rids = d.rids) (sids' : d'.sids = d.sids) (late' : d'.late = d.late) (stored' : d'.stored = d.stored) (aux : σ'.2 = σ.2)
  (ds : Dist (ids σ'.1.1)) (wr : WR (Kr (ids σ'.1.1)) σ.1.1 σ'.1.1) (sr : SR (Kr (ids σ'.1.1)) (d.late.lookup ·) σ.1.2 σ'.1.2)
  tasks : ∀ c t, d.tasks.lookup c = some t → ∃ a ∈ σ.1.1.runs[c]?, a.transcript.task = t
  rids : ∀ c a, σ.1.1.runs[c]? = some a → (d.rids.lookup c = none → a.transcript.past = []) ∧ ∀ x ∈ d.rids.lookup c, (a.transcript.past = [] → Mute a) ∧
    ∀ r ∈ a.transcript.past.getLast?, r.sid = x ∧ d.sids.lookup x = some (a.transcript.task, r.nonces)
  below : ∀ c, (d.rids.lookup c).isSome → c < σ.1.1.runs.length
  named : ∀ I ∈ ids σ.1.1, ∃ n, d.sids.lookup I.2.2 = some (I.1, n) ∧ I.2.1 = fun j => if j ∈ I.1.parties ∪ I.1.receivers then some (n j) else none
  runs : ∀ y ∈ d'.runs, ∃ I ∈ (ids σ'.1.1)[y.2]?, y.1 = code I.2.2
  keys : ∀ y ∈ d'.keys, ∃ J ∈ (made (ids σ'.1.1))[y.2]?, y.1 = code J.2.2
  stored : ∀ k ∈ d.stored, (d'.runs.lookup k.runNo).isSome ∧ (d'.keys.lookup k.keyNo).isSome
variable {d d' : Dict G} {σ σ' : Beside G}
theorem lookup_in {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h; simp [e]
theorem Paired.key (h : Paired d σ d' σ') {k} (m : k ∈ d.stored) : Kr (ids σ'.1.1) k (d'.key false k) := by
  obtain ⟨a, b⟩ := h.stored k m
  obtain ⟨n, a⟩ := Option.isSome_iff_exists.1 a; obtain ⟨n', b⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨I, u, e⟩ := h.runs _ (lookup_in a); obtain ⟨J, u', e'⟩ := h.keys _ (lookup_in b)
  simp only [Dict.key, a, b, Option.getD_some, Bool.false_eq_true, if_false]
  exact ⟨I, u, J, u', by rw [← e, ← e']⟩
theorem Paired.form (h : Paired d σ d' σ') : ∃ rs ks, d' = { d with runs := rs, keys := ks } :=
  ⟨d'.runs, d'.keys, by rw [← h.tasks', ← h.rids', ← h.sids', ← h.late', ← h.stored']⟩
def usedBy (o : Context G) (u : Used G) : Used G := ((o.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ u
/-- A move that calls no oracle, on both sides. -/
theorem lock_move (aux : σ'.2 = σ.2) (x x' : Move G) (n : x.isOra = false) (n' : x'.isOra = false) (o) {f : x.Reply → Calls G α} {g : x'.Reply → Calls G β}
    {Q : (x.Reply × World G) × State G → (x'.Reply × World G) × State G → Prop} {P : α × Beside G → β × Beside G → Prop}
    (h : ∀ T D wide, Lock Q (answer Task.plan (coded (modeOf T D wide)) x (σ.1.1.late Task.plan x) σ.1.2) (answer Task.plan (modeOf T D wide) x' (σ'.1.1.late Task.plan x') σ'.1.2))
    (k : ∀ y y', Q y y' → Lock P ((f y.1.1).serve codedHost ((y.1.2, y.2), σ.2.1, usedBy o σ.2.2)) ((g y'.1.1).serve (lazyHost false) ((y'.1.2, y'.2), σ.2.1, usedBy o σ.2.2))) :
    Lock P ((move x o >>= f).serve codedHost σ) ((move x' o >>= g).serve (lazyHost false) σ') := by
  obtain ⟨T, D, wide, e⟩ := fed_eq σ.2 o
  show Lock P (codedHost (.inl (x, o)) σ >>= _) (lazyHost false (.inl (x', o)) σ' >>= _)
  simp only [codedHost, lazyHost, n, n', aux, e, hostLate, host, Bool.false_eq_true, if_false, bind_map_left]
  exact (h T D wide).bind k
theorem left_look (f : _ → Calls G α) : (move .look >>= f).serve codedHost σ = (f (σ.1.1.tags, σ.1.1.runs.length)).serve codedHost σ := rfl
theorem right_look (f : _ → Calls G α) : (move .look >>= f).serve (lazyHost false) σ = (f (σ.1.1.tags, σ.1.1.runs.length)).serve (lazyHost false) σ := rfl
theorem left_late (f : _ → Calls G α) : (lateRuns >>= f).serve codedHost σ = (f σ.1.2.runs.length).serve codedHost σ :=
  congrArg (fun n => (f n).serve codedHost σ) (List.length_map _)
theorem right_late (f : _ → Calls G α) : (lateRuns >>= f).serve (lazyHost false) σ = (f σ.1.2.runs.length).serve (lazyHost false) σ :=
  congrArg (fun n => (f n).serve (lazyHost false) σ) (List.length_map _)
theorem left_stores (f : _ → Calls G α) : (stores >>= f).serve codedHost σ = (f (σ.1.2.stored.map fun y => (y.1, y.2.1))).serve codedHost σ := rfl
theorem right_stores (f : _ → Calls G α) : (stores >>= f).serve (lazyHost false) σ = (f (σ.1.2.stored.map fun y => (y.1, y.2.1))).serve (lazyHost false) σ := rfl
abbrev Both' (y y' : (α × Dict G) × Beside G) : Prop := y.1.1 = y'.1.1 ∧ Paired y.1.2 y.2 y'.1.2 y'.2
abbrev Locks (x : Step G) (d : Dict G) (σ : Beside G) (d' : Dict G) (σ' : Beside G) : Prop :=
  Lock Both' ((x.translate true d).serve codedHost σ) ((x.translate false d').serve (lazyHost false) σ')
variable (h : Paired d σ d' σ')
include h
theorem locks_abort (c) : Locks (.abort c) d σ d' σ' := by
  refine lock_move (f := fun y => pure (y, d)) (g := fun y => pure (y, d')) h.aux (.abort c) (.abort c) rfl rfl none (fun _ _ _ => lock_abort h.ds.fair h.wr c) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨e, rfl, rfl, wr, cm, q⟩
  have i : ids w' = ids σ'.1.1 := congrArg (List.map Prod.fst) cm
  rcases q with rfl | ⟨a, at', rfl⟩
  · exact .ret ⟨e, { h with aux := rfl, ds := i ▸ h.ds, wr := i ▸ wr, sr := i ▸ h.sr, runs := i ▸ h.runs, keys := i ▸ h.keys }⟩
  have lt := (List.getElem?_eq_some_iff.1 at').1
  refine .ret ⟨e, { h with
    aux := rfl, ds := i ▸ h.ds, wr := i ▸ wr, sr := i ▸ h.sr, runs := i ▸ h.runs, keys := i ▸ h.keys
    tasks := fun n t u => ?_, rids := fun n b u => ?_, below := fun n u => (h.below n u).trans_eq List.length_set.symm }⟩
  · obtain ⟨b, m, e⟩ := h.tasks n t u
    by_cases z : c = n
    · subst z; cases at'.symm.trans m; exact ⟨_, List.getElem?_set_self lt, e⟩
    · exact ⟨b, (List.getElem?_set_ne z).trans m, e⟩
  · by_cases z : c = n
    · subst z; cases (List.getElem?_set_self lt).symm.trans u
      exact ⟨(h.rids c a at').1, fun x m => ⟨fun _ => .inl rfl, ((h.rids c a at').2 x m).2⟩⟩
    · exact h.rids n b ((List.getElem?_set_ne z).symm.trans u)
theorem locks_sign (c ts m) : Locks (.sign c ts m) d σ d' σ' := by
  unfold Locks Step.translate; dsimp only; rw [left_late, right_late]
  refine lock_move (Q := fun y y' => y.1.2 = σ.1.1 ∧ y'.1.2 = σ'.1.1 ∧ SR (Kr (ids σ'.1.1)) (d.late.lookup ·) y.2 y'.2) h.aux (.online (.sign c ts m)) (.online (.sign c ts m)) rfl rfl none
    (fun _ _ _ => by exact (lock_sign h.ds.fair h.sr c ts m).bind fun _ _ z => .ret ⟨rfl, rfl, z.1⟩) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨rfl, rfl, sr⟩
  exact .ret ⟨h.sr.length, { h with aux := rfl, sr := sr }⟩
theorem locks_fast (c ts m x) : Locks (.fast c ts m x) d σ d' σ' := by
  unfold Locks Step.translate; dsimp only; rw [left_late, right_late]
  refine lock_move (Q := fun y y' => y.1.1 = y'.1.1 ∧ y.1.2 = σ.1.1 ∧ y'.1.2 = σ'.1.1 ∧ SR (Kr (ids σ'.1.1)) (d.late.lookup ·) y.2 y'.2) h.aux
    (.online (.fastSign c ts m x)) (.online (.fastSign c ts m x)) rfl rfl none
    (fun _ _ _ => by exact (lock_fastSign h.ds.fair h.sr c ts m x).bind fun _ _ z => .ret ⟨z.1, rfl, rfl, z.2⟩) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨e, rfl, rfl, sr⟩
  exact .ret ⟨Prod.ext h.sr.length e, { h with aux := rfl, sr := sr }⟩
theorem locks_onward (c r x) : Locks (.onward c r x) d σ d' σ' := by
  refine lock_move (f := fun y => pure (y, d)) (g := fun y => pure (y, d'))
    (Q := fun y y' => y.1.1 = y'.1.1 ∧ y.1.2 = σ.1.1 ∧ y'.1.2 = σ'.1.1 ∧ SR (Kr (ids σ'.1.1)) (d.late.lookup ·) y.2 y'.2) h.aux
    (.online (.fastNext c r x)) (.online (.fastNext c r x)) rfl rfl none
    (fun _ _ _ => by exact (lock_fastNext h.ds.fair h.sr c r x).bind fun _ _ z => .ret ⟨z.1, rfl, rfl, z.2⟩) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨e, rfl, rfl, sr⟩
  exact .ret ⟨e, { h with aux := rfl, sr := sr }⟩
theorem locks_test (c r) : Locks (.test c r) d σ d' σ' := by
  refine lock_move (f := fun y : MoulinHelped.Step => pure (!y matches .commit, d)) (g := fun y : MoulinHelped.Step => pure (!y matches .commit, d'))
    (Q := fun y y' : (MoulinHelped.Step × World G) × State G => (y.1.1 matches .commit) = (y'.1.1 matches .commit) ∧ y.1.2 = σ.1.1 ∧ y'.1.2 = σ'.1.1 ∧ y.2 = σ.1.2 ∧ y'.2 = σ'.1.2) h.aux
    (.online (.peek c r)) (.online (.peek c r)) rfl rfl none
    (fun _ _ _ => by exact (lock_peek h.ds.fair h.sr c r).bind fun _ _ z => .ret ⟨z.1, rfl, rfl, z.2⟩) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨e, rfl, rfl, rfl, rfl⟩
  exact .ret ⟨congrArg (!·) e, { h with aux := rfl }⟩
theorem locks_start (j t) : Locks (.start j t) d σ d' σ' := by
  obtain ⟨rs, ks, rfl⟩ := h.form
  unfold Locks Step.translate; dsimp only
  by_cases c : ∀ k ∈ keyIn t, k ∈ d.stored
  swap; · rw [if_neg c, if_neg c]; exact .ret ⟨rfl, h⟩
  rw [if_pos c, if_pos c, left_look, right_look]
  have tr : Tr (Kr (ids σ'.1.1)) t (Dict.task { d with runs := rs, keys := ks } false t) := by
    cases t; exacts [.keygen _, .batch _ _ (h.key (c _ rfl)), .reshare _ _ (h.key (c _ rfl))]
  rw [show d.task true t = t by cases t <;> rfl]
  refine lock_move h.aux (.start j t) (.start j _) rfl rfl none (fun _ _ _ => lock_start h.ds.fair h.wr h.sr tr j) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨rfl, rfl, wr, cm, q⟩
  have i : ids w' = ids σ'.1.1 := congrArg (List.map Prod.fst) cm
  rw [left_look, right_look]; dsimp only at *
  rw [← h.wr.runs.length_eq, ← wr.runs.length_eq]
  obtain rfl | rfl : w = σ.1.1 ∨ w = World.begun Task.plan σ.1.1 j t := q
  · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    exact .ret ⟨rfl, { h with aux := rfl, ds := i ▸ h.ds, wr := i ▸ wr, sr := i ▸ h.sr, runs := i ▸ h.runs, keys := i ▸ h.keys }⟩
  have lt : σ.1.1.runs.length < (World.begun Task.plan σ.1.1 j t).runs.length := by simp [World.begun]
  rw [if_pos lt, if_pos lt]
  refine .ret ⟨rfl, { h with
    tasks' := rfl, aux := rfl, ds := i ▸ h.ds, wr := i ▸ wr, sr := i ▸ h.sr, runs := i ▸ h.runs, keys := i ▸ h.keys
    tasks := fun n t u => ?_, rids := fun n b u => ?_, below := fun n u => (h.below n u).trans lt }⟩
  · by_cases z : n = σ.1.1.runs.length
    · subst z; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at u; exact ⟨_, List.getElem?_concat_length, u⟩
    · rw [List.lookup_cons, beq_false_of_ne z] at u; obtain ⟨b, m, e⟩ := h.tasks n t u
      exact ⟨b, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1).trans m, e⟩
  · rcases lt_or_ge n σ.1.1.runs.length with z | z
    · exact h.rids n b ((List.getElem?_append_left z).symm.trans u)
    · have e : b.transcript.past = [] := by
        have := List.mem_of_getElem? ((List.getElem?_append_right z).symm.trans u); rw [List.mem_singleton.1 this]
      exact ⟨fun _ => e, fun x m => absurd (h.below n (by rw [m]; rfl)) z.not_gt⟩
theorem locks_next (c r x) : Locks (.next c r x) d σ d' σ' := by
  obtain ⟨rs, ks, rfl⟩ := h.form
  unfold Locks Step.translate; dsimp only; rw [left_stores, right_stores]
  refine lock_move (x := .online (.next c r ⟨fun _ => none, x, ∅⟩)) (x' := .online (.next c r ⟨fun _ => none, x, ∅⟩))
    (Q := fun y y' => y.1.2 = σ.1.1 ∧ y'.1.2 = σ'.1.1 ∧ Ended (Kr (ids σ'.1.1)) (d.late.lookup ·) (d.late.lookup c) σ.1.2.runs.length σ.1.2
    (y.1.1, y.2) (y'.1.1, y'.2)) h.aux rfl rfl none (fun _ _ _ => by exact (lock_next h.ds.fair h.sr c r _).bind fun _ _ z => .ret ⟨rfl, rfl, z⟩) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨rfl, rfl, e, sr, -, l, gr, nb⟩
  rw [left_stores, right_stores]
  have st := sr.stored; have ln := h.sr.stored.length_eq
  dsimp only at *
  refine .ret ⟨e, ?_⟩
  have same : Paired d ((σ.1.1, s), σ.2.1, usedBy none σ.2.2) { d with runs := rs, keys := ks } ((σ'.1.1, s'), σ.2.1, usedBy none σ.2.2) := { h with aux := rfl, sr := sr }
  simp only [List.length_map, ← st.length_eq, ← ln, List.head?_map]
  rcases q : d.late.lookup c with _ | z
  · cases s.stored.head? <;> cases s'.stored.head? <;> exact same
  revert st; rcases p : s.stored with _ | ⟨k, _⟩ <;> rcases s'.stored with _ | ⟨k', _⟩ <;> rintro ⟨⟩
  · exact same
  rename_i v _
  simp only [List.head?_cons, Option.map_some]
  split_ifs with lt
  swap; · exact same
  obtain ⟨n₁, n₂⟩ : k.2.1.runNo = z.1 ∧ k.2.1.keyNo = z.2 := by
    rcases l with _ | ⟨k₀, l⟩
    · rw [← p, gr] at lt; exact (lt_irrefl _ lt).elim
    · rw [gr] at p; cases p; exact nb _ (.head _) z q
  obtain ⟨I, a, J, b, ek⟩ := v.2.1
  have grow {l : List (ℕ × ℕ)} {a b} (u : (l.lookup a).isSome) : ((l ++ [b]).lookup a).isSome := by rw [List.lookup_append, Option.isSome_or, u]; rfl
  refine { same with stored' := by rw [ek], runs := fun y m => ?_, keys := fun y m => ?_, stored := fun y m => ?_ }
  · rcases List.mem_append.1 m with m | m; exact h.runs y m
    cases List.mem_singleton.1 m; exact ⟨I, a, by rw [← n₁, ek]⟩
  · rcases List.mem_append.1 m with m | m; exact h.keys y m
    cases List.mem_singleton.1 m; exact ⟨J, b, by rw [← n₂, ek]⟩
  · rcases List.mem_cons.1 m with rfl | m
    · simp [List.lookup_append]
    · exact ⟨grow (h.stored y m).1, grow (h.stored y m).2⟩
theorem locks_reply (c r p o) : Locks (.reply c r p o) d σ d' σ' := by
  obtain ⟨rs, ks, rfl⟩ := h.form
  unfold Locks Step.translate; dsimp only
  rcases q : d.tasks.lookup c with _ | t
  · exact .ret ⟨rfl, h⟩
  dsimp only
  by_cases gd : (d.rids.lookup c).isNone ∧ ∃ x ∈ d.sids.lookup r.sid, x ≠ (t, r.nonces)
  · rw [if_pos gd, if_pos gd]; exact .ret ⟨rfl, h⟩
  rw [if_neg gd, if_neg gd, left_late, right_late]
  obtain ⟨a₀, at₀, rfl⟩ := h.tasks c t q
  obtain ⟨rids, sids, x, e₁, e₂, lx, rest, keep, r₁, sx, first⟩ : ∃ (rids : List (ℕ × Dig)) (sids : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))) (x : Dig),
      (if (d.rids.lookup c).isNone then { d with rids := (c, r.sid) :: d.rids, sids := (r.sid, a₀.transcript.task, r.nonces) :: d.sids } else d) = { d with rids := rids, sids := sids } ∧
      (if (d.rids.lookup c).isNone then { d with rids := (c, r.sid) :: d.rids, sids := (r.sid, a₀.transcript.task, r.nonces) :: d.sids, runs := rs, keys := ks }
        else { d with runs := rs, keys := ks }) = { d with rids := rids, sids := sids, runs := rs, keys := ks } ∧ rids.lookup c = some x ∧ (∀ e ≠ c, rids.lookup e = d.rids.lookup e) ∧
      (∀ y z, d.sids.lookup y = some z → sids.lookup y = some z) ∧ ∃ r₁ : Broadcast G, r₁.sid = x ∧
      (¬ Mute a₀ → (r :: a₀.transcript.past).getLast? = some r₁ ∧ sids.lookup x = some (a₀.transcript.task, r₁.nonces)) ∧
      ∀ r₂ ∈ a₀.transcript.past.getLast?, r₂.sid = x ∧ sids.lookup x = some (a₀.transcript.task, r₂.nonces) := by
    rcases z : d.rids.lookup c with _ | x
    · refine ⟨_, _, r.sid, rfl, rfl, by simp, fun e n => by rw [List.lookup_cons, beq_false_of_ne n], fun y v u => ?_,
        r, rfl, fun _ => ⟨by rw [(h.rids c _ at₀).1 z]; rfl, by simp⟩, by simp [(h.rids c _ at₀).1 z]⟩
      by_cases e : y = r.sid
      · subst e; simp only [List.lookup_cons, beq_self_eq_true]; exact congrArg some (by_contra fun n => gd ⟨by rw [z]; rfl, v, u, Ne.symm n⟩)
      · rw [List.lookup_cons, beq_false_of_ne e]; exact u
    · obtain ⟨m, l⟩ := (h.rids c _ at₀).2 x z
      refine ⟨d.rids, d.sids, x, rfl, rfl, z, fun _ _ => rfl, fun _ _ => id, ?_⟩
      rcases g : a₀.transcript.past.getLast? with _ | r₂
      · exact ⟨{ sid := x }, rfl, fun n => (n (m (List.getLast?_eq_none_iff.1 g))).elim, nofun⟩
      · exact ⟨r₂, (l _ g).1, fun _ => ⟨by rw [List.getLast?_cons, g]; rfl, (l _ g).2⟩, g ▸ l⟩
  rw [e₁, e₂]; dsimp only; rw [lx, Option.getD_some]
  obtain ⟨first, prior⟩ := first
  obtain ⟨tk, mu⟩ := rename_keeps (a := a₀) p.named
  have at₁ : (σ.1.1.late Task.plan (.reply c r p)).runs[c]? = some (a₀.rename Task.plan p.named) := by rw [late_at, at₀]; simp
  let late := (σ.1.2.runs.length, code x, (keyIn a₀.transcript.task).elim (code x) (·.keyNo)) :: d.late
  have nm (I : SessionId G) (n : ¬ Mute a₀) (u : (⟨a₀.transcript.task, r :: a₀.transcript.past⟩ : Transcript G).sid = some I) : ∃ n, sids.lookup I.2.2 = some (I.1, n) ∧
      I.2.1 = fun j => if j ∈ I.1.parties ∪ I.1.receivers then some (n j) else none := by
    rw [Transcript.sid, (first n).1] at u; cases u; exact ⟨r₁.nonces, (congrArg (sids.lookup ·) sx).trans (first n).2, rfl⟩
  refine lock_move h.aux (.reply c r p) (.reply c r p) rfl rfl o (fun _ _ _ => lock_reply (w := σ.1.1.late Task.plan (.reply c r p)) (w' := σ'.1.1.late Task.plan (.reply c r p))
    (L' := (late.lookup ·)) (r₁ := r₁) h.ds (h.wr.late h.ds.fair _) h.sr p at₁
    (fun n => tk ▸ (first (mt mu.2 n)).1) (fun n I m J m' e => ?_) (fun n lt => by simp only [late]; rw [List.lookup_cons, beq_false_of_ne lt.ne])
    (by simp [late, tk, sx])) ?_
  · obtain ⟨u, a, b⟩ := nm I (mt mu.2 n) (tk ▸ m); obtain ⟨u', a', b'⟩ := h.named J m'
    have := (keep _ _ a').symm.trans (e ▸ a); simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact Prod.ext this.1 (Prod.ext (by rw [b, b', this.1, this.2]) e)
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨e, ds, -, ⟨E, pre⟩, wr, hd, sr⟩
  rw [left_late, right_late]; dsimp only at *
  replace pre : ids w' = ids σ'.1.1 ++ E := pre
  obtain ⟨b, at₂, bt, bp⟩ := hd.run _ at₁
  have other (n : ℕ) (z : n ≠ c) : w.runs[n]? = σ.1.1.runs[n]? := by rw [hd.rest n z, late_at]; simp [z.symm]
  have go (late : List (ℕ × ℕ × ℕ)) (sr : SR (Kr (ids w')) (late.lookup ·) s s') : Paired { d with rids := rids, sids := sids, late := late } ((w, s), σ.2.1, usedBy o σ.2.2)
      { d with rids := rids, sids := sids, late := late, runs := rs, keys := ks } ((w', s'), σ.2.1, usedBy o σ.2.2) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ds, wr, sr, fun n t u => ?_, fun n a u => ?_, fun n u => ?_, fun I m => ?_, fun y m => ?_, fun y m => ?_, h.stored⟩
    · by_cases z : n = c
      · subst z; cases q.symm.trans u; exact ⟨b, at₂, bt.trans (congrArg _ tk)⟩
      · exact other n z ▸ h.tasks n t u
    · by_cases z : n = c
      · subst z; cases at₂.symm.trans u
        refine ⟨fun v => (by rw [lx] at v; cases v), fun x' m => ?_⟩
        cases lx.symm.trans m; rw [bt, tk]
        rcases bp with ⟨bp, n⟩ | ⟨bp, n⟩ <;> rw [bp, tk]
        · exact ⟨nofun, fun r₂ m => by cases (first (mt mu.2 n)).1.symm.trans m; exact ⟨sx, (first (mt mu.2 n)).2⟩⟩
        · exact ⟨fun _ => n, prior⟩
      · have := h.rids n a (other n z ▸ u); rw [show List.lookup n rids = _ from rest n z]
        exact ⟨this.1, fun x m => ⟨(this.2 x m).1, fun r m' => ⟨((this.2 x m).2 r m').1, keep _ _ ((this.2 x m).2 r m').2⟩⟩⟩
    · by_cases z : n = c
      · subst z; exact (List.getElem?_eq_some_iff.1 at₂).1
      · have := h.below n (rest n z ▸ u); rw [hd.len]; simpa [World.late] using this
    · rcases hd.passed I m with m | ⟨a, ma, n, u⟩
      · obtain ⟨u, a, b⟩ := h.named I m; exact ⟨u, keep _ _ a, b⟩
      · cases at₁.symm.trans ma; exact nm I (mt mu.2 n) (tk ▸ u)
    · obtain ⟨I, u, e⟩ := h.runs y m
      exact ⟨I, by rw [Option.mem_def, pre, List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1]; exact u, e⟩
    · obtain ⟨I, u, e⟩ := h.keys y m
      exact ⟨I, by rw [Option.mem_def, pre, show made (_ ++ E) = made _ ++ made E from List.filter_append .., List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1]; exact u, e⟩
  rw [← h.sr.length]
  rcases sr with ⟨sr, ln⟩ | ⟨sr, ln⟩ <;> rw [← sr.length, ln]
  · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; exact .ret ⟨congrArg (·, none) e, go d.late sr⟩
  · rw [if_pos (Nat.lt_succ_self _), if_pos (Nat.lt_succ_self _)]; exact .ret ⟨congrArg (·, _) e, go late sr⟩
theorem locks_deed (x : Deed G) : Lock Both' ((translate true x d).serve codedHost σ) ((translate false x d').serve (lazyHost false) σ') := by
  obtain ⟨z, u⟩ := σ; obtain ⟨z', u'⟩ := σ'; obtain rfl : u' = u := h.aux
  rcases x with (y | ⟨j, t⟩ | ⟨c, r, p, o⟩ | ⟨c, r, x⟩ | ⟨c, ts, m⟩ | c | ⟨c, ts, m, x⟩ | ⟨c, r, x⟩ | ⟨c, r⟩) | x | x
  · exact .ask _ fun _ => .ret ⟨rfl, h⟩
  exacts [locks_start h j t, locks_reply h c r p o, locks_next h c r x, locks_sign h c ts m, locks_abort h c, locks_fast h c ts m x, locks_onward h c r x,
    locks_test h c r,
    Lock.bind ((Lock.refl _).map (P' := fun y y' => y.1 = y'.1 ∧ y.2.1 = z ∧ y'.2.1 = z' ∧ y'.2.2 = y.2.2) fun _ _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl⟩)
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨e, e₁, e₂, e₃⟩ => by cases e₁; cases e₂; exact .ret ⟨e, { h with aux := e₃ }⟩,
    .ask _ fun _ => .ret ⟨rfl, h⟩]
theorem locks_all (C : Deeds G α) : Lock Both' ((C.serve (translate true) d).serve codedHost σ) ((C.serve (translate false) d').serve (lazyHost false) σ') := by
  induction C generalizing d σ d' σ' with
  | ret a => exact .ret ⟨rfl, h⟩
  | draw p k ih => exact .draw p fun b => ih b h
  | ask x k ih =>
    show Lock _ ((translate true x d >>= _).serve _ _) ((translate false x d' >>= _).serve _ _)
    rw [Sessions.serve_bind', Sessions.serve_bind']
    exact (locks_deed h x).bind fun y y' e => e.1 ▸ ih y.1.1 e.2
theorem same_forged (f : Claim) : KeyOnly.stock false false (passedOn G true f d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 =
    KeyOnly.stock false false (passedOn G false f d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2 := by
  have F := h.ds.fair
  rw [passedOn, passedOn, verdict_eq F h.sr, h.stored']
  congr 2; split_ifs with m
  · rw [List.findIdx_map, List.findIdx_map]
    exact rel_findIdx h.sr.stored fun a b v => decide_eq_decide.2 (F.iff _ _ _ _ v.2.1 (h.key m)).1
  · rw [List.length_map, List.length_map, h.sr.stored.length_eq]
omit h
/-- The numbers of the game serve as well as those of the scheme. -/
theorem renumbers {pick : Pick G α} {ver : Win → State G → X Bool} (same : ∀ d σ d' σ', Paired d σ d' σ' → ∀ f,
    ver (pick true f d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 = ver (pick false f d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2) (C : Deeds G α) :
    (codedBy G ver).chance (through pick true C) ≤ (lazilyBy G ver false).chance (through pick false C) := by
  have start : Paired (G := G) {} (GameState.init, {}, []) {} (GameState.init, {}, []) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, .nil, ⟨.nil, .nil, .nil, .nil⟩, ⟨fun _ => .none, .nil, .nil, .nil, rfl, .nil, .nil, .nil⟩, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  rw [codedBy, lazilyBy, chance_on, chance_on]
  refine (congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) ?_).le
  simp only [Hop.play, through, pure_bind, Sessions.serve_bind', LawfulMonad.bind_assoc]
  exact Lock.eq ((locks_all start C).bind fun y y' e => by
    have : ((lastBy pick y'.1.1 y.1.2 true).serve codedHost y.2 >>= fun r => down (ver r.1 r.2.1.2)) =
      ((lastBy pick y'.1.1 y'.1.2 false).serve (lazyHost false) y'.2 >>= fun r => down (ver r.1 r.2.1.2)) := congrArg down (same _ _ _ _ e.2 _)
    rw [e.1, this]; exact .refl _)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
