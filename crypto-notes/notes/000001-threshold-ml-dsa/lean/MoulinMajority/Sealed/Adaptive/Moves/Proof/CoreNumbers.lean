import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreNumbersE
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.Numbers
open Classical Finset Function Common Common.Hop
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}
open List (Forall₂)
open MoulinMajority.Adaptive.Sessions (Entries moveAt namesAt move_at)

/-! ## Both games under translate -/
abbrev Over (G : Setup) := Stand G × Shelf G × Used G
structure Paired (d : Dict G) (σ : Over G) (d' : Dict G) (σ' : Over G) : Prop where
  (tasks' : d'.tasks = d.tasks) (rids' : d'.rids = d.rids) (sids' : d'.sids = d.sids) (late' : d'.late = d.late) (stored' : d'.stored = d.stored) (aux : σ'.2 = σ.2)
  (early' : d'.early = d.early) (later' : d'.later = d.later) (wides' : d'.wides = d.wides) (falls : σ'.1.falls = σ.1.falls)
  opened : Forall₂ (Opr (Kr (ids σ'.1.w))) σ.1.opened σ'.1.opened
  (ds : Dist (ids σ'.1.w)) (wr : WR (Kr (ids σ'.1.w)) σ.1.w σ'.1.w) (sr : SR (Kr (ids σ'.1.w)) (d.late.lookup ·) σ.1.s σ'.1.s)
  tasks : ∀ c t, d.tasks.lookup c = some t → ∃ a ∈ σ.1.w.runs[c]?, a.transcript.task = t
  rids : ∀ c a, σ.1.w.runs[c]? = some a → (d.rids.lookup c = none → a.transcript.past = []) ∧ ∀ x ∈ d.rids.lookup c, (a.transcript.past = [] → Mute a) ∧
    ∀ r ∈ a.transcript.past.getLast?, r.sid = x ∧ d.sids.lookup x = some (a.transcript.task, r.nonces)
  below : ∀ c, (d.rids.lookup c).isSome → c < σ.1.w.runs.length
  named : ∀ I ∈ ids σ.1.w, ∃ n, d.sids.lookup I.2.2 = some (I.1, n) ∧ I.2.1 = fun j => if j ∈ I.1.parties ∪ I.1.receivers then some (n j) else none
  runs : ∀ y ∈ d'.runs, ∃ I ∈ (ids σ'.1.w)[y.2]?, y.1 = code I.2.2
  keys : ∀ y ∈ d'.keys, ∃ J ∈ (made (ids σ'.1.w))[y.2]?, y.1 = code J.2.2
  stored : ∀ k ∈ d.stored, (d'.runs.lookup k.runNo).isSome ∧ (d'.keys.lookup k.keyNo).isSome
  (known : ∀ y ∈ d.tasks, ∀ k ∈ keyIn y.2, k ∈ d.stored) (known' : ∀ y ∈ d.sids, ∀ k ∈ keyIn y.2.1, k ∈ d.stored)
variable {d d' : Dict G} {σ σ' : Over G}
theorem lookup_in {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h; simp [e]
theorem Paired.key (h : Paired d σ d' σ') {k} (m : k ∈ d.stored) : Kr (ids σ'.1.w) k (d'.key false k) := by
  obtain ⟨a, b⟩ := h.stored k m
  obtain ⟨n, a⟩ := Option.isSome_iff_exists.1 a; obtain ⟨n', b⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨I, u, e⟩ := h.runs _ (lookup_in a); obtain ⟨J, u', e'⟩ := h.keys _ (lookup_in b)
  simp only [Dict.key, a, b, Option.getD_some, Bool.false_eq_true, if_false]
  exact ⟨I, u, J, u', by rw [← e, ← e']⟩
theorem Paired.form (h : Paired d σ d' σ') : ∃ rs ks, d' = { d with runs := rs, keys := ks } :=
  ⟨d'.runs, d'.keys, by rw [← h.tasks', ← h.rids', ← h.sids', ← h.late', ← h.stored', ← h.early', ← h.later', ← h.wides']⟩
theorem Paired.task (h : Paired d σ d' σ') {t : Task G} (c : ∀ k ∈ keyIn t, k ∈ d.stored) : Tr (Kr (ids σ'.1.w)) t (d'.task false t) := by
  cases t; exacts [.keygen _, .batch _ _ (h.key (c _ rfl)), .reshare _ _ (h.key (c _ rfl))]
theorem task_same (d : Dict G) (t : Task G) : d.task true t = t := by cases t <;> rfl
def usedBy (o : Context G) (u : Used G) : Used G := ((o.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ u
/-- The state with new parts before and after the commit point. -/
abbrev moved (σ τ : Over G) (w : World G) (s : State G) (l : Entries G) (o : Context G) : Over G := (⟨σ.1.falls, w, s, τ.1.opened ++ l⟩, σ.2.1, usedBy o σ.2.2)
/-- A move that calls no oracle, on both sides. -/
theorem lock_move (aux : σ'.2 = σ.2) (fl : σ'.1.falls = σ.1.falls) (x x' : Move G) (n : x.isOra = false) (n' : x'.isOra = false) (o)
    {f : x.Reply → Calls G α} {g : x'.Reply → Calls G β}
    {Q : (x.Reply × Entries G) × GameState G → (x'.Reply × Entries G) × GameState G → Prop} {P : α × Over G → β × Over G → Prop}
    (h : letI := Bad.of σ.1.fallen; ∀ T D wide, Lock Q (moveAt (hooks (down drawWideMask)) (coded (modeOf T D wide)) x (σ.1.w.late Task.plan x, σ.1.s))
      (moveAt (hooks (down drawWideMask)) (modeOf T D wide) x' (σ'.1.w.late Task.plan x', σ'.1.s)))
    (k : ∀ y y', Q y y' → Lock P ((f y.1.1).serve codedStand (moved σ σ y.2.1 y.2.2 y.1.2 o)) ((g y'.1.1).serve (lazyHost false) (moved σ σ' y'.2.1 y'.2.2 y'.1.2 o))) :
    Lock P ((move x o >>= f).serve codedStand σ) ((move x' o >>= g).serve (lazyHost false) σ') := by
  obtain ⟨⟨F, w, s, l⟩, u⟩ := σ; obtain ⟨⟨F', w', s', l'⟩, u'⟩ := σ'; cases fl; cases aux
  let _ := Bad.of F.toFinset
  obtain ⟨T, D, wide, e⟩ := fed_eq u o
  show Lock P ((_ <$> Stand.move _ (coded (fed false u o)) x _) >>= _) ((_ <$> Stand.move _ (fed false u o) x' _) >>= _)
  rw [e, move_at, move_at]
  simp only [usedAfter, n, n', Bool.false_eq_true, if_false, bind_map_left]
  exact (h T D wide).bind k
/-- The same for a move that logs nothing. -/
theorem lock_plain (aux : σ'.2 = σ.2) (fl : σ'.1.falls = σ.1.falls) (x x' : Move G) (n : x.isOra = false) (n' : x'.isOra = false) (o)
    {f : x.Reply → Calls G α} {g : x'.Reply → Calls G β}
    {Q : (x.Reply × World G) × State G → (x'.Reply × World G) × State G → Prop} {P : α × Over G → β × Over G → Prop}
    (h : letI := Bad.of σ.1.fallen; ∀ T D wide, ∃ A A', Lock Q A A' ∧
      moveAt (hooks (down drawWideMask)) (coded (modeOf T D wide)) x (σ.1.w.late Task.plan x, σ.1.s) = (fun r => ((r.1.1, []), r.1.2, r.2)) <$> A ∧
      moveAt (hooks (down drawWideMask)) (modeOf T D wide) x' (σ'.1.w.late Task.plan x', σ'.1.s) = (fun r => ((r.1.1, []), r.1.2, r.2)) <$> A')
    (k : ∀ y y', Q y y' → Lock P ((f y.1.1).serve codedStand (⟨σ.1.falls, y.1.2, y.2, σ.1.opened⟩, σ.2.1, usedBy o σ.2.2))
      ((g y'.1.1).serve (lazyHost false) (⟨σ.1.falls, y'.1.2, y'.2, σ'.1.opened⟩, σ.2.1, usedBy o σ.2.2))) :
    Lock P ((move x o >>= f).serve codedStand σ) ((move x' o >>= g).serve (lazyHost false) σ') :=
  lock_move aux fl x x' n n' o (Q := fun y y' => y.1.2 = [] ∧ y'.1.2 = [] ∧ Q ((y.1.1, y.2.1), y.2.2) ((y'.1.1, y'.2.1), y'.2.2))
    (fun T D wide => by obtain ⟨A, A', l, e, e'⟩ := h T D wide; rw [e, e']; exact l.map fun _ _ z => ⟨rfl, rfl, z⟩)
    fun y y' ⟨e, e', q⟩ => by rw [moved, moved, e, e', List.append_nil, List.append_nil]; exact k _ _ q
theorem left_look (f : _ → Calls G α) : (move .look >>= f).serve codedStand σ = (f (σ.1.w.tags, σ.1.w.runs.length)).serve codedStand σ := rfl
theorem right_look (f : _ → Calls G α) : (move .look >>= f).serve (lazyHost false) σ = (f (σ.1.w.tags, σ.1.w.runs.length)).serve (lazyHost false) σ := rfl
theorem left_late (f : _ → Calls G α) : (lateRuns >>= f).serve codedStand σ = (f σ.1.s.runs.length).serve codedStand σ :=
  congrArg (fun n => (f n).serve codedStand σ) (List.length_map _)
theorem right_late (f : _ → Calls G α) : (lateRuns >>= f).serve (lazyHost false) σ = (f σ.1.s.runs.length).serve (lazyHost false) σ :=
  congrArg (fun n => (f n).serve (lazyHost false) σ) (List.length_map _)
theorem left_stores (f : _ → Calls G α) : (stores >>= f).serve codedStand σ = (f (σ.1.s.stored.map fun y => (y.1, y.2.1))).serve codedStand σ := rfl
theorem right_stores (f : _ → Calls G α) : (stores >>= f).serve (lazyHost false) σ = (f (σ.1.s.stored.map fun y => (y.1, y.2.1))).serve (lazyHost false) σ := rfl
abbrev Both' (y y' : (α × Dict G) × Over G) : Prop := y.1.1 = y'.1.1 ∧ Paired y.1.2 y.2 y'.1.2 y'.2
abbrev Locks (x : Step G) (d : Dict G) (σ : Over G) (d' : Dict G) (σ' : Over G) : Prop :=
  Lock Both' ((x.translate true d).serve codedStand σ) ((x.translate false d').serve (lazyHost false) σ')
variable (h : Paired d σ d' σ')
include h
/-- A fall shows the same on both sides. -/
theorem held_eq (j) : d.held true j (σ.1.history j) = d'.held false j (σ'.1.history j) := by
  let _ := Bad.of σ.1.fallen
  have F := h.ds.fair
  obtain ⟨e₁, e₂, e₃, e₄⟩ := history_rel F h.wr h.sr σ.1.falls σ'.1.falls σ.1.opened σ'.1.opened j
  have at' {A B : Type} (l : List (A × B)) (n : ℕ) (c : Prop) [Decidable c] (f : B → Vals) :
      (if c then l[n]? else none).elim 0 (fun y => f y.2) = (if c then (l.map (·.2))[n]? else none).elim 0 f := by
    rw [List.getElem?_map]; split_ifs; cases l[n]? <;> rfl; rfl
  unfold Dict.held; dsimp only
  rw [h.sids', h.early', h.later', h.wides', h.stored']
  congr 1
  · funext rid
    rcases e : d.sids.lookup rid with _ | x
    · rfl
    have tr := h.task (h.known' _ (lookup_in e))
    refine rel_lookup e₁ fun _ _ v => Ir.iff F ?_ v
    rw [task_same, sidOf, sidOf, ← (tr.twins F).atParties, ← (tr.twins F).atReceivers]; exact ⟨tr, rfl⟩
  · rw [show (σ.1.history j).prep = (σ'.1.history j).prep from e₂]
  · funext u th
    simp only [at' _ _ _ fun y : OutputShares => y .wideMask]
    rw [show (σ.1.history j).online.map (·.2) = (σ'.1.history j).online.map (·.2) from e₃]
  · funext k
    split_ifs with m
    · exact congrArg (Option.getD · 0) (rel_lookup e₄ fun _ _ v => (F.iff _ _ _ _ (h.key m) v).1)
    · rfl
theorem Paired.without (j) : Paired d (σ.1.without j, σ.2) d' (σ'.1.without j, σ'.2) := by
  let _ := Bad.of σ.1.fallen
  obtain ⟨⟨F, w, s, l⟩, u⟩ := σ; obtain ⟨⟨F', w', s', l'⟩, u'⟩ := σ'; obtain rfl : F' = F := h.falls
  obtain ⟨wr, sr⟩ := without_rel h.ds.fair h.wr h.sr F' l l' j
  have get (c : ℕ) (a) (e : (Stand.without ⟨F', w, s, l⟩ j).w.runs[c]? = some a) : ∃ b, w.runs[c]? = some b ∧ a.transcript = b.transcript ∧ (Mute b → Mute a) := by
    obtain ⟨b, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
    exact ⟨b, m, rfl, fun v => v.imp_left fun v => by dsimp only; rw [v, ite_self]⟩
  refine { h with
    falls := rfl, wr := wr, sr := sr, tasks := fun c t e => ?_, rids := fun c a e => ?_, below := fun c e => (h.below c e).trans_eq (List.length_map _).symm }
  · obtain ⟨a, m, e⟩ := h.tasks c t e
    exact ⟨_, List.getElem?_map.trans (congrArg _ m), e⟩
  · obtain ⟨b, m, tr, mu⟩ := get c a e
    rw [tr]; exact ⟨(h.rids c b m).1, fun x v => ⟨fun z => mu (((h.rids c b m).2 x v).1 z), ((h.rids c b m).2 x v).2⟩⟩
theorem locks_abort (c) : Locks (.abort c) d σ d' σ' := by
  let _ := Bad.of σ.1.fallen
  refine lock_plain (f := fun y => pure (y, d)) (g := fun y => pure (y, d')) h.aux h.falls (.abort c) (.abort c) rfl rfl none
    (fun _ _ _ => ⟨_, _, lock_abort h.ds.fair h.wr c, Functor.map_map .., Functor.map_map ..⟩) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨e, rfl, rfl, wr, cm, q⟩
  have i : ids w' = ids σ'.1.w := congrArg (List.map Prod.fst) cm
  rcases q with rfl | ⟨a, at', rfl⟩
  · exact .ret ⟨e, { h with aux := rfl, falls := rfl, opened := i ▸ h.opened, ds := i ▸ h.ds, wr := i ▸ wr, sr := i ▸ h.sr, runs := i ▸ h.runs, keys := i ▸ h.keys }⟩
  have lt := (List.getElem?_eq_some_iff.1 at').1
  refine .ret ⟨e, { h with
    aux := rfl, falls := rfl, opened := i ▸ h.opened, ds := i ▸ h.ds, wr := i ▸ wr, sr := i ▸ h.sr, runs := i ▸ h.runs, keys := i ▸ h.keys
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
  obtain ⟨rs, ks, rfl⟩ := h.form
  unfold Locks Step.translate; dsimp only; rw [left_late, right_late]
  let _ := Bad.of σ.1.fallen
  refine lock_move (Q := fun y y' => y.2.1 = σ.1.w ∧ y'.2.1 = σ'.1.w ∧ SR (Kr (ids σ'.1.w)) (d.late.lookup ·) y.2.2 y'.2.2 ∧ Forall₂ (Opr (Kr (ids σ'.1.w))) y.1.2 y'.1.2)
    h.aux h.falls (.online (.sign c ts m)) (.online (.sign c ts m)) rfl rfl none
    (fun _ _ _ => by exact (lock_open h.ds.fair h.sr c ts m).map fun _ _ z => ⟨rfl, rfl, z⟩) ?_
  rintro ⟨⟨y, l⟩, w, s⟩ ⟨⟨y', l'⟩, w', s'⟩ ⟨rfl, rfl, sr, op⟩
  rw [left_late, right_late]; dsimp only at *
  rw [← h.sr.length, ← sr.length]
  split_ifs
  · exact .ret ⟨rfl, { h with later' := rfl, aux := rfl, falls := rfl, sr := sr, opened := List.rel_append h.opened op }⟩
  · exact .ret ⟨rfl, { h with aux := rfl, falls := rfl, sr := sr, opened := List.rel_append h.opened op }⟩
theorem locks_start (j t) : Locks (.start j t) d σ d' σ' := by
  obtain ⟨rs, ks, rfl⟩ := h.form
  unfold Locks Step.translate; dsimp only
  by_cases c : ∀ k ∈ keyIn t, k ∈ d.stored
  swap; · rw [if_neg c, if_neg c]; exact .ret ⟨rfl, h⟩
  rw [if_pos c, if_pos c, left_look, right_look]
  rw [task_same]
  let _ := Bad.of σ.1.fallen
  refine lock_plain h.aux h.falls (.start j t) (.start j _) rfl rfl none (fun _ _ _ => ⟨_, _, lock_start h.ds.fair h.wr h.sr (h.task c) j, rfl, rfl⟩) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨rfl, rfl, wr, cm, q⟩
  have i : ids w' = ids σ'.1.w := congrArg (List.map Prod.fst) cm
  rw [left_look, right_look]; dsimp only at *
  rw [← h.wr.runs.length_eq, ← wr.runs.length_eq]
  obtain rfl | rfl : w = σ.1.w ∨ w = World.begun Task.plan σ.1.w j t := q
  · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    exact .ret ⟨rfl, { h with aux := rfl, falls := rfl, opened := i ▸ h.opened, ds := i ▸ h.ds, wr := i ▸ wr, sr := i ▸ h.sr, runs := i ▸ h.runs, keys := i ▸ h.keys }⟩
  have lt : σ.1.w.runs.length < (World.begun Task.plan σ.1.w j t).runs.length := by simp [World.begun]
  rw [if_pos lt, if_pos lt]
  refine .ret ⟨rfl, { h with
    tasks' := rfl, early' := rfl, known := List.forall_mem_cons.2 ⟨c, h.known⟩, aux := rfl, falls := rfl, opened := i ▸ h.opened, ds := i ▸ h.ds, wr := i ▸ wr, sr := i ▸ h.sr, runs := i ▸ h.runs, keys := i ▸ h.keys
    tasks := fun n t u => ?_, rids := fun n b u => ?_, below := fun n u => (h.below n u).trans lt }⟩
  · by_cases z : n = σ.1.w.runs.length
    · subst z; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at u; exact ⟨_, List.getElem?_concat_length, u⟩
    · rw [List.lookup_cons, beq_false_of_ne z] at u; obtain ⟨b, m, e⟩ := h.tasks n t u
      exact ⟨b, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1).trans m, e⟩
  · rcases lt_or_ge n σ.1.w.runs.length with z | z
    · exact h.rids n b ((List.getElem?_append_left z).symm.trans u)
    · have e : b.transcript.past = [] := by
        have := List.mem_of_getElem? ((List.getElem?_append_right z).symm.trans u); rw [List.mem_singleton.1 this]
      exact ⟨fun _ => e, fun x m => absurd (h.below n (by rw [m]; rfl)) z.not_gt⟩
theorem locks_next (c r x) : Locks (.next c r x) d σ d' σ' := by
  obtain ⟨rs, ks, rfl⟩ := h.form
  unfold Locks Step.translate; dsimp only; rw [left_stores, right_stores]
  let _ := Bad.of σ.1.fallen
  refine lock_plain (x := .online (.next c r ⟨fun _ => none, x, ∅⟩)) (x' := .online (.next c r ⟨fun _ => none, x, ∅⟩))
    (Q := fun y y' => y.1.2 = σ.1.w ∧ y'.1.2 = σ'.1.w ∧ Ended (Kr (ids σ'.1.w)) (d.late.lookup ·) (d.late.lookup c) σ.1.s.runs.length σ.1.s
    (y.1.1, y.2) (y'.1.1, y'.2)) h.aux h.falls rfl rfl none
    (fun _ _ _ => ⟨_, _, by exact (lock_next h.ds.fair h.sr c r _).bind fun _ _ z => .ret ⟨rfl, rfl, z⟩, Functor.map_map .., Functor.map_map ..⟩) ?_
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨rfl, rfl, e, sr, -, l, gr, nb⟩
  rw [left_stores, right_stores]
  have st := sr.stored; have ln := h.sr.stored.length_eq
  dsimp only at *
  refine .ret ⟨e, ?_⟩
  have same : Paired d (⟨σ.1.falls, σ.1.w, s, σ.1.opened⟩, σ.2.1, usedBy none σ.2.2) { d with runs := rs, keys := ks }
      (⟨σ.1.falls, σ'.1.w, s', σ'.1.opened⟩, σ.2.1, usedBy none σ.2.2) := { h with aux := rfl, falls := rfl, sr := sr }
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
  refine { same with
    stored' := by rw [ek], runs := fun y m => ?_, keys := fun y m => ?_, stored := fun y m => ?_
    known := fun y m k mk => .tail _ (h.known y m k mk), known' := fun y m k mk => .tail _ (h.known' y m k mk) }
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
  let _ := Bad.of σ.1.fallen
  obtain ⟨rids, sids, x, e₁, e₂, lx, rest, keep, kn, r₁, sx, first⟩ : ∃ (rids : List (ℕ × Dig)) (sids : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))) (x : Dig),
      (if (d.rids.lookup c).isNone then { d with rids := (c, r.sid) :: d.rids, sids := (r.sid, a₀.transcript.task, r.nonces) :: d.sids } else d) = { d with rids := rids, sids := sids } ∧
      (if (d.rids.lookup c).isNone then { d with rids := (c, r.sid) :: d.rids, sids := (r.sid, a₀.transcript.task, r.nonces) :: d.sids, runs := rs, keys := ks }
        else { d with runs := rs, keys := ks }) = { d with rids := rids, sids := sids, runs := rs, keys := ks } ∧ rids.lookup c = some x ∧ (∀ e ≠ c, rids.lookup e = d.rids.lookup e) ∧
      (∀ y z, d.sids.lookup y = some z → sids.lookup y = some z) ∧ (∀ y ∈ sids, ∀ k ∈ keyIn y.2.1, k ∈ d.stored) ∧ ∃ r₁ : Broadcast G, r₁.sid = x ∧
      (¬ Mute a₀ → (r :: a₀.transcript.past).getLast? = some r₁ ∧ sids.lookup x = some (a₀.transcript.task, r₁.nonces)) ∧
      ∀ r₂ ∈ a₀.transcript.past.getLast?, r₂.sid = x ∧ sids.lookup x = some (a₀.transcript.task, r₂.nonces) := by
    rcases z : d.rids.lookup c with _ | x
    · refine ⟨_, _, r.sid, rfl, rfl, by simp, fun e n => by rw [List.lookup_cons, beq_false_of_ne n], fun y v u => ?_,
        List.forall_mem_cons.2 ⟨h.known _ (lookup_in q), h.known'⟩, r, rfl, fun _ => ⟨by rw [(h.rids c _ at₀).1 z]; rfl, by simp⟩, by simp [(h.rids c _ at₀).1 z]⟩
      by_cases e : y = r.sid
      · subst e; simp only [List.lookup_cons, beq_self_eq_true]; exact congrArg some (by_contra fun n => gd ⟨by rw [z]; rfl, v, u, Ne.symm n⟩)
      · rw [List.lookup_cons, beq_false_of_ne e]; exact u
    · obtain ⟨m, l⟩ := (h.rids c _ at₀).2 x z
      refine ⟨d.rids, d.sids, x, rfl, rfl, z, fun _ _ => rfl, fun _ _ => id, h.known', ?_⟩
      rcases g : a₀.transcript.past.getLast? with _ | r₂
      · exact ⟨{ sid := x }, rfl, fun n => (n (m (List.getLast?_eq_none_iff.1 g))).elim, nofun⟩
      · exact ⟨r₂, (l _ g).1, fun _ => ⟨by rw [List.getLast?_cons, g]; rfl, (l _ g).2⟩, g ▸ l⟩
  rw [e₁, e₂]; dsimp only; rw [lx, Option.getD_some]
  obtain ⟨first, prior⟩ := first
  obtain ⟨tk, mu⟩ := rename_keeps (a := a₀) p.named
  have at₁ : (σ.1.w.late Task.plan (.reply c r p)).runs[c]? = some (a₀.rename Task.plan p.named) := by rw [late_at, at₀]; simp
  let late := (σ.1.s.runs.length, code x, (keyIn a₀.transcript.task).elim (code x) (·.keyNo)) :: d.late
  have nm (I : SessionId G) (n : ¬ Mute a₀) (u : (⟨a₀.transcript.task, r :: a₀.transcript.past⟩ : Transcript G).sid = some I) : ∃ n, sids.lookup I.2.2 = some (I.1, n) ∧
      I.2.1 = fun j => if j ∈ I.1.parties ∪ I.1.receivers then some (n j) else none := by
    rw [Transcript.sid, (first n).1] at u; cases u; exact ⟨r₁.nonces, (congrArg (sids.lookup ·) sx).trans (first n).2, rfl⟩
  have lt := h.wr.late h.ds.fair (.reply c r p)
  refine lock_plain h.aux h.falls (.reply c r p) (.reply c r p) rfl rfl o (fun _ _ _ => ⟨_, _, lock_reply (w := σ.1.w.late Task.plan (.reply c r p))
    (w' := σ'.1.w.late Task.plan (.reply c r p)) (L' := (late.lookup ·)) (r₁ := r₁) h.ds lt h.sr (namesAt (σ.1.w.late Task.plan (.reply c r p)) c p) at₁
    (fun n => tk ▸ (first (mt mu.2 n)).1) (fun n I m J m' e => ?_) (fun n lt => by simp only [late]; rw [List.lookup_cons, beq_false_of_ne lt.ne])
    (by simp [late, tk, sx]), Functor.map_map .., by rw [lt.names h.ds.fair]; exact Functor.map_map ..⟩) ?_
  · obtain ⟨u, a, b⟩ := nm I (mt mu.2 n) (tk ▸ m); obtain ⟨u', a', b'⟩ := h.named J m'
    have := (keep _ _ a').symm.trans (e ▸ a); simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact Prod.ext this.1 (Prod.ext (by rw [b, b', this.1, this.2]) e)
  rintro ⟨⟨y, w⟩, s⟩ ⟨⟨y', w'⟩, s'⟩ ⟨e, ds, le, ⟨E, pre⟩, wr, hd, sr⟩
  rw [left_late, right_late]; dsimp only at *
  replace pre : ids w' = ids σ'.1.w ++ E := pre
  obtain ⟨b, at₂, bt, bp⟩ := hd.run _ at₁
  have other (n : ℕ) (z : n ≠ c) : w.runs[n]? = σ.1.w.runs[n]? := by rw [hd.rest n z, late_at]; simp [z.symm]
  have go (late : List (ℕ × ℕ × ℕ)) (later wides) (sr : SR (Kr (ids w')) (late.lookup ·) s s') :
      Paired { d with rids := rids, sids := sids, late := late, later := later, wides := wides } (⟨σ.1.falls, w, s, σ.1.opened⟩, σ.2.1, usedBy o σ.2.2)
      { d with rids := rids, sids := sids, late := late, runs := rs, keys := ks, later := later, wides := wides } (⟨σ.1.falls, w', s', σ'.1.opened⟩, σ.2.1, usedBy o σ.2.2) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.opened.imp fun _ _ z => ⟨z.1, z.2.1.mono le, z.2.2⟩, ds, wr, sr, fun n t u => ?_, fun n a u => ?_,
      fun n u => ?_, fun I m => ?_, fun y m => ?_, fun y m => ?_, h.stored, h.known, kn⟩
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
  · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; exact .ret ⟨congrArg (·, none) e, go d.late d.later _ sr⟩
  · rw [if_pos (Nat.lt_succ_self _), if_pos (Nat.lt_succ_self _)]; exact .ret ⟨congrArg (·, _) e, go late _ _ sr⟩
theorem locks_fall (j) : Locks (.fall j) d σ d' σ' := by
  obtain ⟨⟨F, w, s, l⟩, u⟩ := σ; obtain ⟨⟨F', w', s', l'⟩, u'⟩ := σ'; obtain rfl : F' = F := h.falls; obtain rfl : u' = u := h.aux
  by_cases c : Stand.May ⟨F', w, s, l⟩ j
  swap
  · have : ∀ w s l, lazyHost false (.inl (.fall j, none)) (⟨F', w, s, l⟩, u') = pure (none, ⟨F', w, s, l⟩, u') := fun w s l => by
      show _ <$> down (pure (if _ then _ else _)) = _
      rw [if_neg (by exact c)]; rfl
    show Lock _ (lazyHost false (.inl (.fall j, none)) _ >>= _) (lazyHost false (.inl (.fall j, none)) _ >>= _)
    rw [this, this]; exact .ret ⟨rfl, h⟩
  have : ∀ w s l, lazyHost false (.inl (.fall j, none)) (⟨F', w, s, l⟩, u') = pure (some (Stand.history ⟨F', w, s, l⟩ j), Stand.without ⟨F', w, s, l⟩ j, u') := fun w s l => by
    show _ <$> down (pure (if _ then _ else _)) = _
    rw [if_pos (by exact c)]; rfl
  show Lock _ (lazyHost false (.inl (.fall j, none)) _ >>= _) (lazyHost false (.inl (.fall j, none)) _ >>= _)
  rw [this, this]
  exact .ret ⟨congrArg some (held_eq h j), h.without j⟩
theorem locks_deed (x : Deed G) : Lock Both' ((translate true x d).serve codedStand σ) ((translate false x d').serve (lazyHost false) σ') := by
  obtain ⟨z, u⟩ := σ; obtain ⟨z', u'⟩ := σ'; obtain rfl : u' = u := h.aux
  rcases x with (y | ⟨j, t⟩ | ⟨c, r, p, o⟩ | ⟨c, r, x⟩ | ⟨c, ts, m⟩ | c | j) | x | x
  · exact .ask _ fun _ => .ret ⟨rfl, h⟩
  exacts [locks_start h j t, locks_reply h c r p o, locks_next h c r x, locks_sign h c ts m, locks_abort h c, locks_fall h j,
    Lock.bind ((Lock.refl _).map (P' := fun y y' => y.1 = y'.1 ∧ y.2.1 = z ∧ y'.2.1 = z' ∧ y'.2.2 = y.2.2) fun _ _ e => by cases e; exact ⟨rfl, rfl, rfl, rfl⟩)
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨e, e₁, e₂, e₃⟩ => by cases e₁; cases e₂; exact .ret ⟨e, { h with aux := e₃ }⟩,
    by cases x <;> exact .ask _ fun _ => .ret ⟨rfl, h⟩]
theorem locks_all (C : Deeds G α) : Lock Both' ((C.serve (translate true) d).serve codedStand σ) ((C.serve (translate false) d').serve (lazyHost false) σ') := by
  induction C generalizing d σ d' σ' with
  | ret a => exact .ret ⟨rfl, h⟩
  | draw p k ih => exact .draw p fun b => ih b h
  | ask x k ih =>
    show Lock _ ((translate true x d >>= _).serve _ _) ((translate false x d' >>= _).serve _ _)
    rw [MoulinMajority.Sessions.serve_bind', MoulinMajority.Sessions.serve_bind']
    exact (locks_deed h x).bind fun y y' e => e.1 ▸ ih y.1.1 e.2
theorem same_place (L) : d.place true L (σ.1.s.stored.map fun y => (y.1, y.2.1)) = d'.place false L (σ'.1.s.stored.map fun y => (y.1, y.2.1)) := by
  let _ := Bad.of σ.1.fallen
  funext i k
  rw [Dict.place, Dict.place, h.stored']; split_ifs with m
  · rw [List.findIdx_map, List.findIdx_map]
    exact rel_findIdx h.sr.stored fun a b v => decide_eq_decide.2 (and_congr (h.ds.fair.iff _ _ _ _ v.2.1 (h.key m)).1 (by rw [show a.1 = b.1 from v.1]))
  · rw [List.length_map, List.length_map, h.sr.stored.length_eq]
theorem same_stock (all onMu) (o : Win) : stock all onMu o σ.1 = stock all onMu o σ'.1 := by
  obtain ⟨⟨F, w, s, l⟩, u⟩ := σ; obtain ⟨⟨F', w', s', l'⟩, u'⟩ := σ'; obtain rfl : F' = F := h.falls
  let _ := Bad.of F'.toFinset
  unfold stock Stand.wins; congr 1
  exact (Lock.ite (counts_iff h.ds.fair h.wr h.sr h.opened F' o) (fun _ => verdict_eq h.ds.fair h.sr onMu o ▸ .refl _) fun _ => .refl _).eq
omit h
/-- The numbers of the game serve as well as those of the scheme. -/
theorem renumbers (pick : Pick G α) (all onMu) (C : Deeds G (α × List (Party G))) :
    (codedBy G (stock all onMu)).chance (through pick true C) ≤ (lazily G (stock all onMu) false).chance (through pick false C) := by
  have start : Paired (G := G) {} (Stand.init, {}, []) {} (Stand.init, {}, []) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .nil, .nil, ⟨.nil, .nil, .nil, .nil⟩, ⟨fun _ => .none, .nil, .nil, .nil, rfl⟩, nofun, nofun, nofun, nofun, nofun, nofun, nofun,
      nofun, nofun⟩
  rw [codedBy, lazily, chance_on, chance_on]
  refine (congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) ?_).le
  simp only [Hop.play, through, pure_bind, MoulinMajority.Sessions.serve_bind', LawfulMonad.bind_assoc]
  exact Lock.eq ((locks_all start C).bind fun y y' e => by
    have : down (stock all onMu (pick y'.1.1.1 (y.1.2.place true y'.1.1.2 (y.2.1.s.stored.map fun y => (y.1, y.2.1)))) y.2.1) =
      (down (stock all onMu (pick y'.1.1.1 (y'.1.2.place false y'.1.1.2 (y'.2.1.s.stored.map fun y => (y.1, y.2.1)))) y'.2.1) : Low G Bool) := by
      rw [same_place e.2, same_stock e.2]
    rw [e.1]; show Lock Eq (down _) (down _); exact this ▸ .refl _)
theorem forging_le (C : Deeds G (Claim × List (Party G))) :
    (codedBy G (stock false false)).chance (through (forging G) true C) ≤ (lazily G (stock false false) false).chance (through (forging G) false C) := renumbers ..
theorem naming_le (C : Deeds G (Guess G × List (Party G))) :
    (codedBy G (stock true false)).chance (through (naming G) true C) ≤ (lazily G (stock true false) false).chance (through (naming G) false C) := renumbers ..
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.Numbers
