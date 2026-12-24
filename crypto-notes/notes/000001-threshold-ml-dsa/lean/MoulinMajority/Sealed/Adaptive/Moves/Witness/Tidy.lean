import MoulinMajority.Sealed.Adaptive.Moves.Witness.Acting
/-! # What the record of a run keeps -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {n : ℕ} {z z' : Both T K G} {rid : Dig} {S : Finset (Party G)} {M : Task G → Dig → Prop}

theorem ran_grows (p : Net T K G α) (w : Board T K G) : w.log.events <:+ (ran o p w).2.log.events := by
  induction p generalizing w with
  | ret a => exact List.suffix_refl _
  | draw q k ih => exact ih _ w
  | ask x k ih =>
    rw [ran_ask]
    refine List.IsSuffix.trans ?_ (ih _ _)
    cases x with
    | oracle z => exact List.suffix_refl _
    | ideal c x => rw [Model.answer]; split_ifs <;> exact List.suffix_refl _
    | corrupt i => rw [Model.answer, eval_pure]; split_ifs; exacts [List.suffix_cons .., List.suffix_refl _]
    | step i run x => rw [answer_step]; split_ifs; exacts [List.suffix_cons .., List.suffix_refl _]
theorem runs_grows {p : Net T K G α} {a} (r : runs o p z = (a, z')) : z.w.log.events <:+ z'.w.log.events := by
  have := ran_grows (o := o) (p.serve (acting T K) z.d) z.w
  rwa [show (ran o (p.serve (acting T K) z.d) z.w).2 = z'.w from congrArg (·.2.w) r] at this
theorem fed_read (w : Board T K G) : Fed (asRead w).log := fun _ _ _ _ _ _ m => by
  obtain ⟨x, -, e⟩ := read_step.1 m
  cases x <;> cases e
/-- A step has stored the public part key under the name. -/
def Filed (w : Board T K G) (name : Bytes) (key : KeyInfo) : Prop := ∃ j run x y l, .step j run x y l ∈ w.log.events ∧ y.stored = some key ∧ y.name = name
theorem trusted_grows {w w' : Board T K G} (h : Trusted (asRead w).log) (s : w.log.events <:+ w'.log.events)
    (new : ∀ i run x y l, .step i run x y l ∈ w'.log.events → .step i run x y l ∈ w.log.events ∨ ∀ c ∈ y.trusts, Filed w c.1 c.2) : Trusted (asRead w').log := by
  intro l i run x y n l' e c hc
  have s' : (asRead w).log.events <:+ (asRead w').log.events := s.map _
  rcases List.suffix_or_suffix_of_suffix s' ⟨l, e.symm⟩ with u | ⟨k, u⟩
  swap; · exact h k i run x y n l' u.symm c hc
  rcases List.suffix_cons_iff.1 u with u' | u'
  · exact h [] i run x y n l' u' c hc
  obtain ⟨x', m, rfl⟩ := read_step.1 (show .step i run x y n ∈ (asRead w').log.events from e ▸ List.mem_append_right _ List.mem_cons_self)
  rcases new _ _ _ _ _ m with v | v
  · obtain ⟨k, k', e'⟩ := List.append_of_mem (read_step.2 ⟨_, v, rfl⟩)
    obtain ⟨j, a, b, d, f, m', q⟩ := h k _ _ _ _ _ k' e' c hc
    exact ⟨j, a, b, d, f, u'.subset (e' ▸ List.mem_append_right _ (List.mem_cons_of_mem _ m')), q⟩
  · obtain ⟨j, a, b, d, f, m', q⟩ := v c hc
    exact ⟨j, a, _, d, f, u'.subset (read_step.2 ⟨_, m', rfl⟩), q⟩
/-- Marks name the sessions M, the steps of each party lie on one line and below n under rid, nobody got a command, each record of a standing party was stored in the game, and each start trusted a stored part. -/
structure Tidy (M : Task G → Dig → Prop) (rid : Dig) (n : ℕ) (z : Both T K G) : Prop where
  taken : z.Taken
  armed : ∀ i, (z.held i).2.armed = []
  marks : ∀ t r, Ran (asRead z.w).log t r → M t r
  line : ∀ i r, (ages (asRead z.w).log i r).Nodup ∧ ∀ k ∈ ages (asRead z.w).log i r, r = rid → k < n
  mute : ∀ i run c y l, .step i run (.inl c) y l ∉ z.w.log.events
  stored : ∀ i, ¬ z.w.log.Corrupt i → ∀ r ∈ (z.held i).2.named, Filed z.w r.1 r.2.1
  kept : ∀ i run x y l, .step i run x y l ∈ z.w.log.events → ∀ k ∈ y.stored, ∃ r ∈ (z.held i).2.named, r.2.1 = k
  trusted : Trusted (asRead z.w).log
theorem Tidy.went {x y d n'} (h : Tidy M rid n z) (w : Went S x y d z z') (s : z.w.log.events <:+ z'.w.log.events) (le : n ≤ n')
    (hm : ∀ i ∈ S, ∀ m ∈ (y i).mark, M m.1 m.2.1 ∧ m.2 = (rid, n) ∧ n < n')
    (hr : ∀ i ∈ S, (d i).2.armed = [] ∧ ∃ l, (d i).2.named = (z.held i).2.named ++ l ∧ l.map (·.2.1) = (y i).stored.toList ∧ ∀ r ∈ l, r.1 = (y i).name)
    (ht : ∀ i ∈ S, ∀ c ∈ (y i).trusts, Filed z.w c.1 c.2) : Tidy M rid n' z' := by
  refine ⟨w.taken, fun i => ?_, fun t r ⟨i, run, x, u, k, l, m, e⟩ => ?_, fun i r => ?_, fun i run c u l m => ?_, fun i c r m => ?_, fun i run c u l m k e => ?_,
    trusted_grows h.trusted s fun i run x u l m => ((w.events _).1 m).imp_right fun ⟨j, a, _, b⟩ => by cases b; exact ht _ a⟩
  · rw [w.held]; split_ifs with u; exacts [(hr i u).1, h.armed i]
  · obtain ⟨x', m', rfl⟩ := read_step.1 m
    rcases (w.events _).1 m' with m | ⟨j, a, -, b⟩
    · exact h.marks _ _ ⟨_, _, _, _, _, _, read_step.2 ⟨_, m, rfl⟩, e⟩
    · cases b; exact (hm _ a _ e).1
  · have up : ∀ k ∈ ages (asRead z.w).log i r, r = rid → k < n' := fun k m e => ((h.line i r).2 k m e).trans_le le
    rw [w.ages]; split_ifs with u
    swap; · exact ⟨(h.line i r).1, up⟩
    unfold adds
    cases e : (y i).mark with
    | none => exact ⟨(h.line i r).1, up⟩
    | some m =>
      obtain ⟨t, r', k⟩ := m
      obtain ⟨-, a, b⟩ := hm i u.1 _ e
      cases a
      by_cases c : rid = r
      · subst c
        simp only [Option.filter_some, decide_true, if_true, Option.map_some, Option.toList_some, List.singleton_append, List.nodup_cons, List.mem_cons]
        exact ⟨⟨fun m => ((h.line i rid).2 _ m rfl).false, (h.line i rid).1⟩, fun k m _ => m.elim (· ▸ b) (up k · rfl)⟩
      · simp only [Option.filter_some, c, decide_false, Bool.false_eq_true, if_false, Option.map_none, Option.toList_none, List.nil_append]; exact ⟨(h.line i r).1, up⟩
  · rcases (w.events _).1 m with m | ⟨j, -, -, b⟩
    exacts [h.mute _ _ _ _ _ m, nomatch b]
  · have c' := (w.corrupt i).not.1 c
    have old (u : r ∈ (z.held i).2.named) : Filed z'.w r.1 r.2.1 := let ⟨_, _, _, _, _, a, b⟩ := h.stored i c' r u; ⟨_, _, _, _, _, (w.events _).2 (.inl a), b⟩
    rw [w.held] at m
    split_ifs at m with u
    swap; · exact old m
    obtain ⟨l, a, b, f⟩ := (hr i u).2
    exact (List.mem_append.1 (a ▸ m)).elim old fun e => ⟨_, _, _, _, _, (w.events _).2 (.inr ⟨i, u, c', rfl⟩), Option.mem_toList.1 (b ▸ List.mem_map_of_mem e), (f r e).symm⟩
  · rw [w.held]
    rcases (w.events _).1 m with m | ⟨j, a, -, b⟩
    · obtain ⟨r, m, e⟩ := h.kept _ _ _ _ _ m k e
      split_ifs with v
      exacts [let ⟨_, a, _⟩ := (hr i v).2; ⟨r, a ▸ List.mem_append_left _ m, e⟩, ⟨r, m, e⟩]
    · cases b
      obtain ⟨l, c, b, -⟩ := (hr i a).2
      obtain ⟨r, m, e⟩ := List.mem_map.1 (b ▸ Option.mem_toList.2 e)
      rw [if_pos a]; exact ⟨r, c ▸ List.mem_append_right _ m, e⟩
theorem Tidy.fell {F} (h : Tidy M rid n z) (w : Fell F z z') (s : z.w.log.events <:+ z'.w.log.events) : Tidy M rid n z' :=
  ⟨w.taken, fun i => w.held i ▸ h.armed i, fun t r ⟨_, _, _, _, _, _, m, e⟩ => let ⟨_, m, _⟩ := read_step.1 m; h.marks t r ⟨_, _, _, _, _, _, read_step.2 ⟨_, w.step.1 m, rfl⟩, e⟩,
    fun i r => w.ages i r ▸ h.line i r, fun _ _ _ _ _ m => h.mute _ _ _ _ _ (w.step.1 m),
    fun i c r m => let ⟨_, _, _, _, _, a, b⟩ := h.stored i (fun u => c ((w.corrupt i).2 (.inl u))) r (w.held i ▸ m); ⟨_, _, _, _, _, w.step.2 a, b⟩,
    fun i _ _ _ _ m => w.held i ▸ h.kept _ _ _ _ _ (w.step.1 m), trusted_grows h.trusted s fun _ _ _ _ _ m => .inl (w.step.1 m)⟩
/-- A session under a new identifier starts with no step. -/
theorem Tidy.anew {M' : Task G → Dig → Prop} {rid'} (t : Tidy M rid n z) (sub : ∀ t r, M t r → M' t r ∧ r ≠ rid') : Tidy M' rid' 0 z :=
  ⟨t.taken, t.armed, fun _ _ u => (sub _ _ (t.marks _ _ u)).1, fun i r => ⟨(t.line i r).1, fun _ u e => let ⟨_, v⟩ := ran_of_age u; ((sub _ _ (t.marks _ _ v)).2 e).elim⟩, t.mute,
    t.stored, t.kept, t.trusted⟩
theorem tidy_opening {S h x} : Tidy M rid 0 (⟨fun _ => none, opening T K S h x⟩ : Both T K G) :=
  ⟨fun _ => ⟨nofun, nofun⟩, fun _ => rfl, fun _ _ ⟨_, _, _, _, _, _, m, _⟩ => (nomatch m), fun _ _ => ⟨.nil, nofun⟩, fun _ _ _ _ _ => nofun, fun _ _ => nofun, fun _ _ _ _ _ => nofun,
    fun l _ _ _ _ _ _ e => by cases l <;> cases e⟩
/-! ## Stores after the steps of all parties -/
theorem Took.grows {W : Gear G} {l l' : List (Event (layered W))} {j t rid k} (h : Took l j t rid k) (s : l ⊆ l') : Took l' j t rid k :=
  let ⟨_, _, _, _, _, m, e⟩ := h; ⟨_, _, _, _, _, s m, e⟩
/-- A store for committee 1 by i in the step y, after the events l, is a step of the run on t that follows five steps of each party that stands. -/
def After {W : Gear G} (t : Task G) (rid : Dig) (l : List (Event (layered W))) (i : Party G) (y : Said G) : Prop := ∀ key ∈ y.stored, key.committee = 1 →
  (∃ n, y.mark = some (t, rid, n)) ∧ i ∈ G.members 1 ∧ ∀ j ∈ everyone t, .corrupt j ∉ l → ∀ k < 5, Took l j t rid k
theorem After.grows {W : Gear G} {t rid i y} {l l' : List (Event (layered W))} (h : After t rid l i y) (s : l ⊆ l') : After t rid l' i y :=
  fun key m e => let ⟨a, b, c⟩ := h key m e; ⟨a, b, fun j u v k lt => (c j u (fun w => v (s w)) k lt).grows s⟩
def Gate {W : Gear G} (t : Task G) (rid : Dig) (w : Log (layered W)) : Prop := ∀ l i run x y n l', w.events = l ++ .step i run x y n :: l' → After t rid l' i y
theorem gate_grows {t} {w w' : Board T K G} (h : Gate t rid (asRead w).log) (s : w.log.events <:+ w'.log.events)
    (new : ∀ i run x y l, .step i run x y l ∈ w'.log.events → .step i run x y l ∈ w.log.events ∨ After t rid (asRead w).log.events i y) : Gate t rid (asRead w').log := by
  intro l i run x y n l' e
  have s' : (asRead w).log.events <:+ (asRead w').log.events := s.map _
  rcases List.suffix_or_suffix_of_suffix s' ⟨l, e.symm⟩ with u | ⟨k, u⟩
  swap; · exact h k i run x y n l' u.symm
  rcases List.suffix_cons_iff.1 u with u' | u'
  · exact h [] i run x y n l' u'
  obtain ⟨x', m, rfl⟩ := read_step.1 (show .step i run x y n ∈ (asRead w').log.events from e ▸ List.mem_append_right _ List.mem_cons_self)
  rcases new _ _ _ _ _ m with v | v
  · obtain ⟨k, k', e'⟩ := List.append_of_mem (read_step.2 ⟨_, v, rfl⟩)
    exact (h k _ _ _ _ _ k' e').grows fun _ m' => u'.subset (e' ▸ List.mem_append_right _ (List.mem_cons_of_mem _ m'))
  · exact v.grows u'.subset
theorem oldest {α} (P : α → Prop) (L : List α) (h : ∃ a ∈ L, P a) : ∃ b e b', L = b ++ e :: b' ∧ P e ∧ ∀ a ∈ b', ¬ P a := by
  induction L with
  | nil => obtain ⟨_, m, _⟩ := h; cases m
  | cons a L ih =>
    by_cases u : ∃ a ∈ L, P a
    · obtain ⟨b, e, b', rfl, p⟩ := ih u; exact ⟨a :: b, e, b', rfl, p⟩
    · obtain ⟨x, m, p⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨[], x, L, rfl, p, fun y my py => u ⟨y, my, py⟩⟩
      · exact absurd ⟨x, m, p⟩ u
theorem Gate.handover {W : Gear G} {w : Log (layered W)} {key key'} (h : Gate (handed G key) rid w) (e : key' = { key with runNo := code rid, committee := 1 }) (s : Stored w key') :
    Handover w key key' rid := by
  obtain ⟨_, _, _, _, _, m, v⟩ := s
  obtain ⟨l, _, l', d, ⟨i, run, x, y, n, rfl, v⟩, fst⟩ := oldest (fun ev : Event (layered W) => ∃ i r x y n, ev = .step i r x y n ∧ y.stored = some key') _ ⟨_, m, _, _, _, _, _, rfl, v⟩
  obtain ⟨⟨k, mk⟩, mi, all⟩ := h l i run x y n l' d _ v (by rw [e])
  exact ⟨e, l, i, run, x, y, n, l', k, d, v, mk, mi, fun ⟨_, _, _, _, _, m, u⟩ => fst _ m ⟨_, _, _, _, _, rfl, u⟩, all⟩
theorem Handover.grows {w w' : Board T K G} {key key'} (h : Handover (asRead w).log key key' rid) (s : w.log.events <:+ w'.log.events) : Handover (asRead w').log key key' rid := by
  obtain ⟨e, l, i, run, x, y, n, l', k, d, v⟩ := h
  obtain ⟨a, s'⟩ : (asRead w).log.events <:+ (asRead w').log.events := s.map _
  exact ⟨e, a ++ l, i, run, x, y, n, l', k, by rw [← s', d, List.append_assoc], v⟩
/-- Before turn n, each party that stands has said bytes in each of its first steps, and each store for committee 1 came after these steps. -/
structure Gone (t : Task G) (rid : Dig) (n : ℕ) (z : Both T K G) : Prop where
  took : ∀ i ∈ everyone t, ¬ z.w.log.Corrupt i → ∀ k < 5, k + 2 ≤ n → Took (asRead z.w).log.events i t rid k
  gate : Gate t rid (asRead z.w).log
theorem Gone.fell {t F} (h : Gone t rid n z) (w : Fell F z z') (s : z.w.log.events <:+ z'.w.log.events) : Gone t rid n z' :=
  ⟨fun i m c k a b => (h.took i m (fun v => c ((w.corrupt i).2 (.inl v))) k a b).grows (s.map _).subset, gate_grows h.gate s fun _ _ _ _ _ m => .inl (w.step.1 m)⟩
theorem Gone.went {t x y d} (h : Gone t rid n z) (w : Went S x y d z z') (s : z.w.log.events <:+ z'.w.log.events)
    (said : 1 ≤ n → n ≤ 5 → ∀ i ∈ everyone t, i ∈ S ∧ (y i).mark = some (t, rid, n - 1) ∧ ∃ m, (y i).word = .octets m)
    (kept : ∀ i ∈ S, (y i).stored.isSome → 6 ≤ n ∧ (y i).mark = some (t, rid, n - 1) ∧ i ∈ G.members 1) : Gone t rid (n + 1) z' := by
  refine ⟨fun i m c k a b => ?_, gate_grows h.gate s fun i run x u l m => ((w.events _).1 m).imp_right fun ⟨j, a, _, b⟩ key mk _ => ?_⟩
  · have c' := (w.corrupt i).not.1 c
    obtain b | rfl : k + 2 ≤ n ∨ n = k + 1 := by omega
    · exact (h.took i m c' k a b).grows (s.map _).subset
    · obtain ⟨u, v, _, e⟩ := said (by omega) (by omega) i m
      exact ⟨_, _, _, _, _, read_step.2 ⟨_, (w.events _).2 (.inr ⟨i, u, c', rfl⟩), rfl⟩, v, e⟩
  · cases b
    obtain ⟨six, v, u⟩ := kept _ a (Option.isSome_of_mem mk)
    exact ⟨⟨_, v⟩, u, fun j m c k lt => h.took j m (read_bad.not.1 c) k lt (by omega)⟩
/-- No machine fell, and the game kept the state of those that had fallen. -/
def Calmly (z z' : Both T K G) : Prop := z'.w.shared = z.w.shared ∧ z.w.log.events <:+ z'.w.log.events ∧
  ∀ i, (z'.w.log.Corrupt i ↔ z.w.log.Corrupt i) ∧ (z.w.log.Corrupt i → z'.w.state i = z.w.state i)
theorem Went.calmly {x y d} (w : Went S x y d z z') (s : z.w.log.events <:+ z'.w.log.events) : Calmly z z' := ⟨w.shared, s, fun i => ⟨w.corrupt i, w.frozen i⟩⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
