import RobustTables.Witness.Controls.OfficeLate
import RobustTables.Witness.Names.Turns

/-! # Controls on progress: a batch up to the tests of (A2), and orders that meet no luck -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Batch Names Names.Batch
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : X.Fixed} {t : Twist X} {b : Name} {α β : Type}

section Only
variable {Z σ : Type} {Y : Z → Type} {P : Z → Prop}
theorem only_bind {c : Prog Z Y α} {f : α → Prog Z Y β} (h : Only P c) (h' : ∀ a, Only P (f a)) : Only P (c >>= f) := by
  induction c with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem path_only {step step' : (x : Z) → σ → Y x → σ → Prop} (h : ∀ x s r t, P x → step x s r t → step' x s r t) {c : Prog Z Y α} (hc : Only P c) {s a t}
    (hx : Path step c s a t) : Path step' c s a t := by
  induction c generalizing s with
  | ret _ => exact hx
  | draw l k ih => obtain ⟨b, hb, hx⟩ := hx; exact ⟨b, hb, ih b (hc b hb) hx⟩
  | ask x k ih => obtain ⟨r, u, hb, hx⟩ := hx; exact ⟨r, u, h _ _ _ _ hc.1 hb, ih r (hc.2 r) hx⟩
end Only
/-- The orders of a batch before single keys and roots. -/
def Plain : Bytes ⊕ X.Order → Prop
  | .inr .key | .inr (.make _) | .inr (.settle ..) | .inr (.notice ..) | .inr (.early (.blend ..)) => True
  | .inr (.round _ (.lock _)) | .inr (.round _ (.opens ..)) | .inr (.round _ (.sums ..)) => True
  | .inr (.account _ c) => ∀ j, (c j).isLeft
  | _ => False
theorem work_bind {w : X.Work α} {f : α → X.Work β} (h : Only Plain w.run) (h' : ∀ a, Only Plain (f a).run) : Only Plain (w >>= f).run :=
  only_bind h fun | .ok a => h' a | .error _ => trivial
theorem only_order {x : X.Order} (h : Plain (.inr x)) : Only Plain (order x) := ⟨h, fun _ => trivial⟩
theorem only_orders {x : X.Order} (h : Plain (.inr x)) : Only Plain (orders x).run := ⟨h, fun _ => trivial⟩
theorem only_raise (e : Event p) : Only Plain (raise (X := X) e).run := by unfold raise; split <;> trivial
theorem only_round {S} {x : X.Round} (h : Plain (.inr (.round S x))) : Only Plain (round S x).run :=
  work_bind (only_orders h) fun _ => work_bind (only_raise _) fun _ => trivial
theorem only_settle (b K) : Only Plain (settle (X := X) b K).run := work_bind (only_orders trivial) fun | none => trivial | some _ => trivial
theorem only_accounts {S} {c : p.Party → X.Fore} : Only Plain (accounts S fun j => .inl (c j)).run :=
  work_bind (show Only Plain (_ : X.Office _) from ⟨fun _ => rfl, fun _ => trivial⟩) fun _ => only_raise _

/-- The audited set, the bytes, the slots, the roots, the openings and the sums. -/
abbrev Gathered (X : Firm p) := Finset Name × Salt × (Name → X.R.Slot) × (p.Party → Dig) × (p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed)) × (p.Party → Name → X.Sums)
/-- A batch up to the answers to (A2). -/
def gather (X : Firm p) (b : Name) (size : ℕ) : X.Work (Gathered X) := do
  let S := X.crew b
  let slot : Name → X.R.Slot ← orders (.make b)
  settle b none
  let roots : p.Party → Dig ← round S (.lock b)
  orders (.notice S (.ready b))
  let K ← does (sample (subsets (X.attempts b).toFinset size))
  settle b (some K)
  let o : p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed) ← round S (.opens b K)
  let s ← does (sample (unif Salt))
  let y : p.Party → Name → X.Sums ← round S (.sums K s)
  pure (K, s, slot, roots, o, y)
theorem only_gather (b size) : Only Plain (gather X b size).run :=
  work_bind (only_orders trivial) fun _ => work_bind (only_settle ..) fun _ => work_bind (only_round trivial) fun _ => work_bind (only_orders trivial) fun _ =>
    work_bind (fun _ _ => trivial) fun _ => work_bind (only_settle ..) fun _ => work_bind (only_round trivial) fun _ => work_bind (fun _ _ => trivial) fun _ =>
    work_bind (only_round trivial) fun _ => trivial
theorem prepareBy_eq (r : Tests) (A : Mat) (b size) : ∃ rest : Gathered X → X.Work (List Stock), prepareBy r A b size = (do
    let z ← gather X b size
    z.1.toList.forM fun a => examineBy r (X.crew b) z.1 z.2.1 a (z.2.2.1 a) (fun j => ((z.2.2.2.2.1 j).2 a).2) (z.2.2.2.2.2 · a)
    rest z) :=
  ⟨fun z => do
    let again : p.Party → Dig ← does (each p.N fun j => rootOf A b z.1 j (z.2.2.2.2.1 j))
    raise { named := {j ∈ X.crew b | again j ≠ z.2.2.2.1 j} }
    ((X.attempts b).filter (· ∉ z.1)).mapM fun a => do
      let x := X.stocked A a fun j => ((z.2.2.2.2.1 j).1 a).2
      orders (.notice (X.crew b) (.take a x.w)); pure x, by simp only [prepareBy, gather, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]⟩

/-- Beside the cheaters that follow the steps no event ends this part (the proof of `Names.Batch.before`). -/
theorem gathered_before (fine : X.Fine C C' ε) {size u r u'} (i : Begins C key g t Q b size u) (h : Runs C C' Q key g _ (gather X b size).run u r u') :
    ∃ K s slot roots o y, r = .ok (K, s, slot, roots, o, y) ∧ #K = size ∧ Before C C' key g t b K s slot roots o y u' := by
  have k := Sound.keeps; have k' := keepsNet
  have say := saysAhead p X C C' Q ε key g t fine
  have sz := staysZero
  have zr {α} {A : X.Office α} {v a v'} (h : Runs C C' Q key g (cheat C key.pub t) A v a v') (z : Zero v.2) : Zero v'.2 := sz p X C C' Q ε key g t fine _ _ _ _ _ (runs_plain.2 h) z
  have calm {K x v v'} (h : Runs C C' Q key g (cheat C key.pub t) (settle b K).run v x v') : x = .ok () ∧ Firm.Quiet g _ v v' := by
    obtain ⟨a, w, h1, h2⟩ := path_run_lift_bind.1 h
    obtain rfl := (say v w b ∅).1 K a h1
    obtain ⟨rfl, rfl⟩ := h2
    rcases runs_settle h1 with ⟨-, q⟩ | ⟨_, e, -⟩
    exacts [⟨rfl, q⟩, nomatch e]
  have bud : Budget b (u.2.2.1.desk.book.tries + (X.attempts b).length) u.2 :=
    Nat.add_le_add_left ((card_filter_le _ _).trans (List.toFinset_card_le _)) _
  replace h := path_run_lift_bind.1 h
  obtain ⟨slot, u₁, h₁, h⟩ := h
  obtain ⟨n₁, un₁, st₁, fx₁, sl₁⟩ := makes_of k k' p X C C' Q ε key g _ fine b u slot u₁ i.set i.fresh h₁
  have i₁ := (i.set.runs k k' fine h₁).1
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₂, rfl⟩ | ⟨_, u₂, h₂, h⟩
  · cases (calm h₂).1
  have q₂ := (calm h₂).2
  have n₂ := quiet_inside q₂ b
  obtain ⟨i₂, l₂, f₂, -⟩ := i₁.runs k k' fine h₂
  have fx₂ : ∀ y ∈ X.items b, y ∈ u₂.1.fixed := fun y hy => f₂ (fx₁ y hy)
  have lock {x v} (h₃ : Runs C C' Q key g _ (round (X.crew b) (.lock b)).run u₂ x v) : ∃ a m, x = .ok m ∧ (∀ j ∈ X.crew b, a j = some (m j)) ∧
      (Inside _ b u₂ v ∧ Unheld b v.2 ∧ v.1.roots b = (a, v.1.asked) ∧ ∀ j ∈ X.crew b \ C, v.2.1.stage j b = .locked ∧ ∃ r, a j = some r ∧ Rooted C' key g b j r v.2) ∧
      ∀ j ∈ C, a j = some (root key g b j) ∧ Known key g v.1.asked b j := by
    obtain ⟨a, h, w⟩ := round_ok h₃
    have s := locks_of k k' p X C C' Q ε key g _ fine b u₂ a v i₂ (un₁.quiet q₂) (q₂.front ▸ st₁) h
    have c := (say u₂ v b _).2.1 a fx₂ i₂.net.holds h
    obtain ⟨m, e, got⟩ := w (all_answer (fun j hj => (s.2.2.2 j hj).2.elim fun _ e => e.1.trans_ne nofun) fun j hj => (c j hj).1.trans_ne nofun)
    exact ⟨a, m, e, got, s, c⟩
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₃, rfl⟩ | ⟨roots, u₃, h₃, h⟩
  · obtain ⟨_, _, e', -⟩ := lock h₃; cases e'
  obtain ⟨a₀, _, e', got, ⟨n₃, un₃, stood, st₃⟩, kn⟩ := lock h₃
  cases e'
  obtain ⟨i₃, l₃, f₃, -⟩ := i₂.runs k k' fine h₃
  replace h := path_run_lift_bind.1 h
  obtain ⟨_, u₄, h₄, h⟩ := h
  obtain ⟨n₄, s₄, rd₄⟩ := readies_of k k' p X C C' Q ε key g _ fine b u₃ u₄ i₃ un₃ (fun j hj => (st₃ j hj).1) h₄
  obtain ⟨i₄, -, f₄, -⟩ := i₃.runs k k' fine h₄
  replace h := path_run_lift_bind.1 h
  obtain ⟨K, _, h₅, h⟩ := h
  obtain ⟨hK, e⟩ := path_sample.1 h₅
  obtain rfl := e.symm
  obtain ⟨sub, card⟩ := Sound.Batch.mem_subsets (by rw [List.toFinset_card_of_nodup (nodup_attempts fine.ok b)]; exact i.size) hK
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₆, rfl⟩ | ⟨_, u₆, h₆, h⟩
  · cases (calm h₆).1
  have q₆ := (calm h₆).2
  obtain ⟨i₆, -, f₆, -⟩ := i₄.runs k k' fine h₆
  have n₆' := ((n₂.trans n₃).trans n₄).trans (quiet_inside q₆ b)
  have fx₆ : ∀ y ∈ X.items b, y ∈ u₆.1.fixed := fun y hy => f₆ (f₄ (f₃ (fx₂ y hy)))
  have opens {x v} (h₇ : Runs C C' Q key g _ (round (X.crew b) (.opens b K)).run u₆ x v) := (round_ok h₇).imp fun a h =>
    have s := opens_of k k' p X C C' Q ε key g _ fine b K u₆ a v i₆ (rd₄.quiet q₆) sub (le_trans ((n₁.trans n₆').1.budget _ bud) i.cap) h.1
    have c := (say u₆ v b _).2.2.1 K a fx₆ h.1
    And.intro (h.2 (all_answer (fun j hj => (s.2.2.2.2.2.2 j hj).elim fun _ e => e.1.trans_ne nofun) fun j hj => (c j hj).elim fun _ e => e.1.trans_ne nofun)) (And.intro s c)
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₇, rfl⟩ | ⟨o, u₇, h₇, h⟩
  · obtain ⟨_, ⟨_, e', -⟩, -⟩ := opens h₇; cases e'
  obtain ⟨a₇, ⟨_, e', got₇⟩, ⟨n₇, s₇, ps₇, -, wt₇, sm₇, op₇⟩, ch₇⟩ := opens h₇
  cases e'
  obtain ⟨i₇, -, f₇, -⟩ := i₆.runs k k' fine h₇
  replace h := path_run_lift_bind.1 h
  obtain ⟨s, _, h₈, h⟩ := h
  obtain ⟨-, e⟩ := path_sample.1 h₈
  obtain rfl := e.symm
  have sums {x v} (h₉ : Runs C C' Q key g _ (round (X.crew b) (.sums K s)).run u₇ x v) := (round_ok h₉).imp fun a h =>
    have z := sums' p X C C' Q ε key g _ fine b K s u₇ a v ps₇ sub sm₇ h.1
    have c := (say u₇ v b _).2.2.2.1 K s a h.1
    And.intro (h.2 (all_answer (fun j hj => (z.2.2.2.2 j hj).elim fun _ e => e.1.trans_ne nofun) fun j hj => (c j hj).trans_ne nofun)) (And.intro z c)
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₉, rfl⟩ | ⟨y, u₉, h₉, h⟩
  · obtain ⟨_, ⟨_, e', -⟩, -⟩ := sums h₉; cases e'
  obtain ⟨a₉, ⟨_, e', got₉⟩, ⟨n₉, s₉, w₉, ps₉, tl₉⟩, ch₉⟩ := sums h₉
  cases e'
  obtain ⟨i₉, l₉, f₉, -⟩ := i₇.runs k k' fine h₉
  obtain ⟨-, l₃₉, -, a₃₉⟩ := i₃.runs k k' fine (path_bind.2 ⟨_, _, h₄, path_bind.2 ⟨_, _, h₆, path_bind.2 ⟨_, _, h₇, h₉⟩⟩⟩ :
    Runs C C' Q key g _ (_ >>= fun _ => _ >>= fun _ => _ >>= fun _ => _) u₃ _ u₉)
  have s₃₉ := ((s₄.trans (quiet_same q₆)).trans s₇).trans s₉
  have keep {s t : X.State} (l : Later s t) (n : ∀ y ∈ X.items b, s.1.names (some y) ≠ none) : ∀ y ∈ X.items b, t.1.names (some y) ≠ none := fun y hy => by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (n y hy); rw [l.names _ m e]; exact Option.some_ne_none _
  have nm₇ : ∀ y ∈ X.items b, u₇.2.1.names (some y) ≠ none := keep (i₆.runs k k' fine h₇).2.1 (rd₄.quiet q₆).named
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨K, s, slot, roots, o, y, rfl, card, ⟨i₉, zr h₉ (zr h₇ (zr h₆ (zr h₄ (zr h₃ (zr h₂ (zr h₁ i.zero)))))), sub, fun y hy => f₉ (f₇ (fx₆ y hy)), fun a ha => ?_, ps₉, w₉ ▸ wt₇,
    fun j hj => ?_, fun j hj => ?_, fun j hj x hx => ?_, fun j hj x hx => ?_, fun j hj => ?_, fun j hj => ?_⟩⟩
  · have m := mem_attempts.1 ha
    rw [sl₁ a ha, later_at l₃₉ (un₃.named _ m), later_at l₃ ((un₁.quiet q₂).named _ m), later_at l₂ (un₁.named _ m)]
  · have c := kn j (mem_inter.1 hj).2
    rw [s₃₉.2, stood]
    exact ⟨c.1, c.2, Known.later c.2 i₉.net.holds a₃₉, Option.some.inj ((got j (mem_inter.1 hj).1).symm.trans c.1)⟩
  · obtain ⟨-, r, e, rt⟩ := st₃ j hj
    cases (got j (mem_sdiff.1 hj).1).symm.trans e
    exact rt.later i₃.sane l₃₉ s₃₉ un₃.named
  · obtain ⟨r, e, op⟩ := op₇ j hj
    cases (got₇ j (mem_sdiff.1 hj).1).symm.trans e
    rw [s₉.1, later_truth l₉ i₇.sane (nm₇ _ (mem_attempts.1 (mem_leaves.1 hx).1))]
    exact op x hx
  · obtain ⟨r, e, tl⟩ := tl₉ j hj
    cases (got₉ j (mem_sdiff.1 hj).1).symm.trans e
    exact tl x hx
  · obtain ⟨r, e, op⟩ := ch₇ j (mem_inter.1 hj).2
    cases (got₇ j (mem_inter.1 hj).1).symm.trans e
    exact op
  · exact Option.some.inj ((got₉ j (mem_inter.1 hj).1).symm.trans (ch₉ j (mem_inter.1 hj).2))

end RobustTables.Witness.Controls
