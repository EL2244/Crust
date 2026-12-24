import Seed.Proof.SessionKemWorld
/-! # Worlds along a path: what states keep, and worlds that read alike answer alike -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Uq Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

section Machine
variable {τ : Types} {q : Plan p τ} {e : Env p τ} {m m' : Member p τ} {x : Inbox p τ} {y : Post p τ}
theorem round_cases (h : round q e m x = some (m', y)) :
    (m.rank < 2 ∧ m'.held = m.held ∧ (m'.rank < 2 ∧ m'.joins = m.joins ∨ m.last = some .join ∧ m'.joins = listIn e.s x ∧
      m'.joins e.me = some ((q.kem.keygen e.seed).1, e.vk)) ∧ ∀ a, y.2.1 ≠ .answer a) ∨
    (2 ≤ m.rank ∧ m'.joins = m.joins ∧ (m'.held = m.held ∨ ∀ i, (m'.held i).isSome → i ∈ members e m) ∧
      ∀ a, y.2.1 = .answer a → y.1 = .run (runOf q e m)) := by
  have ext := (round_ext h).1
  unfold round at h
  split at h <;> rename_i hl
  · cases h
    exact .inl ⟨by simp [Member.rank, hl], rfl, .inl ⟨by simp [Member.rank, Step.rank], rfl⟩, fun _ a => by cases a⟩
  · obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    exact .inl ⟨by simp [Member.rank, hl, Step.rank], rfl, .inr ⟨hl, rfl, hc.2⟩, fun _ a => by cases a⟩
  · cases h
    refine .inr ⟨by simp [Member.rank, hl, Step.rank], rfl, .inr fun i hi => ?_, fun _ a => by cases a⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hi)
    exact (receive_header ha).1
  all_goals
    refine .inr ⟨by simp [Member.rank, hl, Step.rank], ext.joins (by simp [Member.rank, hl, Step.rank]),
      .inl (ext.held (by simp [Member.rank, hl, Step.rank])), fun a ha => ?_⟩
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · unfold settle at h
      dsimp only at h
      split_ifs at h <;> cases h <;> cases ha
    · cases h; rfl
  · unfold file settle at h
    dsimp only at h
    split_ifs at h <;> cases h <;> cases ha
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h; cases ha
  · unfold coin at h
    split_ifs at h <;> cases h <;> cases ha
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; cases ha
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; cases ha
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; cases ha
  · cases h
theorem listIn_mem {s : S} {j : F} (h : (listIn s x j).isSome) : j ∈ p.committee s := by
  unfold listIn at h
  split at h
  · by_contra hn
    simp [hn] at h
  · cases h
end Machine

variable {W W' : World w} {z : Draws w Dg Y} {σ : State w Dg} {xs ys : List (KCall w Dg)} {real : Bool}
  {a : Dg → V → F → F → K → K} {b : Dg → F → F → K → Point p w.τ}
/-- A step that is not a round leaves members and log, names a run truly, and moves the book or leaves it. -/
theorem kstep_other {x : KCall w Dg} (hx : ∀ π y, x ≠ .game (.round π y)) :
    (kstep W z σ x).mem = σ.mem ∧ (kstep W z σ x).log = σ.log ∧
      ((kstep W z σ x).named = σ.named ∨ ∃ r, (kstep W z σ x).named = name z σ r) ∧
      ((kstep W z σ x).book = σ.book ∨ ∃ c, (kstep W z σ x).book = σ.book.move c) := by
  have bk : ∀ (c : W.fr.Call) (c' : w.Call), (bookTo W.fr σ.book).move c = bookTo W.fr (σ.book.move c') →
      bookTo w ((bookTo W.fr σ.book).step Safe c) = σ.book ∨
        ∃ c'', bookTo w ((bookTo W.fr σ.book).step Safe c) = σ.book.move c'' := fun c c' e => by
    unfold Book.step
    split_ifs
    · exact .inr ⟨c', by rw [e]; rfl⟩
    · exact .inl rfl
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π x => exact absurd rfl (hx π x)
    | hash x => cases x <;> first | exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩ | exact ⟨rfl, rfl, .inr ⟨_, rfl⟩, .inl rfl⟩
    | fix t => simp only [kstep, Call.to, step]; split_ifs <;> exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
    | corrupt c => exact ⟨rfl, rfl, .inl rfl, bk _ (.corrupt c) rfl⟩
    | erase π c => exact ⟨rfl, rfl, .inl rfl, bk _ (.erase π c) rfl⟩
    | vote r v j i c => exact ⟨rfl, rfl, .inr ⟨r, rfl⟩, bk _ (.vote r v j i c) rfl⟩
    | testSeed r u => exact ⟨rfl, rfl, .inr ⟨r, rfl⟩, bk _ (.testSeed r u) rfl⟩
    | tail r v =>
      exact ⟨rfl, rfl, .inl rfl, bk _ (.tail r v) (by simp only [Book.move, apply_ite (bookTo _)]; rfl)⟩
    | testTail r v =>
      exact ⟨rfl, rfl, .inl rfl, bk _ (.testTail r v) (by simp only [Book.move, apply_ite (bookTo _)]; rfl)⟩
    | _ => exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
  all_goals exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
theorem move_grows (β : w.Book) (c : w.Call) : β.corrupt ⊆ (β.move c).corrupt ∧ β.exposed ⊆ (β.move c).exposed ∧
    ∀ π ∈ (β.move c).exposed, π ∈ β.exposed ∨ p.party (w.attempt π) (w.point π) ∈ (β.move c).corrupt := by
  cases c with
  | corrupt a =>
    refine ⟨subset_insert _ _, subset_union_left, fun π h => (mem_union.1 h).imp_right fun h => ?_⟩
    have := (@mem_filter _ _ (_) _ _).1 h
    exact mem_insert.2 (.inl this.2)
  | tail => simp only [Book.move]; split_ifs <;> exact ⟨Subset.refl _, Subset.refl _, fun _ => .inl⟩
  | testTail => simp only [Book.move]; split_ifs <;> exact ⟨Subset.refl _, Subset.refl _, fun _ => .inl⟩
  | _ => exact ⟨Subset.refl _, Subset.refl _, fun _ => .inl⟩
theorem name_true (ht : ∀ δ r, σ.named δ = some r → z.hash (.run r) = δ) (r₀ : w.τ.Run) (δ : Dg) (r : w.τ.Run)
    (h : name z σ r₀ δ = some r) : z.hash (.run r) = δ := by
  unfold name at h
  split_ifs at h with hc
  · cases h; exact hc.2
  · exact ht δ r h
theorem kout_round {π x m y} (h : kout W z σ π x = some (m, y)) : Allowed σ π ∧
    round (kplan W z) (kenv W z π (listOf z σ π x)) (σ.mem π) (inbox z σ π x) = some (m, y) :=
  Option.ite_none_right_eq_some.1 ((kout_eq ..).symm.trans h)

/-- σ' is a later state. -/
structure Later (σ σ' : State w Dg) : Prop where
  corrupt : σ.book.corrupt ⊆ σ'.book.corrupt
  exposed : σ.book.exposed ⊆ σ'.book.exposed
  mem : ∀ π, (σ.mem π).Ext (σ'.mem π)
  log : σ.log ⊆ σ'.log
theorem step_keeps (ht : Tidy W z σ) (x : KCall w Dg) : Tidy W z (kstep W z σ x) ∧ Later σ (kstep W z σ x) := by
  by_cases hx : ∃ π y, x = .game (.round π y)
  · obtain ⟨π, x, rfl⟩ := hx
    rw [kstep_round]
    rcases ho : kout W z σ π x with _ | ⟨m, y⟩
    · exact ⟨ht, Subset.refl _, Subset.refl _, fun _ => .refl _, List.Subset.refl _⟩
    obtain ⟨-, hr⟩ := kout_round ho
    have ext := round_ext hr
    have cs := round_cases hr
    have up : ∀ {E : Pr → Member p (τ w Dg) → Prop}, E π m → (∀ ρ, E ρ (σ.mem ρ)) →
        ∀ ρ, E ρ (Function.update σ.mem π m ρ) := fun h1 h2 ρ => by
      by_cases e : ρ = π
      · subst e; rwa [Function.update_self]
      · rw [Function.update_of_ne e]; exact h2 ρ
    have later : ∀ ρ, (σ.mem ρ).Ext (Function.update σ.mem π m ρ) := fun ρ => by
      by_cases e : ρ = π
      · subst e; rw [Function.update_self]; exact ext.1
      · rw [Function.update_of_ne e]; exact .refl _
    refine ⟨⟨up (E := fun ρ m => ∀ j, (m.joins j).isSome → j ∈ p.committee (w.attempt ρ)) ?_ ht.joins,
      up (E := fun ρ m => ∀ j, (m.held j).isSome → j ∈ p.committee (w.attempt ρ)) ?_ ht.held,
      up (E := fun ρ m => 2 ≤ m.rank → m.joins (w.point ρ) = some (W.fr.keys ρ)) ?_ ht.own, ht.owner,
      fun ρ c t h => ?_, fun δ r h => ?_⟩, Subset.refl _, Subset.refl _, later, List.subset_cons_self _ _⟩
    · rcases cs with ⟨-, -, ⟨-, e⟩ | ⟨-, e, -⟩, -⟩ | ⟨-, e, -⟩ <;> rw [e]
      · exact ht.joins π
      · exact fun j => listIn_mem
      · exact ht.joins π
    · rcases cs with ⟨-, e, -⟩ | ⟨-, -, e | e, -⟩
      · rw [e]; exact ht.held π
      · rw [e]; exact ht.held π
      · exact fun i hi => (mem_filter.1 (e i hi)).1
    · rcases cs with ⟨-, -, ⟨e, -⟩ | ⟨-, -, e⟩, -⟩ | ⟨e', e, -⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => e
      · exact fun _ => e ▸ ht.own π e'
    · rcases List.mem_cons.1 h with e | h
      · obtain ⟨rfl, rfl, e0⟩ : ρ = π ∧ c = y.1 ∧ Body.answer t = y.2.1 := by simpa only [Prod.mk.injEq] using e
        rcases cs with ⟨-, -, -, e'⟩ | ⟨e1, e2, -, e3⟩
        · exact absurd e0.symm (e' t)
        · simp only [Function.update_self]
          exact ⟨e1.trans ext.1.rank, by rw [e3 t e0.symm, e2]; rfl⟩
      · obtain ⟨h1, h2⟩ := ht.log ρ c t h
        exact ⟨h1.trans (later ρ).rank, by rw [h2]; dsimp only; rw [(later ρ).joins h1]⟩
    · dsimp only at h
      split_ifs at h
      · exact ht.named δ r h
      · exact name_true ht.named _ δ r h
  · obtain ⟨e1, e2, e3, e4⟩ := kstep_other (W := W) (z := z) (σ := σ) fun π y e => hx ⟨π, y, e⟩
    have g : σ.book.corrupt ⊆ (kstep W z σ x).book.corrupt ∧ σ.book.exposed ⊆ (kstep W z σ x).book.exposed ∧
        ∀ π ∈ (kstep W z σ x).book.exposed, π ∈ σ.book.exposed ∨
          p.party (w.attempt π) (w.point π) ∈ (kstep W z σ x).book.corrupt := by
      rcases e4 with e | ⟨c, e⟩ <;> rw [e]
      · exact ⟨Subset.refl _, Subset.refl _, fun _ => .inl⟩
      · exact move_grows _ c
    refine ⟨⟨e1 ▸ ht.joins, e1 ▸ ht.held, e1 ▸ ht.own, fun π h => (g.2.2 π h).elim (fun h => g.1 (ht.owner π h)) id,
      by rw [e1, e2]; exact ht.log, ?_⟩, g.1, g.2.1, fun π => e1 ▸ .refl _, e2 ▸ List.Subset.refl _⟩
    rcases e3 with e | ⟨r, e⟩ <;> rw [e]
    · exact ht.named
    · exact name_true ht.named r
theorem tidy_kst : Tidy W z (kst W z xs) := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => absurd h (Nat.not_succ_le_zero 1),
      fun _ h => absurd h (notMem_empty _), fun _ _ _ h => (by cases h), fun _ _ h => by cases h⟩
  | cons x xs ih => rw [kst_cons]; exact (step_keeps ih x).1
theorem later_kst (h : ys <:+ xs) : Later (kst W z ys) (kst W z xs) := by
  induction xs with
  | nil =>
    rw [List.suffix_nil.1 h]
    exact ⟨Subset.refl _, Subset.refl _, fun _ => .refl _, List.Subset.refl _⟩
  | cons x xs ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact ⟨Subset.refl _, Subset.refl _, fun _ => .refl _, List.Subset.refl _⟩
    · have a := ih h
      have b := (step_keeps (tidy_kst (W := W) (z := z) (xs := xs)) x).2
      rw [← kst_cons] at b
      exact ⟨a.corrupt.trans b.corrupt, a.exposed.trans b.exposed, fun π => (a.mem π).trans (b.mem π),
        List.Subset.trans a.log b.log⟩

/-- The book depends on the calls and the public keys alone. -/
theorem book_kst (h : ∀ x, W'.fr.ek x = W.fr.ek x) (z' : Draws w Dg Y) : (kst W' z' xs).book = (kst W z xs).book := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [kst_cons, kst_cons]
    generalize kst W' z' xs = σ' at ih
    generalize kst W z xs = σ at ih
    have bk : ∀ (c : W.fr.Call) (c' : W'.fr.Call) (γ : w.Book), (bookTo W.fr σ.book).move c = bookTo W.fr γ →
        (bookTo W'.fr σ.book).move c' = bookTo W'.fr γ →
        bookTo w ((bookTo W'.fr σ'.book).step Safe c') = bookTo w ((bookTo W.fr σ.book).step Safe c) :=
      fun c c' γ e e' => by rw [ih]; exact book_congr h e e'
    rcases x with x | _ | _ | _ | _
    · cases x with
      | round π x =>
        rw [kstep_round, kstep_round]
        rcases kout W' z' σ' π x with _ | _ <;> rcases kout W z σ π x with _ | _ <;> exact ih
      | hash x => cases x <;> exact ih
      | fix t => simp only [kstep, Call.to, step]; split_ifs <;> exact ih
      | corrupt c => exact bk (.corrupt c) (.corrupt c) (σ.book.move (.corrupt c)) rfl rfl
      | erase π c => exact bk (.erase π c) (.erase π c) (σ.book.move (.erase π c)) rfl rfl
      | vote r v j i c => exact bk (.vote r v j i c) (.vote r v j i c) (σ.book.move (.vote r v j i c)) rfl rfl
      | testSeed r u => exact bk (.testSeed r u) (.testSeed r u) (σ.book.move (.testSeed r u)) rfl rfl
      | tail r v =>
        refine bk (.tail r v) (.tail r v) (σ.book.move (.tail r v)) ?_ ?_ <;>
          simp only [Book.move, apply_ite (bookTo _)] <;> rfl
      | testTail r v =>
        refine bk (.testTail r v) (.testTail r v) (σ.book.move (.testTail r v)) ?_ ?_ <;>
          simp only [Book.move, apply_ite (bookTo _)] <;> rfl
      | _ => exact ih
    all_goals exact ih

/-- On the call x after xs, the world W' with the tables a, b reads and shows as W does. -/
def Alike (W W' : World w) (z : Draws w Dg Y) (a : Dg → V → F → F → K → K) (b : Dg → F → F → K → Point p w.τ)
    (xs : List (KCall w Dg)) (x : KCall w Dg) : Prop :=
  (∀ o ∈ ops W z (kst W z xs) x, Agree W W' z a b o) ∧ Shows W W' z (kst W z xs) x
theorem kst_congr (h : ∀ x, W'.fr.ek x = W.fr.ek x) (ha : ∀ x ys, x :: ys <:+ xs → Alike W W' z a b ys x) :
    kst W' (z.re a b) xs = kst W z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [kst_cons, kst_cons, ih fun y ys hy => ha y ys (hy.trans (List.suffix_cons _ _))]
    exact kstep_congr tidy_kst h (ha x xs List.suffix_rfl).1 (ha x xs List.suffix_rfl).2
theorem stateOf_eq (W : World w) (z : Draws w Dg Y) (xs) : stateOf W.fr z xs = (kst W z xs).to W.fr := rfl
theorem answer_states (h : ∀ x, W'.fr.ek x = W.fr.ek x) {x : KCall w Dg} (e0 : kst W' (z.re a b) xs = kst W z xs)
    (e1 : kst W' (z.re a b) (x :: xs) = kst W z (x :: xs)) (ha : Alike W W' z a b xs x) :
    answerOf W'.fr real (z.re a b) xs x = answerOf W.fr real z xs x := by
  obtain ⟨ho, hs⟩ := ha
  have ht := tidy_kst (W := W) (z := z) (xs := xs)
  rcases x with x | c | c | c | ⟨r, i, j, t⟩
  · cases x with
    | hashKey δ v j i κ => exact congrArg some ((ho _ (mem_singleton_self _)).2.2 ..)
    | hashStream δ i j κ => exact congrArg some ((ho _ (mem_singleton_self _)).2.1 ..)
    | hash x => cases x <;> rfl
    | round π x =>
      simp only [answerOf, stateOf_eq, e0]
      exact congrArg (Option.map (·.2)) (kout_congr ht h ho hs)
    | coins r i =>
      simp only [answerOf, stateOf_eq, e0, Call.to, Call.back, reply, exposedIn_congr h]
      rfl
    | standing r j =>
      simp only [answerOf, stateOf_eq, e0, Call.to, Call.back, reply, exposedIn_congr h, Frame.keys, h]
      rfl
    | tailPoint r j =>
      simp only [answerOf, stateOf_eq, e0, Call.to, Call.back, reply, exposedIn_congr h]
      rfl
    | vote r v j i c =>
      simp only [answerOf, stateOf_eq, e0, e1]
      refine ite_congr rfl (fun _ => congrArg some ?_) fun _ => rfl
      have := (ho _ (mem_singleton_self _)).2.2 (z.hash (.run r)) v j i
      unfold derived
      split_ifs at this ⊢ <;> exact this
    | _ => simp only [answerOf, stateOf_eq, e0, e1] <;> rfl
  · exact h c
  · simp only [answerOf, stateOf_eq, e0]
    have : Read W'.fr ((kst W z xs).to W'.fr).book c ↔ Read W.fr ((kst W z xs).to W.fr).book c := by cases c <;> rfl
    exact ite_congr (propext this) (fun e => congrArg some (hs (by cases c <;> exact e))) fun _ => rfl
  · simp only [answerOf, stateOf_eq, e0]
    exact ite_congr rfl (fun e => congrArg some (hs e)) fun _ => rfl
  · simp only [answerOf, stateOf_eq, e0, exposedIn_congr h]
    exact ite_congr rfl (fun e => congrArg some (hs e)) fun _ => rfl
theorem stepAt_to (W : World w) (z : Draws w Dg Y) (σ : State w Dg) (x : KCall w Dg) :
    (stepAt W.fr z (σ.to W.fr) x).to w = kstep W z σ x := by cases x <;> rfl
theorem answerOf_at (W : World w) (z : Draws w Dg Y) (xs) (x : KCall w Dg) :
    answerOf W.fr real z xs x = answerAt W.fr real z ((kst W z xs).to W.fr) x := by
  cases x with
  | game u => cases u <;> rfl
  | _ => rfl
theorem answerAt_congr {σ : State w Dg} (ht : Tidy W z σ) (h : ∀ x, W'.fr.ek x = W.fr.ek x) {x : KCall w Dg}
    (ho : ∀ o ∈ ops W z σ x, Agree W W' z a b o) (hs : Shows W W' z σ x) :
    answerAt W'.fr real (z.re a b) (σ.to W'.fr) x = answerAt W.fr real z (σ.to W.fr) x := by
  have e1 := kstep_congr ht h ho hs
  rcases x with x | c | c | c | ⟨r, i, j, t⟩
  · have f : ∀ (W : World w) (z : Draws w Dg Y),
        step (z.to W.fr) (σ.to W.fr) Safe (x.to W.fr) = (kstep W z σ (.game x)).to W.fr := fun _ _ => rfl
    cases x with
    | hashKey δ v j i κ => exact congrArg some ((ho _ (mem_singleton_self _)).2.2 ..)
    | hashStream δ i j κ => exact congrArg some ((ho _ (mem_singleton_self _)).2.1 ..)
    | hash x => cases x <;> rfl
    | round π x => exact congrArg (Option.map (·.2)) (kout_congr ht h ho hs)
    | coins r i =>
      simp only [answerAt, Call.to, Call.back, reply, exposedIn_congr h]
      rfl
    | standing r j =>
      simp only [answerAt, Call.to, Call.back, reply, exposedIn_congr h, Frame.keys, h]
      rfl
    | tailPoint r j =>
      simp only [answerAt, Call.to, Call.back, reply, exposedIn_congr h]
      rfl
    | vote r v j i c =>
      simp only [answerAt, f, e1]
      refine ite_congr rfl (fun _ => congrArg some ?_) fun _ => rfl
      have := (ho _ (mem_singleton_self _)).2.2 (z.hash (.run r)) v j i
      unfold derived
      split_ifs at this ⊢ <;> exact this
    | _ => simp only [answerAt, f, e1] <;> rfl
  · exact h c
  · have : Read W'.fr (σ.to W'.fr).book c ↔ Read W.fr (σ.to W.fr).book c := by cases c <;> rfl
    exact ite_congr (propext this) (fun e => congrArg some (hs (by cases c <;> exact e))) fun _ => rfl
  · exact ite_congr rfl (fun e => congrArg some (hs e)) fun _ => rfl
  · simp only [answerAt, exposedIn_congr h]
    exact ite_congr rfl (fun e => congrArg some (hs e)) fun _ => rfl
theorem answer_congr (h : ∀ x, W'.fr.ek x = W.fr.ek x) {x : KCall w Dg}
    (ha : ∀ y ys, y :: ys <:+ x :: xs → Alike W W' z a b ys y) :
    answerOf W'.fr real (z.re a b) xs x = answerOf W.fr real z xs x :=
  answer_states h (kst_congr h fun y ys hy => ha y ys (hy.trans (List.suffix_cons _ _))) (kst_congr h ha)
    (ha x xs List.suffix_rfl)

theorem card_roundOps {N : ℕ} (hN : ∀ s, #(p.committee s) ≤ N) (π : Pr) (x : Inbox p (τ w Dg)) (J) :
    #(roundOps W π x J) ≤ (N + 2) ^ 2 := by
  have o1 : ∀ o : Option (Op w), #o.toFinset ≤ 1 := fun o => by cases o <;> simp
  refine (card_insert_le _ _).trans (le_trans (Nat.add_le_add_right
    ((card_biUnion_le_card_mul _ _ (N + 3) fun i _ => ?_).trans (Nat.mul_le_mul_right _ (hN _))) 1) (by nlinarith))
  refine (card_insert_le _ _).trans (le_trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add (o1 _) (o1 _)))
      ((card_biUnion_le_card_mul _ _ 1 fun j _ => o1 _).trans (Nat.mul_le_mul_right _ (hN _))))) 1) (by omega))
/-- The call is a round. -/
def isRound : KCall w Dg → Bool := (· matches .game (.round ..))
theorem card_ops {N : ℕ} (hN : ∀ s, #(p.committee s) ≤ N) (x : KCall w Dg) :
    #(ops W z σ x) ≤ if isRound x then (N + 2) ^ 2 else 1 := by
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π x =>
      simp only [ops, isRound, if_true]
      split_ifs
      · exact card_roundOps hN ..
      · simp
    | _ => simp [ops, isRound]
  all_goals simp [ops, isRound]
end Seed.Session.Real
