import RimeCapped.Witness.Base
import RimeCapped.Levers.Witness.Claims
import Common.Tools.Law
/-! # The chance of an event, from the results on given answers -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
variable {ρ : Row} {α β : Type} {D : Draws ρ}

/-- Answers of the oracles: H on the inputs in dom, the hash with labels, and F, which may be any relation. -/
structure Ora (D : Draws ρ) where (H : Bytes → Out) (dom : Set Bytes) (C : (c : Cell ρ) → c.Ans D) (F : Dig → Dig → Prop)
def Ora.rel (O : Ora D) : (z : Bytes ⊕ Cell ρ ⊕ Dig) → Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig) z → Prop
  | .inl y, v => v = O.H y ∧ y ∈ O.dom | .inr (.inl c), v => v = O.C c | .inr (.inr l), v => O.F l v
/-- The answers can be drawn, and F is a function where it answers. -/
def Ora.Fits (O : Ora D) : Prop := (∀ c, O.C c ∈ (c.law D).support) ∧ ∀ l v v', O.F l v → O.F l v' → v = v'
/-- The same answers with F left open. -/
def Ora.free (O : Ora D) : Ora D := { O with F := fun _ _ => True }
theorem free_of {O : Ora D} {p : Code D α} {a} (h : Can O.rel p a) : Can O.free.rel p a :=
  h.mono fun | .inl _, _, k => k | .inr (.inl _), _, k => k | .inr (.inr _), _, _ => trivial
@[simp] theorem can_hash {O : Ora D} {y v} : Can O.rel (Code.hash D y) v ↔ v = O.H y ∧ y ∈ O.dom := can_call
@[simp] theorem can_ask {O : Ora D} {c v} : Can O.rel (Code.ask D c) v ↔ v = O.C c := can_call
@[simp] theorem can_own {O : Ora D} {l v} : Can O.rel (Code.own D l) v ↔ O.F l v := can_call
theorem is_hash (O : Ora D) (y) : Is O.rel (Code.hash D y) (O.H y) := ⟨fun _ h => (can_hash.1 h).1⟩
theorem is_ask (O : Ora D) (c) : Is O.rel (Code.ask D c) (O.C c) := ⟨fun _ h => can_ask.1 h⟩

/-- The program on H alone, with the other oracles drawn aside. -/
abbrev onH (p : Code D α) : P α := aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) p
theorem can_of_mem {p : Code D α} {r} (h : r ∈ (lawWith (ro fun _ => unif Out) (onH p) fun _ => none).support) :
    ∃ O : Ora D, O.Fits ∧ (∀ y ∈ O.dom, r.2 y = some (O.H y)) ∧ Can O.rel p r.1 := by
  obtain ⟨⟨a, U⟩, h', e⟩ := can_map.1 (can_of_ro h).2
  obtain ⟨g, h'⟩ := can_of_keeps h'
  refine ⟨⟨fun y => (r.2 y).getD 0, {y | (r.2 y).isSome}, fun c => (U (.inl c)).getD (c.law D).support_nonempty.some,
    fun l v => U (.inr l) = some v⟩, ⟨fun c => ?_, fun l v v' e e' => Option.some.inj (e.symm.trans e')⟩, fun y hy => ?_, e ▸ h'.mono ?_⟩
  · rcases k : U (.inl c) with _ | v <;> simp only [k, Option.getD_none, Option.getD_some]
    · exact Set.Nonempty.some_mem _
    · exact (g.2 _ v k).resolve_left nofun
  · obtain ⟨v, k⟩ := Option.isSome_iff_exists.1 hy; simp [k]
  · rintro (y | c | l) v k
    · exact ⟨by simp [show r.2 y = some v from k], by simp [show r.2 y = some v from k]⟩
    · show v = (U (.inl c)).getD _
      rw [show U (.inl c) = some v from k]; rfl
    · exact k
theorem law_onH (p : Code D α) : law (onH p) (fun _ => none) = (lawWith (ro fun _ => unif Out) (onH p) fun _ => none).map Prod.fst := by
  rw [law_eq_lazy, lazy_eq_lawWith]; rfl
theorem can_of_law {p : Code D α} {a} (h : a ∈ (law (onH p) fun _ => none).support) : ∃ O : Ora D, O.Fits ∧ Can O.rel p a := by
  rw [law_onH, PMF.mem_support_map_iff] at h
  obtain ⟨r, h, rfl⟩ := h
  exact (can_of_mem h).imp fun _ k => ⟨k.1, k.2.2⟩
theorem pr_one {p : Code D Prop} (h : ∀ O : Ora D, O.Fits → ∀ b, Can O.rel p b → b) : Pr (onH p) = 1 := by
  have : law (onH p) (fun _ => none) True = 1 := (PMF.apply_eq_one_iff _ _).2 <|
    Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun b m => let ⟨O, f, k⟩ := can_of_law m; eq_true (h O f b k)⟩
  rw [Pr, this]; rfl
theorem pr_zero {p : Code D Prop} (h : ∀ O : Ora D, O.Fits → ¬ Can O.rel p True) : Pr (onH p) = 0 := by
  have : law (onH p) (fun _ => none) True = 0 := (PMF.apply_eq_zero_iff _ _).2 fun m => let ⟨O, f, k⟩ := can_of_law m; h O f k
  rw [Pr, this]; rfl
/-- Total answers. -/
def Ora.of (H : Bytes → Out) (C : (c : Cell ρ) → c.Ans D) (f : Dig → Dig) : Ora D := ⟨H, .univ, C, fun l v => v = f l⟩
theorem Ora.of_total (H) (C : (c : Cell ρ) → c.Ans D) (f) : ∀ z, ∃ v, (Ora.of H C f).rel z v
  | .inl _ => ⟨_, rfl, trivial⟩ | .inr (.inl _) => ⟨_, rfl⟩ | .inr (.inr _) => ⟨_, rfl⟩
theorem pr_pos {p : Code D Prop} {H C f} (hC : ∀ c : Cell ρ, C c ∈ (c.law D).support) (h : Can (Ora.of H C f).rel p True) : 0 < Pr (onH p) := by
  obtain ⟨U, k⟩ := keeps_of_can (G := fun y v => v = H y) (V' := Two (Cell.Ans D) fun _ => Dig)
    (ν := fun | .inl c => c.law D | .inr _ => unif Dig) (g := fun | .inl c => C c | .inr l => f l)
    (fun | .inl c => hC c | .inr _ => by simp) (p := p) (a := True)
    (h.mono fun | .inl _, _, k => k.1 | .inr (.inl _), _, k => k | .inr (.inr _), _, k => k) (U := fun _ => none) nofun
  have := mem_lazy_of_can (ν := fun _ => unif Out) (g := H) (fun _ => by simp) (p := onH p) (can_map.2 ⟨_, k, rfl⟩) (T := fun _ => none) nofun
  rw [← law_eq_lazy] at this
  exact ENNReal.toReal_pos this (PMF.apply_ne_top _ _)

/-! ## Runs of a caller -/
/-- The first state of the party. -/
abbrev start : State ρ := ⟨none, none, [], .empty, [], []⟩
/-- The host with its record of moves. -/
abbrev logged (h : (m : Move ρ) → State ρ → Code D (m.Reply D × State ρ)) (m : Move ρ) (u : State ρ × List (Move ρ)) :
    Code D (m.Reply D × State ρ × List (Move ρ)) := (fun r => (r.1, r.2, m :: u.2)) <$> h m u.1
theorem unlog {O : Ora D} {h : (m : Move ρ) → State ρ → Code D (m.Reply D × State ρ)} {p : Lead D α} {s l r}
    (c : Can O.rel (p.serve (logged h) (s, l)) r) : Can O.rel (p.serve h s) (r.1, r.2.1) := by
  induction p generalizing s l with
  | ret a => cases c; rfl
  | draw μ k ih => exact c.imp fun v c => ⟨c.1, ih v c.2⟩
  | ask m k ih =>
    obtain ⟨_, d, c⟩ := can_bind.1 c
    obtain ⟨u, d', rfl⟩ := can_map.1 d
    exact can_bind.2 ⟨u, d', ih _ c⟩
theorem relog {O : Ora D} {h : (m : Move ρ) → State ρ → Code D (m.Reply D × State ρ)} {p : Lead D α} {s r} (l)
    (c : Can O.rel (p.serve h s) r) : ∃ l', Can O.rel (p.serve (logged h) (s, l)) (r.1, r.2, l') := by
  induction p generalizing s l with
  | ret a => cases c; exact ⟨l, rfl⟩
  | draw μ k ih => obtain ⟨v, m, c⟩ := c; exact (ih v l c).imp fun _ c => ⟨v, m, c⟩
  | ask m k ih =>
    obtain ⟨u, d, c⟩ := can_bind.1 c
    exact (ih u.1 (m :: l) c).imp fun _ c => can_bind.2 ⟨_, can_map.2 ⟨u, d, rfl⟩, c⟩
variable {h : Host D} {𝒜 : (Rho × Mat) × List ρ.Samples → Lead D α} {E : View ρ α → Code D Prop}
/-- The view v can end a run on the answers O. -/
def Ends (O : Ora D) (h : Host D) (𝒜 : (Rho × Mat) × List ρ.Samples → Lead D α) (v : View ρ α) : Prop :=
  ∃ l, some (v.x, l) ∈ (D.search 64).support ∧ Can O.rel ((𝒜 (v.a, l)).serve (logged (h v.a v.x)) (start, [])) (v.out, v.state, v.log)
theorem Ends.unlog {O : Ora D} {v : View ρ α} (e : Ends O h 𝒜 v) :
    ∃ l, some (v.x, l) ∈ (D.search 64).support ∧ Can O.rel ((𝒜 (v.a, l)).serve (h v.a v.x) start) (v.out, v.state) :=
  e.imp fun _ e => ⟨e.1, Wit.unlog e.2⟩
/-- The program whose chance odds is. -/
def watch (h : Host D) (𝒜 : (Rho × Mat) × List ρ.Samples → Lead D α) (E : View ρ α → Code D Prop) : Code D Prop := do
  let a ← sample (unif (Rho × Mat))
  (← sample (D.search 64)).elim (pure False) fun (x, checks) => do
    let (o, s, log) ← (𝒜 (a, checks)).serve (logged (h a x)) (start, [])
    E ⟨a, x, o, s, log⟩
theorem odds_eq : odds D h 𝒜 E = Pr (onH (watch h 𝒜 E)) := rfl
theorem can_watch {O : Ora D} {b} : Can O.rel (watch h 𝒜 E) b ↔
    (none ∈ (D.search 64).support ∧ b = False) ∨ ∃ v, Ends O h 𝒜 v ∧ Can O.rel (E v) b := by
  simp only [watch, can_bind, can_sample]
  constructor
  · rintro ⟨a, -, _ | ⟨x, l⟩, m, c⟩
    · exact .inl ⟨m, c⟩
    · obtain ⟨⟨o, s, log⟩, c, c'⟩ := can_bind.1 c
      exact .inr ⟨⟨a, x, o, s, log⟩, ⟨l, m, c⟩, c'⟩
  · rintro (⟨m, c⟩ | ⟨v, ⟨l, m, c⟩, c'⟩)
    · exact ⟨0, by simp, none, m, c⟩
    · exact ⟨v.a, by simp, some (v.x, l), m, can_bind.2 ⟨_, c, c'⟩⟩
theorem odds_one (hn : none ∉ (D.search 64).support) (k : ∀ O : Ora D, O.Fits → ∀ v, Ends O h 𝒜 v → ∀ b, Can O.rel (E v) b → b) :
    odds D h 𝒜 E = 1 := pr_one fun O f b c => (can_watch.1 c).elim (fun c => absurd c.1 hn) fun ⟨v, e, c⟩ => k O f v e b c
theorem odds_zero (k : ∀ O : Ora D, O.Fits → ∀ v, Ends O h 𝒜 v → ¬ Can O.rel (E v) True) : odds D h 𝒜 E = 0 :=
  pr_zero fun O f c => (can_watch.1 c).elim (fun c => by simpa using c.2) fun ⟨v, e, c⟩ => k O f v e c
theorem odds_pos {H C f} (hC : ∀ c : Cell ρ, C c ∈ (c.law D).support) {v} (e : Ends (.of H C f) h 𝒜 v)
    (c : Can (Ora.of H C f).rel (E v) True) : 0 < odds D h 𝒜 E := pr_pos hC (can_watch.2 (.inr ⟨v, e, c⟩))

/-! ## The search for a piece -/
theorem mem_search {n x l} (m : some (x, l) ∈ (D.search n).support) : some x ∈ D.piece.support := by
  induction n generalizing l with
  | zero => simp [Draws.search, pure] at m
  | succ n ih =>
    obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    obtain ⟨_ | y, k, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    · simp [pure] at m
    simp only [Option.elim] at m
    split_ifs at m
    · cases (PMF.mem_support_pure_iff _ _).1 m; exact k
    · obtain ⟨_ | r, m', e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      · cases e
      · cases e; exact ih m'
theorem search_mem {n x s} (k : some x ∈ D.piece.support) (m : s ∈ D.samples.support) (c : ρ.check x s) :
    some (x, [s]) ∈ (D.search (n + 1)).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨s, m, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, k, by simp [c, pure]⟩⟩
theorem none_notMem_search (h : ∀ o ∈ D.piece.support, ∃ x ∈ o, ∀ s, ρ.check x s) {n} : none ∉ (D.search (n + 1)).support := fun m => by
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨o, k, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨x, rfl, c⟩ := h o k
  simp [c s, pure] at m

theorem tied : Tied := fun ρ D i w 𝒜 => by
  rw [odds_eq, chance, watch, play]
  congr 3; funext a; congr 1; funext o
  rcases o with _ | ⟨x, l⟩
  · rfl
  have := serve_abs (abs := Prod.fst) (h := logged (answer D i a x)) (h' := answer D i a x) (fun m u => by simp [logged]) (𝒜 (a, l)) (start, [])
  simp only [Option.elim, ← this, bind_map_left]
  rfl
end RimeCapped.Levers.Wit
