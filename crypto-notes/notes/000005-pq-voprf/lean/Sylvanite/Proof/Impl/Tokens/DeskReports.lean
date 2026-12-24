import Sylvanite.Proof.Impl.Tokens.DeskKindsBase
/-! With `simulation`, a refill that reports tokens has added them, and it posts once. Late objects only fail. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate Impl.Tok.Cl Tok.Ind Sylvanite.Ind

section
variable {Q : Type} {R : Q → Type} {α β : Type} {c : Comp Q R α}
theorem Yields.of_bind {f : α → Comp Q R β} {b} (y : Yields (c >>= f) b) : ∃ a, Yields c a ∧ Yields (f a) b := by
  induction c with
  | pure a => exact ⟨a, .pure a, y⟩
  | query q g ih => cases y with | query r y => obtain ⟨a, u, v⟩ := ih r y; exact ⟨a, .query r u, v⟩
  | sample p g ih => cases y with | sample r y => obtain ⟨a, u, v⟩ := ih r y; exact ⟨a, .sample r u, v⟩
theorem Yields.of_pure {a b : α} (y : Yields (Pure.pure a : Comp Q R α) b) : b = a := by cases y; rfl
theorem Yields.of_map {f : α → β} {b} (y : Yields (f <$> c) b) : ∃ a, Yields c a ∧ b = f a :=
  let ⟨a, u, v⟩ := Yields.of_bind (f := fun a => .pure (f a)) y; ⟨a, u, v.of_pure⟩
end

variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak Dev : Type} {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ} {k : Kind}
  {ok : accept.Config → Prop} {code : U8} {one : Dev} {short : Bytes → Comp Q R (Option Bytes)}

theorem blinds_result {c p e broken n i rs z σ o} (y : Yields (blinds (M := M) (Leak := Leak) (Dev := Dev) k c p e broken n i rs z σ) o) :
    o.2.1.result = z.result := by
  induction n generalizing i rs z σ with
  | zero => rw [y.of_pure]
  | succ n ih =>
    simp only [blinds] at y
    split at y
    · rw [y.of_pure]
    obtain ⟨r, -, y⟩ := y.of_bind
    split at y
    · rw [y.of_pure]
    · exact (ih y :)

/-- A number of tokens comes from the note, and the note from adding. -/
def Noted (z : Note) (added : Prop) (o : Move) : Prop :=
  ∀ n, n ≠ 0 → (o.1 = .count n → z.result = .count n) ∧ (o.2.2.1.result = .count n → z.result = .count n ∨ added)

theorem refill_result {c cell began u x b z σ ph o} (y : Yields (refill (M := M) (Leak := Leak) (Dev := Dev) k short c cell began u x b z σ ph) o) :
    Noted z (ph = .add ∧ x.fault = none ∧ b = true) o := by
  cases ph <;> simp only [refill] at y
  case fetch =>
    split at y
    · rw [y.of_pure]; simp [Noted, ending]
    obtain ⟨r, -, y⟩ := y.of_bind
    split at y
    · rw [y.of_pure]; simp [Noted, ending]
    obtain ⟨r, -, y⟩ := y.of_bind
    rw [y.of_pure]; split <;> simp [Noted, ending]
  case raise =>
    iterate 3 (split at y; · rw [y.of_pure]; simp [Noted, ending, refunding])
    obtain ⟨⟨r, z', σ'⟩, v, rfl⟩ := y.of_map
    have := blinds_result v
    dsimp only at this ⊢
    (repeat' split) <;> simp [Noted, ending, this]
  case post =>
    split at y
    · rw [y.of_pure]; simp [Noted, refunding]
    obtain ⟨r, -, rfl⟩ := y.of_map
    split <;> simp [Noted, ending]
  case mark => split at y <;> rw [y.of_pure] <;> (try split) <;> simp [Noted, ending]
  all_goals
    rw [y.of_pure]
    (repeat' split) <;> simp_all [Noted, ending, refunding]

theorem ideal_result {q s σ a s' σ'} (y : Yields (ideal F l D P k (simulation l D P k ok code one short M Leak) q (s, σ)) (a, s', σ')) :
    (∀ h n, n ≠ 0 → (σ'.2 h).result = .count n → (σ.2 h).result = .count n ∨ ∃ j, Writes P s q h j ∧ j.phase = .add) ∧
    ∀ h x, q = .go h x → ∀ n, n ≠ 0 → a ≍ some (Out.count n) → (σ.2 h).result = .count n := by
  cases q
  case go h x =>
    suffices z : (∀ g n, n ≠ 0 → (σ'.2 g).result = .count n → (σ.2 g).result = .count n ∨ ∃ j, Writes P s (.go h x) g j ∧ j.phase = .add) ∧
        ∀ n, n ≠ 0 → a = some (Out.count n) → (σ.2 h).result = .count n by
      exact ⟨z.1, by rintro _ _ ⟨⟩ n b c; exact z.2 n b (eq_of_heq c)⟩
    have easy {o : Option Out} {u} (y : Yields (pure (o, u, σ) : M.Adv (Core Dev) (Core.Ans Leak) (Option Out × Ideal Λ × (simulation l D P k ok code one short M Leak).σ)) (a, s', σ'))
        (v : ∀ n, n ≠ 0 → o ≠ some (.count n)) :
        (∀ g n, n ≠ 0 → (σ'.2 g).result = .count n → (σ.2 g).result = .count n ∨ ∃ j, Writes P s (.go h x) g j ∧ j.phase = .add) ∧
        ∀ n, n ≠ 0 → a = some (Out.count n) → (σ.2 h).result = .count n := by
      cases y.of_pure; exact ⟨fun _ _ _ => .inl, fun n b c => (v n b c).elim⟩
    rcases e : s.jobs h with _ | j
    · simp only [ideal, e, Option.bind_none] at y; exact easy y (by simp)
    rcases f : s.clients j.owner with _ | c
    · simp only [ideal, e, f, Option.bind_some, Option.map_none] at y; exact easy y (by simp)
    simp only [ideal, e, f, Option.bind_some, Option.map_some] at y
    by_cases n₁ : j.phase = .idle ∨ 300 < x.jitter ∨ j.phase = .list ∧ ¬ F.Admits s.now x
    · rw [if_pos n₁] at y; exact easy y (by simp)
    rw [if_neg n₁] at y
    by_cases n₂ : j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + x.jitter
    · rw [if_pos n₂] at y; exact easy y (by simp)
    rw [if_neg n₂] at y
    by_cases g : (x.fault = none ∨ j.phase = .list) ∧ j.phase.wants (bit P c.2 j s.now.1 x.jitter) = true
    all_goals
      simp only [g, if_true, if_false, and_self] at y
      split at y
      case h_6 =>
        obtain ⟨_, y₁, ⟨⟩⟩ := y.of_map
        obtain ⟨o, y₂, rfl⟩ := y₁.of_map
        have r := refill_result y₂
        refine ⟨fun u n b v => ?_, fun n b v => (r n b).1 (Option.some.inj v)⟩
        by_cases w : u = h
        · subst w
          simp only [update_self] at v
          exact ((r n b).2 v).imp_right fun t => ⟨j, ⟨x, c, rfl, e, f, not_lt.1 fun z => n₁ (.inr (.inl z)), not_lt.1 n₂,
            by simp [t.2.1], fun _ => t.2.2⟩, t.1⟩
        · simp only [update_of_ne w] at v; exact .inl v
      all_goals first
        | exact easy y (by simp; try omega)
        | (obtain ⟨_, y₁, ⟨⟩⟩ := y.of_map; obtain ⟨_, -, rfl⟩ := y₁.of_map; exact ⟨fun _ _ _ => .inl, by simp⟩)
  all_goals refine ⟨fun h n _ => ?_, nofun⟩
  all_goals
    have := y.of_pure
    simp only [simulation] at this
    (repeat' split at this) <;> cases this <;> exact .inl

theorem reports : Reports F l D P k (simulation l D P k ok code one short M Leak) := by
  intro s r h x n s' y b
  have : ∀ n, n ≠ 0 → (s.2.2 h).result = .count n → Added F l D P k _ h s := by
    clear y
    induction r with
    | refl => nofun
    | @tail u v r m ih =>
      obtain ⟨q, a, m⟩ := m
      intro n b e
      rcases (ideal_result m).1 h n b e with e | ⟨j, w, p⟩
      · obtain ⟨s₀, q₀, j, s₁, a₁, a₂, a₃, a₄, a₅⟩ := ih n b e
        exact ⟨s₀, q₀, j, s₁, a₁, a₂, a₃, a₄, a₅.tail ⟨q, a, m⟩⟩
      · exact ⟨u, q, j, v, r, w, p, ⟨a, m⟩, .refl⟩
  exact this n b ((ideal_result y).2 h x rfl n b .rfl)

theorem expires {G RG} {Y : Simulation M G RG} : Expires F l D P k Y := by
  rintro ⟨s, σ⟩ h x a s' j e old y
  replace e : s.jobs h = some j := e
  rcases f : s.clients j.owner with _ | c
  · simp only [ideal, e, f, Option.bind_some, Option.map_none] at y; cases y.of_pure; exact .inl ⟨rfl, rfl⟩
  simp only [ideal, e, f, Option.bind_some, Option.map_some] at y
  split at y
  · cases y.of_pure; exact .inl ⟨rfl, rfl⟩
  rw [if_pos (by dsimp only at old; split <;> omega)] at y
  cases y.of_pure; exact .inr ⟨rfl, rfl⟩

/-- The note holds an end, and a request comes from `raise`. -/
def Ended (ph : Phase) (o : Move) : Prop :=
  o.2.2.1.result.ends ∧ ∀ u f b n t, o.1 = .post u f b n t → ph = .raise ∧ o.2.1 = .post

theorem refill_ended {c cell began u x b z σ ph o} (hz : z.result.ends)
    (y : Yields (refill (M := M) (Leak := Leak) (Dev := Dev) k short c cell began u x b z σ ph) o) : Ended ph o := by
  have np : ∀ u f b n t, z.result ≠ .post u f b n t := fun _ _ _ _ _ e => by simp [e, Out.ends] at hz
  cases ph <;> simp only [refill] at y
  case fetch =>
    split at y
    · rw [y.of_pure]; simp [Ended, ending, Out.ends]
    obtain ⟨r, -, y⟩ := y.of_bind
    split at y
    · rw [y.of_pure]; simp [Ended, ending, Out.ends]
    obtain ⟨r, -, y⟩ := y.of_bind
    rw [y.of_pure]; split <;> first | exact ⟨hz, nofun⟩ | exact ⟨rfl, nofun⟩
  case raise =>
    iterate 3 (split at y; · rw [y.of_pure]; first | exact ⟨hz, nofun⟩ | exact ⟨rfl, nofun⟩)
    obtain ⟨⟨r, z', σ'⟩, v, rfl⟩ := y.of_map
    have := blinds_result v
    dsimp only at this ⊢
    (repeat' split) <;> first | exact ⟨rfl, nofun⟩ | exact ⟨this ▸ hz, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  case post =>
    split at y
    · rw [y.of_pure]; exact ⟨rfl, nofun⟩
    obtain ⟨r, -, rfl⟩ := y.of_map
    split <;> first | exact ⟨hz, nofun⟩ | exact ⟨rfl, nofun⟩
  case mark => split at y <;> rw [y.of_pure] <;> (try split) <;> first | exact ⟨hz, nofun⟩ | exact ⟨rfl, nofun⟩
  all_goals
    rw [y.of_pure]
    (repeat' split) <;> first | exact ⟨hz, fun _ _ _ _ _ e => (np _ _ _ _ _ e).elim⟩ | exact ⟨hz, nofun⟩ | exact ⟨rfl, nofun⟩

theorem ideal_ended {q s σ a s' σ'} (hz : ∀ g, (σ.2 g).result.ends)
    (y : Yields (ideal F l D P k (simulation l D P k ok code one short M Leak) q (s, σ)) (a, s', σ')) :
    (∀ g, (σ'.2 g).result.ends) ∧ ∀ h x, q = .go h x → ∀ u f b n t, a ≍ some (Out.post u f b n t) →
      (∃ j ∈ s.jobs h, j.phase = .raise) ∧ ∃ j ∈ s'.jobs h, j.phase = .post := by
  cases q
  case go h x =>
    suffices z : (∀ g, (σ'.2 g).result.ends) ∧ ∀ u f b n t, a = some (Out.post u f b n t) →
        (∃ j ∈ s.jobs h, j.phase = .raise) ∧ ∃ j ∈ s'.jobs h, j.phase = .post by
      exact ⟨z.1, by rintro _ _ ⟨⟩ u f b n t c; exact z.2 u f b n t (eq_of_heq c)⟩
    have easy {o : Option Out} {v} (y : Yields (pure (o, v, σ) : M.Adv (Core Dev) (Core.Ans Leak) (Option Out × Ideal Λ × (simulation l D P k ok code one short M Leak).σ)) (a, s', σ'))
        (w : ∀ u f b n t, o ≠ some (.post u f b n t)) : (∀ g, (σ'.2 g).result.ends) ∧ ∀ u f b n t, a = some (Out.post u f b n t) →
        (∃ j ∈ s.jobs h, j.phase = .raise) ∧ ∃ j ∈ s'.jobs h, j.phase = .post := by
      cases y.of_pure; exact ⟨hz, fun u f b n t c => (w u f b n t c).elim⟩
    rcases e : s.jobs h with _ | j
    · simp only [ideal, e, Option.bind_none] at y; exact e ▸ easy y (by simp)
    rw [← e]
    rcases f : s.clients j.owner with _ | c
    · simp only [ideal, e, f, Option.bind_some, Option.map_none] at y; exact easy y (by simp)
    simp only [ideal, e, f, Option.bind_some, Option.map_some] at y
    by_cases n₁ : j.phase = .idle ∨ 300 < x.jitter ∨ j.phase = .list ∧ ¬ F.Admits s.now x
    · rw [if_pos n₁] at y; exact easy y (by simp)
    rw [if_neg n₁] at y
    by_cases n₂ : j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + x.jitter
    · rw [if_pos n₂] at y; exact easy y (by simp)
    rw [if_neg n₂] at y
    by_cases g : (x.fault = none ∨ j.phase = .list) ∧ j.phase.wants (bit P c.2 j s.now.1 x.jitter) = true
    all_goals
      simp only [g, if_true, if_false, and_self] at y
      split at y
      case h_6 =>
        obtain ⟨_, y₁, ⟨⟩⟩ := y.of_map
        obtain ⟨o, y₂, rfl⟩ := y₁.of_map
        have r := refill_ended (hz h) y₂
        refine ⟨fun u => ?_, fun u f' b n t v => ?_⟩
        · by_cases w : u = h
          · subst w; simpa only [update_self] using r.1
          · simpa only [update_of_ne w] using hz u
        obtain ⟨p, p'⟩ := r.2 u f' b n t (Option.some.inj v)
        replace p : j.phase = .raise := p
        refine ⟨⟨j, e, p⟩, ?_⟩
        have nx (z : Prop) : Phase.Next .raise .post z := .inr ⟨by decide, nofun, by rintro (⟨z, -⟩ | z | z) <;> exact absurd z (by decide)⟩
        simp [p, p', nx, Ideal.effect]
      all_goals first
        | exact easy y (by simp)
        | (obtain ⟨_, y₁, ⟨⟩⟩ := y.of_map; obtain ⟨_, -, rfl⟩ := y₁.of_map; exact ⟨hz, by simp⟩)
  all_goals refine ⟨?_, nofun⟩
  all_goals
    have := y.of_pure
    simp only [simulation] at this
    (repeat' split at this) <;> cases this <;> exact hz

theorem posts : Posts F l D P k (simulation l D P k ok code one short M Leak) := by
  intro s r h u f b n t s'
  have : ∀ g, (s.2.2 g).result.ends := by
    induction r with
    | refl => exact fun _ => rfl
    | tail _ m ih => obtain ⟨q, a, m⟩ := m; exact (ideal_ended ih m).1
  refine ⟨fun x y => (ideal_ended this y).2 h x rfl u f b n t .rfl, fun x i y => ?_⟩
  have := congrArg Prod.fst y.of_pure
  dsimp only at this
  (repeat' split at this) <;> try cases this
  simp only [Job.start, Option.some.injEq] at this
  (repeat' split at this) <;> cases this

end Sylvanite.Tok.Desk
