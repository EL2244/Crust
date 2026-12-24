import RimeCapped.Levers.Witness.Steps
/-! # Rounds of an honest run: all parties are read alike -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
variable {ρ : Row} {α β : Type} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Fin ρ.T → Pair} {y : Pair}
  {S S' : Fin ρ.T → State ρ}

variable (O i a y) in
/-- The caller's code p can give v and take the states of all parties from S to S'. The game holds the state of i, whose piece is y. -/
def Crewed (p : Crew D α) (S : Fin ρ.T → State ρ) (v : α) (S' : Fin ρ.T → State ρ) : Prop :=
  ∃ s s', Can O.rel ((p s).serve (answer D i a y) (S i)) ((v, s'), S' i) ∧ ∀ l ≠ i, s l = S l ∧ s' l = S' l
theorem Crewed.pure {b v : α} (c : Crewed O i a y (pure b) S v S') : v = b ∧ S' = S := by
  obtain ⟨s, s', c, e⟩ := c
  obtain ⟨⟨rfl, rfl⟩, e'⟩ : (v = b ∧ s' = s) ∧ S' i = S i := by simpa using (show ((v, s'), S' i) = ((b, s), S i) from c)
  exact ⟨rfl, funext fun l => if h : l = i then h ▸ e' else (e l h).2.symm.trans (e l h).1⟩
theorem Crewed.bind {p : Crew D α} {f : α → Crew D β} {v} (c : Crewed O i a y (p >>= f) S v S') :
    ∃ b T, Crewed O i a y p S b T ∧ Crewed O i a y (f b) T v S' := by
  obtain ⟨s, s', c, e⟩ := c
  obtain ⟨⟨⟨b, t⟩, u⟩, c, c'⟩ := can_bind.1 (serve_seq (answer D i a y) (p s) (fun r => f r.1 r.2) (S i) ▸ c)
  exact ⟨b, update t i u, ⟨s, t, by rwa [update_self], fun l h => ⟨(e l h).1, (update_of_ne h ..).symm⟩⟩,
    t, s', by rwa [update_self], fun l h => ⟨(update_of_ne h ..).symm, (e l h).2⟩⟩
theorem Crewed.lift {p : Lead D α} {b v} (k : Reads (passing_answer (O := O) i a y) p b) (c : Crewed O i a y (liftM p) S v S') :
    v = b ∧ S' = S := by
  obtain ⟨s, s', c, e⟩ := c
  obtain ⟨u, c, c'⟩ := can_bind.1 (serve_seq (answer D i a y) p (fun r => Pure.pure (r, s)) (S i) ▸ c)
  obtain ⟨rfl, e'⟩ := k.eq _ _ c
  exact Crewed.pure (b := u.1) ⟨s, s', e' ▸ c', e⟩
theorem Crewed.send {m : Move ρ} {l v} (c : Crewed O i a y (fun s => if l = i then (·, s) <$> call m else
    (fun r => (r.1, update s l r.2)) <$> byCode D (answer D l a (x l) m (s l))) S v S') :
    Can O.free.rel (answer D l a (update x i y l) m (S l)) (v, S' l) ∧ ∀ k ≠ l, S' k = S k := by
  obtain ⟨s, s', c, e⟩ := c
  split_ifs at c with h
  · subst h
    simp only [serve_map, serve_call, can_map, Prod.mk.injEq] at c
    obtain ⟨u, c, ⟨rfl, rfl⟩, e'⟩ := c
    rw [update_self, e']
    exact ⟨free_of c, fun k h => (e k h).2.symm.trans (e k h).1⟩
  · simp only [serve_map, can_map, Prod.mk.injEq] at c
    obtain ⟨u, c, ⟨rfl, rfl⟩, e'⟩ := c
    obtain ⟨c, e''⟩ := (passing_answer i a y).byCode c
    rw [update_of_ne h, ← (e l h).1, ← (e l h).2, update_self]
    refine ⟨c, fun k hk => if h' : k = i then h' ▸ e'.trans e''.symm else ?_⟩
    rw [← (e k h').2, update_of_ne hk, (e k h').1]
theorem Crewed.round {m : Move ρ} {v} (c : Crewed O i a y (round D i a x m) S v S') :
    ∀ l, Can O.free.rel (answer D l a (update x i y l) m (S l)) (v l, S' l) := by
  suffices h : ∀ n (e : Fin n → Fin ρ.T), Injective e → ∀ S v, Crewed O i a y (each n fun k s => if e k = i then (·, s) <$> call m else
      (fun r => (r.1, update s (e k) r.2)) <$> byCode D (answer D (e k) a (x (e k)) m (s (e k)))) S v S' →
      (∀ k, Can O.free.rel (answer D (e k) a (update x i y (e k)) m (S (e k))) (v k, S' (e k))) ∧ ∀ l, (∀ k, l ≠ e k) → S' l = S l from
    (h _ id injective_id S v c).1
  intro n e inj S v c
  induction n generalizing S with
  | zero => exact ⟨fun k => k.elim0, fun l _ => congrFun c.pure.2 l⟩
  | succ n ih =>
    obtain ⟨b, T, c₁, c⟩ := c.bind
    obtain ⟨w, T', c₂, c⟩ := c.bind
    obtain ⟨rfl, rfl⟩ := c.pure
    have ne (k : Fin n) : e k.succ ≠ e 0 := inj.ne (Fin.succ_ne_zero k)
    obtain ⟨p₁, f₁⟩ := c₁.send
    obtain ⟨p₂, f₂⟩ := ih (fun k => e k.succ) (inj.comp (Fin.succ_injective n)) T w c₂
    refine ⟨Fin.cases ?_ fun k => f₁ _ (ne k) ▸ p₂ k, fun l h => (f₂ l fun k => h _).trans (f₁ l (h 0))⟩
    rw [f₂ _ fun k => (ne k).symm]; exact p₁

/-! ## Steps that may fail -/
theorem Crewed.obind {p : OptionT (Crew D) α} {f : α → OptionT (Crew D) β} {o} (c : Crewed O i a y (p >>= f).run S o S') :
    (Crewed O i a y p.run S none S' ∧ o = none) ∨ ∃ b T, Crewed O i a y p.run S (some b) T ∧ Crewed O i a y (f b).run T o S' := by
  rw [OptionT.run_bind] at c
  obtain ⟨_ | b, T, c, c'⟩ := Crewed.bind (p := p.run) c
  · obtain ⟨rfl, rfl⟩ := c'.pure; exact .inl ⟨c, rfl⟩
  · exact .inr ⟨b, T, c, c'⟩
theorem Crewed.nbind {b : Option α} {f : α → OptionT (Crew D) β} {o} (c : Crewed O i a y (need b >>= f).run S o S') :
    (b = none ∧ o = none ∧ S' = S) ∨ ∃ v, b = some v ∧ Crewed O i a y (f v).run S o S' := by
  rcases c.obind with ⟨c, e⟩ | ⟨v, T, c, c'⟩
  · exact .inl ⟨c.pure.1.symm, e, c.pure.2⟩
  · exact .inr ⟨v, c.pure.1.symm, c.pure.2 ▸ c'⟩
theorem Crewed.lbind {p : Crew D α} {f : α → OptionT (Crew D) β} {o} (c : Crewed O i a y (liftM p >>= f).run S o S') :
    ∃ b T, Crewed O i a y p S b T ∧ Crewed O i a y (f b).run T o S' := by
  rcases c.obind with ⟨d, -⟩ | ⟨v, T, d, c'⟩ <;> obtain ⟨u, T', d', e⟩ := Crewed.bind (p := p) (f := fun a => Pure.pure (some a)) d
  · cases e.pure.1
  · obtain ⟨⟨⟩, rfl⟩ := e.pure; exact ⟨_, _, d', c'⟩
theorem Crewed.read {p : Lead D α} {b} {f : α → OptionT (Crew D) β} {o} (k : Reads (passing_answer (O := O) i a y) p b)
    (c : Crewed O i a y (liftM p >>= f).run S o S') : Crewed O i a y (f b).run S o S' := by
  obtain ⟨u, T, d, c'⟩ := Crewed.lbind (p := liftM p) c
  obtain ⟨rfl, rfl⟩ := d.lift k
  exact c'
/-- A round whose replies must all come. -/
theorem Crewed.all [Inhabited α] {p : Crew D (Fin ρ.T → Option α)} {f : (Fin ρ.T → α) → OptionT (Crew D) β} {o}
    (c : Crewed O i a y ((liftM p >>= fun v => need (every v)) >>= f).run S o S') : ∃ v T, Crewed O i a y p S v T ∧
      (((∃ l, v l = none) ∧ o = none ∧ S' = T) ∨ ∃ w, (∀ l, v l = some (w l)) ∧ Crewed O i a y (f w).run T o S') := by
  rw [bind_assoc] at c
  obtain ⟨v, T, d, c'⟩ := c.lbind
  exact ⟨v, _, d, (Crewed.nbind c').imp (fun h => ⟨every_eq_none.1 h.1, h.2⟩) fun ⟨w, e, h⟩ => ⟨w, congrFun (every_eq_some.1 e), h⟩⟩

/-- The state of each party when the session begins. -/
abbrev keyed (t : Vec 6 Fq) (gid : Dig) : State ρ := ⟨some t, some gid, [], .empty, [], []⟩
theorem serve_draws {σ : Type} (h : (m : Move ρ) → σ → Code D (m.Reply D × σ)) (n) (g : α → β) (l : PMF α) (s : σ) :
    (each n fun _ => g <$> sample l : Lead D _).serve h s = (·, s) <$> each n fun _ => g <$> sample l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, serve_seq, serve_sample, ih, bind_map_left, map_bind, serve_pure, map_pure]
/-- A run of crew is a session on pieces that the search can give, or 0 where it fails. -/
theorem can_crew {ω gid F msg} {inp : (Rho × Mat) × List ρ.Samples} {r} : Can O.rel ((crew D i ω gid F msg inp).serve (answer D i inp.1 y) start) r ↔
    ∃ x, (∀ l, ∃ k ∈ (D.search 64).support, x l = k.elim 0 (·.1)) ∧ let t := ∑ l, image inp.1.2 (whole (update x i y l))
      ∃ u, Can O.rel (((session D i ω inp.1 x t gid F msg).run fun _ => keyed t gid).serve (answer D i inp.1 y) (keyed t gid)) u ∧
        r = ((u.1.1.getD nothing, u.1.2), u.2) := by
  have e (x : Fin ρ.T → Pair) : ∑ l, image inp.1.2 (whole (update x i y l)) =
      image inp.1.2 (whole y) + ∑ l ∈ univ.erase i, image inp.1.2 (whole (x l)) := by
    rw [← add_sum_erase _ _ (mem_univ i), update_self, sum_congr rfl fun l h => by rw [update_of_ne (ne_of_mem_erase h)]]
  simp only [crew, serve_seq, serve_draws, bind_map_left, serve_call, serve_map, answer, pure_bind, e]
  simp only [can_bind, can_map, can_each, can_sample]
  rfl
theorem crewed_of {p : Crew D α} {s : State ρ} {u} (c : Can O.rel ((p fun _ => s).serve (answer D i a y) s) u) :
    Crewed O i a y p (fun _ => s) u.1.1 (update u.1.2 i u.2) :=
  ⟨_, u.1.2, by rwa [update_self], fun _ h => ⟨rfl, (update_of_ne h ..).symm⟩⟩
end RimeCapped.Levers.Wit
