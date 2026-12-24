import RimeCapped.Witness.Claims
import Common.Tools.OracleTable
import Common.Tools.Prog
import RimeCapped.Proof.Basics
/-! # The results that a program can give on given answers of its oracles -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {Z Z' α β σ : Type} {V : Z → Type} {V' : Z' → Type} {n : ℕ}

/-- The program can give the result a if each call z gets an answer v with G z v. -/
def Can (G : (z : Z) → V z → Prop) : Prog Z V α → α → Prop
  | .ret b, a => a = b
  | .draw p k, a => ∃ v ∈ p.support, Can G (k v) a
  | .ask z k, a => ∃ v, G z v ∧ Can G (k v) a
section
variable {G G' : (z : Z) → V z → Prop}
@[simp] theorem can_pure {a b : α} : Can G (pure b) a ↔ a = b := Iff.rfl
@[simp] theorem can_bind {p : Prog Z V α} {f : α → Prog Z V β} {b : β} : Can G (p >>= f) b ↔ ∃ a, Can G p a ∧ Can G (f a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | draw l k ih =>
    exact ⟨fun ⟨v, m, h⟩ => let ⟨a, h⟩ := (ih v).1 h; ⟨a, ⟨v, m, h.1⟩, h.2⟩, fun ⟨a, ⟨v, m, h⟩, h'⟩ => ⟨v, m, (ih v).2 ⟨a, h, h'⟩⟩⟩
  | ask z k ih =>
    exact ⟨fun ⟨v, m, h⟩ => let ⟨a, h⟩ := (ih v).1 h; ⟨a, ⟨v, m, h.1⟩, h.2⟩, fun ⟨a, ⟨v, m, h⟩, h'⟩ => ⟨v, m, (ih v).2 ⟨a, h, h'⟩⟩⟩
@[simp] theorem can_map {p : Prog Z V α} {f : α → β} {b : β} : Can G (f <$> p) b ↔ ∃ a, Can G p a ∧ b = f a :=
  can_bind (f := fun a => pure (f a))
@[simp] theorem can_sample {l : PMF α} {a : α} : Can G (sample l) a ↔ a ∈ l.support :=
  ⟨fun ⟨_, m, e⟩ => by cases e; exact m, fun m => ⟨a, m, rfl⟩⟩
@[simp] theorem can_call {z : Z} {v : V z} : Can G (call z) v ↔ G z v := ⟨fun ⟨_, m, e⟩ => by cases e; exact m, fun m => ⟨v, m, rfl⟩⟩
@[simp] theorem can_each {f : Fin n → Prog Z V α} {v : Fin n → α} : Can G (each n f) v ↔ ∀ i, Can G (f i) (v i) := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    simp only [each, can_bind, can_pure, ih, Fin.forall_fin_succ]
    exact ⟨fun ⟨_, h, _, h', e⟩ => by subst e; exact ⟨h, h'⟩, fun h => ⟨_, h.1, _, h.2, (Fin.cons_self_tail v).symm⟩⟩
theorem Can.mono {p : Prog Z V α} {a : α} (h : Can G p a) (i : ∀ z v, G z v → G' z v) : Can G' p a := by
  induction p with
  | ret b => exact h
  | draw l k ih => exact h.imp fun v h => ⟨h.1, ih v h.2⟩
  | ask z k ih => exact h.imp fun v h => ⟨i _ _ h.1, ih v h.2⟩
theorem can_exists (hG : ∀ z, ∃ v, G z v) (p : Prog Z V α) : ∃ a, Can G p a := by
  induction p with
  | ret b => exact ⟨b, rfl⟩
  | draw l k ih => obtain ⟨v, m⟩ := l.support_nonempty; exact (ih v).imp fun a h => ⟨v, m, h⟩
  | ask z k ih => obtain ⟨v, m⟩ := hG z; exact (ih v).imp fun a h => ⟨v, m, h⟩
theorem can_via {G' : (z : Z') → V' z → Prop} {h : (z : Z) → Prog Z' V' (V z)} {p : Prog Z V α} {a : α} :
    Can G' (p.via h) a ↔ Can (fun z v => Can G' (h z) v) p a := by
  induction p with
  | ret b => rfl
  | draw l k ih => exact exists_congr fun v => and_congr_right fun _ => ih v
  | ask z k ih => exact can_bind.trans (exists_congr fun v => and_congr_right fun _ => ih v)

/-! ## Steps that may fail -/
@[simp] theorem can_need {o o' : Option α} : Can G (need (M := Prog Z V) o).run o' ↔ o' = o := Iff.rfl
@[simp] theorem can_test {p : Prop} {o : Option Unit} : Can G (test (M := Prog Z V) p).run o ↔ o = if p then some () else none := Iff.rfl
@[simp] theorem can_opure {a : α} {o : Option α} : Can G (pure a : OptionT (Prog Z V) α).run o ↔ o = some a := Iff.rfl
@[simp] theorem can_fail {o : Option α} : Can G (failure : OptionT (Prog Z V) α).run o ↔ o = none := Iff.rfl
@[simp] theorem can_lift {p : Prog Z V α} {o : Option α} : Can G (liftM p : OptionT (Prog Z V) α).run o ↔ ∃ a, Can G p a ∧ o = some a :=
  can_bind (f := fun a => pure (some a))
theorem can_obind {p : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} {o : Option β} :
    Can G (p >>= f).run o ↔ (Can G p.run none ∧ o = none) ∨ ∃ a, Can G p.run (some a) ∧ Can G (f a).run o := by
  refine can_bind.trans ⟨fun ⟨x, h, h'⟩ => ?_, fun h => h.elim (fun h => ⟨none, h.1, h.2⟩) fun ⟨a, h⟩ => ⟨some a, h⟩⟩
  cases x
  exacts [.inl ⟨h, h'⟩, .inr ⟨_, h, h'⟩]
theorem can_lbind {p : Prog Z V α} {f : α → OptionT (Prog Z V) β} {o : Option β} :
    Can G (liftM p >>= f).run o ↔ ∃ a, Can G p a ∧ Can G (f a).run o := by simp [can_obind]
end

/-- The program surely gives v. -/
structure Is (G : (z : Z) → V z → Prop) (p : Prog Z V α) (v : α) : Prop where eq : ∀ a, Can G p a → a = v
namespace Is
variable {G : (z : Z) → V z → Prop}
theorem pure (a : α) : Is G (pure a) a := ⟨fun _ h => h⟩
theorem bind {p : Prog Z V α} {f : α → Prog Z V β} {a b} (h : Is G p a) (h' : Is G (f a) b) : Is G (p >>= f) b :=
  ⟨fun _ c => let ⟨_, c, c'⟩ := can_bind.1 c; h'.eq _ (h.eq _ c ▸ c')⟩
theorem map {p : Prog Z V α} {a} (h : Is G p a) (f : α → β) : Is G (f <$> p) (f a) := h.bind (f := fun a => Pure.pure (f a)) (pure _)
theorem each {f : Fin n → Prog Z V α} {v} (h : ∀ i, Is G (f i) (v i)) : Is G (each n f) v :=
  ⟨fun _ c => funext fun i => (h i).eq _ (can_each.1 c i)⟩
theorem congr {p : Prog Z V α} {a b} (h : Is G p a) (e : a = b) : Is G p b := e ▸ h
theorem need (o : Option α) : Is G (need (M := Prog Z V) o).run o := pure o
theorem test (p : Prop) [Decidable p] : Is G (test (M := Prog Z V) p).run (if p then some () else none) := (pure _).congr (by congr)
theorem opure (a : α) : Is G (Pure.pure a : OptionT (Prog Z V) α).run (some a) := pure _
theorem lift {p : Prog Z V α} {a} (h : Is G p a) : Is G (liftM p : OptionT (Prog Z V) α).run (some a) :=
  h.bind (f := fun a => Pure.pure (some a)) (pure _)
theorem obind {p : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} {o} {u : α → Option β} (h : Is G p.run o)
    (h' : ∀ a, o = some a → Is G (f a).run (u a)) : Is G (p >>= f).run (o.bind u) := ⟨fun b c => by
  rcases can_obind.1 c with ⟨d, rfl⟩ | ⟨a, d, d'⟩
  · rw [← h.eq _ d]; rfl
  · rw [(h' a (h.eq _ d).symm).eq _ d', ← h.eq _ d]; rfl⟩
theorem lbind {p : Prog Z V α} {f : α → OptionT (Prog Z V) β} {a o} (h : Is G p a) (h' : Is G (f a).run o) :
    Is G (liftM p >>= f).run o := h.lift.obind (u := fun _ => o) fun _ e => by cases e; exact h'
theorem sbind {o : Option α} {f : α → OptionT (Prog Z V) β} {a v} (e : o = some a) (h : Is G (f a).run v) :
    Is G (RimeCapped.need o >>= f).run v := by subst e; exact h
theorem oeach [Inhabited α] {f : Fin n → OptionT (Prog Z V) α} {v} (h : ∀ i, Is G (f i).run (v i)) :
    Is G (Common.each n f).run (every v) := by
  induction n with
  | zero => exact (opure _).congr (every_eq_some.2 (Subsingleton.elim _ _)).symm
  | succ n ih =>
    refine (obind (p := f 0) (u := fun a => (every fun i => v i.succ).bind fun w => some (Fin.cons a w : Fin (n + 1) → α)) (h 0) fun a _ =>
      obind (p := Common.each n fun i => f i.succ) (ih fun i => h i.succ) fun _ _ => opure _).congr ?_
    rcases e : v 0 with _ | a
    · exact (every_eq_none.2 ⟨0, e⟩).symm
    rcases e' : every (fun i => v i.succ) with _ | w
    · obtain ⟨i, e'⟩ := every_eq_none.1 e'; exact (every_eq_none.2 ⟨_, e'⟩).symm
    · exact (every_eq_some.2 (funext (Fin.cases e (congrFun (every_eq_some.1 e'))))).symm
end Is

/-! ## From lazy tables to given answers, and back -/
/-- The table T' holds all that T holds, and its other values can be drawn. -/
def Grows (ν : (z : Z) → PMF (V z)) (T T' : Tab V) : Prop :=
  (∀ z v, T z = some v → T' z = some v) ∧ ∀ z v, T' z = some v → T z = some v ∨ v ∈ (ν z).support
theorem Grows.refl (ν : (z : Z) → PMF (V z)) (T : Tab V) : Grows ν T T := ⟨fun _ _ => id, fun _ _ => .inl⟩
theorem Grows.step {ν : (z : Z) → PMF (V z)} {T T' : Tab V} {z v} (e : T z = none) (m : v ∈ (ν z).support)
    (h : Grows ν (update T z (some v)) T') : Grows ν T T' ∧ T' z = some v := by
  refine ⟨⟨fun y u hy => h.1 y u ?_, fun y u hy => (h.2 y u hy).elim (fun k => ?_) .inr⟩, h.1 z v (update_self ..)⟩
  · rwa [update_of_ne (by rintro rfl; simp [e] at hy)]
  · by_cases c : y = z
    · subst c; rw [update_self] at k; cases k; exact .inr m
    · exact .inl (by rwa [update_of_ne c] at k)
theorem can_of_ro {ν : (z : Z) → PMF (V z)} {p : Prog Z V α} {T : Tab V} {r} (h : r ∈ (lawWith (ro ν) p T).support) :
    Grows ν T r.2 ∧ Can (fun z v => r.2 z = some v) p r.1 := by
  induction p generalizing T with
  | ret a => obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact ⟨.refl _ _, rfl⟩
  | draw l k ih => obtain ⟨v, m, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ⟨(ih v h).1, v, m, (ih v h).2⟩
  | ask z k ih =>
    obtain ⟨u, m, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    have := ih u.1 h
    rcases e : T z with _ | v
    · rw [ro_none ν e, PMF.mem_support_map_iff] at m
      obtain ⟨v, m, rfl⟩ := m
      exact ⟨(this.1.step e m).1, v, (this.1.step e m).2, this.2⟩
    · rw [ro_some ν e, PMF.mem_support_pure_iff] at m
      subst m; exact ⟨this.1, v, this.1.1 z v e, this.2⟩
theorem can_of_keeps {G : (z : Z) → V z → Prop} {ν : (z : Z') → PMF (V' z)} {p : Prog (Z ⊕ Z') (Two V V') α} {U : Tab V'} {r}
    (h : Can G (p.serve (keeps ν) U) r) :
    Grows ν U r.2 ∧ Can (V := Two V V') (fun | .inl z, v => G z v | .inr z, v => r.2 z = some v) p r.1 := by
  induction p generalizing U with
  | ret a => cases h; exact ⟨.refl _ _, rfl⟩
  | draw l k ih => obtain ⟨v, m, h⟩ := h; exact ⟨(ih v h).1, v, m, (ih v h).2⟩
  | ask z k ih =>
    obtain ⟨u, m, h⟩ := can_bind.1 h
    have := ih u.1 h
    rcases z with z | z
    · obtain ⟨v, d, rfl⟩ := can_map.1 (show Can G ((·, U) <$> call z) u from m); exact ⟨this.1, v, can_call (G := G).1 d, this.2⟩
    rcases e : U z with _ | v <;> simp only [keeps, e, can_map, can_sample, can_pure] at m
    · obtain ⟨v, m, rfl⟩ := m
      exact ⟨(this.1.step e m).1, v, (this.1.step e m).2, this.2⟩
    · subst m; exact ⟨this.1, v, this.1.1 z v e, this.2⟩
theorem mem_lazy_of_can {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) {p : Prog Z V α} {a}
    (h : Can (fun z v => v = g z) p a) {T : Tab V} (hT : ∀ z v, T z = some v → v = g z) : a ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret b => exact (PMF.mem_support_pure_iff _ _).2 h
  | draw l k ih => obtain ⟨v, m, h⟩ := h; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨v, m, ih v h hT⟩
  | ask z k ih =>
    obtain ⟨_, rfl, h⟩ := h
    rcases e : T z with _ | v <;> simp only [lazy, e]
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hg z, ih _ h fun y u hy => ?_⟩
      by_cases c : y = z
      · subst c; rw [update_self] at hy; cases hy; rfl
      · exact hT y u (by rwa [update_of_ne c] at hy)
    · exact hT z v e ▸ ih _ h hT
theorem keeps_of_can {G : (z : Z) → V z → Prop} {ν : (z : Z') → PMF (V' z)} {g : (z : Z') → V' z} (hg : ∀ z, g z ∈ (ν z).support)
    {p : Prog (Z ⊕ Z') (Two V V') α} {a} (h : Can (V := Two V V') (fun | .inl z, v => G z v | .inr z, v => v = g z) p a) {U : Tab V'}
    (hU : ∀ z v, U z = some v → v = g z) : ∃ U', Can G (p.serve (keeps ν) U) (a, U') := by
  induction p generalizing U with
  | ret b => cases h; exact ⟨U, rfl⟩
  | draw l k ih => obtain ⟨v, m, h⟩ := h; exact (ih v h hU).imp fun _ h => ⟨v, m, h⟩
  | ask z k ih =>
    obtain ⟨v, m, h⟩ := h
    rcases z with z | z
    · exact (ih v h hU).imp fun _ h => can_bind.2 ⟨(v, U), can_map.2 ⟨v, can_call.2 m, rfl⟩, h⟩
    obtain rfl : v = g z := m
    rcases e : U z with _ | u
    · refine (ih _ h (U := update U z (some (g z))) fun y u hy => ?_).imp fun _ h => can_bind.2 ⟨(_, _), ?_, h⟩
      · by_cases c : y = z
        · subst c; rw [update_self] at hy; cases hy; rfl
        · exact hU y u (by rwa [update_of_ne c] at hy)
      · simp only [keeps, e, can_map, can_sample]; exact ⟨_, hg z, rfl⟩
    · exact (ih _ h hU).imp fun _ h => can_bind.2 ⟨(_, U), by simp only [keeps, e, can_pure, hU z u e], h⟩
end RimeCapped.Wit
