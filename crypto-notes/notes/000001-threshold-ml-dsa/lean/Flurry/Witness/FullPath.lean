import Flurry.Witness.FullClaims
import Flurry.Witness.On
import Flurry.Witness.JoinClaims
import Flurry.Proof.StrongRead
import Common.Tools.Prog
/-! # One path of a program, and rules that follow a coordinator along it -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong
variable {G : Setting} {Z Z' σ α β : Type} {V : Z → Type} {V' : Z' → Type}

/-- Some result meets P, when g answers the calls and each draw takes a value that can occur. -/
def Can (g : (z : Z) → V z) (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw q k => ∃ b ∈ q.support, Can g P (k b)
  | .ask z k => Can g P (k (g z))
section
variable {g : (z : Z) → V z}
theorem can_bind' {P : β → Prop} (p : Prog Z V α) (f : α → Prog Z V β) :
    Can g P (p.bind f) ↔ Can g (fun a => Can g P (f a)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact exists_congr fun b => and_congr_right fun _ => ih b
  | ask z k ih => exact ih _
theorem can_bind {P : β → Prop} (p : Prog Z V α) (f : α → Prog Z V β) :
    Can g P (p >>= f) ↔ Can g (fun a => Can g P (f a)) p := can_bind' p f
theorem can_map {P : β → Prop} (p : Prog Z V α) (f : α → β) : Can g P (f <$> p) ↔ Can g (fun a => P (f a)) p := can_bind' p _
theorem Can.mono {P P' : α → Prop} {p : Prog Z V α} (h : Can g P p) (i : ∀ a, P a → P' a) : Can g P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask z k ih => exact ih _ h
theorem can_of_at {P : α → Prop} {p : Prog Z V α} (h : At g P p) : Can g P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => obtain ⟨b, hb⟩ := q.support_nonempty; exact ⟨b, hb, ih b (h b)⟩
  | ask z k ih => exact ih _ h
theorem can_fixed {P : α → Prop} {p : Prog Z V α} : Can g P p ↔ ∃ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, (PMF.mem_support_pure_iff _ _).2 rfl, h⟩, fun ⟨b, hb, h⟩ => (PMF.mem_support_pure_iff _ _).1 hb ▸ h⟩
  | draw q k ih =>
    refine ⟨fun ⟨b, hb, h⟩ => ?_, fun ⟨a, ha, h⟩ => ?_⟩
    · obtain ⟨a, ha, h⟩ := (ih b).1 h; exact ⟨a, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩, h⟩
    · obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ⟨b, hb, (ih b).2 ⟨a, ha, h⟩⟩
  | ask z k ih => exact ih _
theorem can_each {n : ℕ} {p : Prog Z V α} {a : Fin n → α} (h : ∀ i, Can g (· = a i) p) {P : (Fin n → α) → Prop} (hp : P a) :
    Can g P (each n fun _ => p) := by
  induction n with
  | zero => exact (congrArg P (Subsingleton.elim _ _)).mp hp
  | succ n ih =>
    refine (can_bind _ _).2 ((h 0).mono ?_)
    rintro _ rfl
    exact (can_bind _ _).2 (ih (fun i => h i.succ) (show P (Fin.cons _ _) from (Fin.cons_self_tail a).symm ▸ hp))
theorem May.can {p : Prog Z V α} {a : α} (h : May g p a) : Can g (· = a) p := can_fixed.2 ⟨a, h, rfl⟩
theorem may_of_can {p : Prog Z V α} {a : α} (h : Can g (· = a) p) : May g p a := by
  obtain ⟨_, ha, rfl⟩ := can_fixed.1 h; exact ha
end
/-- A path at one function is a path of the random oracle. -/
theorem can_law {H : Bytes → Out} {Q : α → Prop} {p : P α} : ∀ {T : Bytes → Option Out}, (∀ z v, T z = some v → H z = v) →
    Can (V := fun _ => Out) H Q p → ∃ a ∈ (law p T).support, Q a := by
  induction p with
  | ret a => exact fun _ h => ⟨a, (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
  | draw q k ih =>
    rintro T hT ⟨b, hb, h⟩
    obtain ⟨a, ha, hp⟩ := ih b hT h
    exact ⟨a, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩, hp⟩
  | ask z k ih =>
    intro T hT h
    rcases e : T z with _ | v
    · obtain ⟨a, ha, hp⟩ := ih (H z) (T := update T z (some (H z))) (fun y v hy => by
        by_cases c : y = z
        · subst c; rw [update_self] at hy; exact Option.some.inj hy
        · rw [update_of_ne c] at hy; exact hT y v hy) h
      refine ⟨a, ?_, hp⟩
      simp only [law, e]
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, ha⟩
    · obtain rfl := hT z v e
      obtain ⟨a, ha, hp⟩ := ih _ hT h
      exact ⟨a, by simpa only [law, e] using ha, hp⟩
theorem can_pos {H : Bytes → Out} {p : P Prop} (h : Can (V := fun _ => Out) H (fun a => a) p) : 0 < Pr p := by
  obtain ⟨a, ha, hp⟩ := can_law (T := fun _ => none) (fun _ _ => nofun) h
  exact ENNReal.toReal_pos (eq_true hp ▸ ha) (PMF.apply_ne_top _ _)
/-- A path at two families of functions is a path at the first, with the second drawn as it is read. -/
theorem can_aside {ν : (z : Z') → PMF (V' z)} {g : (z : Z ⊕ Z') → Two V V' z} (hg : ∀ z, g (.inr z) ∈ (ν z).support) {P : α → Prop}
    {p : Prog (Z ⊕ Z') (Two V V') α} (h : Can g P p) : Can (fun z => g (.inl z)) P (aside ν p) := by
  rw [aside, can_map]
  suffices ∀ T : (z : Z') → Option (V' z), (∀ z v, T z = some v → g (.inr z) = v) →
      Can (fun z => g (.inl z)) (fun r => P r.1) (p.serve (keeps ν) T) from this _ fun _ _ => nofun
  induction p with
  | ret a => exact fun _ _ => h
  | draw q k ih => obtain ⟨b, hb, h⟩ := h; exact fun T hT => ⟨b, hb, ih b h T hT⟩
  | ask z k ih =>
    intro T hT
    refine (can_bind' _ _).2 ?_
    rcases z with z | z
    · exact ih _ h T hT
    · rcases e : T z with _ | v
      · simp only [keeps, e]
        refine ⟨_, hg z, ih _ h _ fun y v hy => ?_⟩
        dsimp only at hy
        by_cases c : y = z
        · subst c; rw [update_self] at hy; exact Option.some.inj hy
        · rw [update_of_ne c] at hy; exact hT y v hy
      · simp only [keeps, e]
        obtain rfl := hT z v e
        exact ih _ h T hT
theorem both {g : Tables G} {p : Prog (Bytes ⊕ GIn G) (Low G) Prop} (h : Can g (fun a => a) p) : May g p True ∧ 0 < chanceOf p :=
  ⟨may_of_can (h.mono fun _ => eq_true), can_pos (can_aside (fun z => law_full (.inr z) _) h)⟩
theorem can_left {g : (z : Z ⊕ Z') → Two V V' z} {P : α → Prop} {p : Prog Z V α} (h : Can (fun z => g (.inl z)) P p) :
    Can g P (p.via fun y => call (Sum.inl y)) := by
  induction p with
  | ret a => exact h
  | draw q k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask z k ih => exact ih _ h

/-! ## Loops -/
/-- A way to follow programs of the monad M from a state to a value and a state. -/
structure Wp (M : Type → Type 1) [Monad M] (σ : Type) where
  W : {α : Type} → M α → σ → (α → σ → Prop) → Prop
  pure : ∀ {α : Type} {a : α} {s P}, P a s → W (pure a) s P
  bind : ∀ {α β : Type} {p : M α} {f : α → M β} {s P}, W p s (fun a t => W (f a) t P) → W (p >>= f) s P
  mono : ∀ {α : Type} {p : M α} {s P P'}, W p s P → (∀ a t, P a t → P' a t) → W p s P'
section
variable {M : Type → Type 1} [Monad M] (J : Wp M σ)
theorem Wp.loop {n : ℕ} {f : Fin n → M α} (v : Fin n → α) (Inv : ℕ → σ → Prop)
    (h : ∀ (j : Fin n) s, Inv j s → J.W (f j) s fun a t => a = v j ∧ Inv (j + 1) t) {s P} (h0 : Inv 0 s)
    (hn : ∀ t, Inv n t → P v t) : J.W (each n f) s P := by
  induction n generalizing Inv s with
  | zero => exact J.pure ((Subsingleton.elim _ _ : v = Fin.elim0) ▸ hn s h0)
  | succ n ih =>
    refine J.bind (J.mono (h 0 s h0) ?_)
    rintro _ t ⟨rfl, ht⟩
    exact J.bind (ih (fun i => v i.succ) (fun k => Inv (k + 1)) (fun j s hs => h j.succ s hs) ht fun t ht =>
      J.pure ((Fin.cons_self_tail v).symm ▸ hn t ht))
/-- A loop over the parties of D, with an invariant on the set E of parties that are done. -/
theorem Wp.among {D : Finset (Party G)} {a : α} {f : Party G → M α} (v : Party G → α) (Inv : Finset (Party G) → σ → Prop)
    (h : ∀ E ⊆ D, ∀ j ∈ D, j ∉ E → #E = place D j → ∀ s, Inv E s → J.W (f j) s fun x t => x = v j ∧ Inv (insert j E) t) {s P}
    (h0 : Inv ∅ s) (hn : ∀ t, Inv D t → P (fun j => if j ∈ D then v j else a) t) : J.W (among D a f) s P := by
  refine J.loop _ (fun k => Inv {i ∈ D | i.val < k}) (fun j s hs => ?_) (by simpa using h0) fun t ht => hn t (by simpa using ht)
  by_cases hj : j ∈ D
  · rw [if_pos hj, if_pos hj]
    refine J.mono (h {i ∈ D | i.val < j.val} (filter_subset ..) j hj (by simp) rfl s hs) fun x t ⟨e, i⟩ => ⟨e, ?_⟩
    convert i using 1
    ext i; simp only [mem_filter, mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨a, b⟩; by_cases c : i.val = j.val; exacts [.inl c, .inr ⟨a, by omega⟩]
    · rintro (c | ⟨a, b⟩); exacts [⟨Fin.ext c ▸ hj, by omega⟩, ⟨a, by omega⟩]
  · rw [if_neg hj, if_neg hj]
    refine J.pure ⟨rfl, ?_⟩
    convert hs using 1
    ext i; simp only [mem_filter]
    refine and_congr_right fun hi => ⟨fun b => ?_, fun b => by omega⟩
    have : i.val ≠ j.val := fun c => hj (Fin.ext c ▸ hi)
    omega
end
theorem place_lt {D : Finset (Party G)} {j : Party G} (hj : j ∈ D) : place D j < #D :=
  card_lt_card ⟨filter_subset .., fun h => by simpa using h hj⟩
theorem place_inj {D : Finset (Party G)} : Set.InjOn (place D) D := by
  have m {i j : Party G} (hi : i ∈ D) (l : i < j) : place D i < place D j :=
    card_lt_card ⟨fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans l⟩,
      fun h => by simpa using h (mem_filter.2 ⟨hi, l⟩)⟩
  intro i hi j hj e
  rcases lt_trichotomy i j with l | l | l
  exacts [absurd e (m hi l).ne, l, absurd e (m hj l).ne']
end Flurry.Wit.Full
