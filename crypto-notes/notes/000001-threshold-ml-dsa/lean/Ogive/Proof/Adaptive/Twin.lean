import Ogive.Proof.Adaptive.Recast
/-! # Two programs at two tables, with a relation on their values -/
noncomputable section
namespace Ogive.Adaptive
open Classical Finset Function Common Common.Hop
section Logic
variable {Z Z' α α' β β' σ σ' ι : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (g' : (z : Z') → V' z)
/-- The values of both programs meet the relation. For steps that may refuse, both refuse or both values meet it. -/
def Tw (p : Prog Z V α) (q : Prog Z' V' α') (R : α → α' → Prop) : Prop := R (eval g p) (eval g' q)
def TwO (p : OptionT (Prog Z V) α) (q : OptionT (Prog Z' V') α') (R : α → α' → Prop) : Prop := Option.Rel R (eval g p.run) (eval g' q.run)
variable {g g'} {R : α → α' → Prop} {R' : β → β' → Prop}
theorem rel_eq {a b : Option α} : Option.Rel Eq a b ↔ a = b := ⟨fun h => by cases h <;> simp_all, fun h => by subst h; cases a <;> constructor; rfl⟩
theorem rel_mono {R₂ : α → α' → Prop} {a b} (h : Option.Rel R a b) (i : ∀ a b, R a b → R₂ a b) : Option.Rel R₂ a b := by
  cases h with
  | some h => exact .some (i _ _ h)
  | none => exact .none
theorem rel_filter {a b} (h : Option.Rel R a b) {P : α → Bool} {P' : α' → Bool} (e : ∀ x y, R x y → P x = P' y) :
    Option.Rel R (a.filter P) (b.filter P') := by
  cases h with
  | some h => rw [Option.filter_some, Option.filter_some, e _ _ h]; split_ifs; exacts [.some h, .none]
  | none => exact .none
namespace Tw
theorem pure {a : α} {b : α'} (h : R a b) : Tw g g' (Pure.pure a) (Pure.pure b) R := h
theorem mono {R₂ : α → α' → Prop} {p q} (h : Tw g g' p q R) (i : ∀ a b, R a b → R₂ a b) : Tw g g' p q R₂ := i _ _ h
theorem bind {p q} {k : α → Prog Z V β} {k' : α' → Prog Z' V' β'} (h : Tw g g' p q R) (h' : ∀ a b, R a b → Tw g g' (k a) (k' b) R') :
    Tw g g' (p >>= k) (q >>= k') R' := by unfold Tw; rw [eval_bind, eval_bind]; exact h' _ _ h
theorem next {p : Prog Z V α} {q} {k : α → Prog Z V β} {k' : α → Prog Z' V' β'} (h : Tw g g' p q Eq) (h' : ∀ a, Tw g g' (k a) (k' a) R') :
    Tw g g' (p >>= k) (q >>= k') R' := h.bind fun a _ e => e ▸ h' a
theorem map {p q} {k : α → β} {k' : α' → β'} (h : Tw g g' p q R) (h' : ∀ a b, R a b → R' (k a) (k' b)) : Tw g g' (k <$> p) (k' <$> q) R' := by
  unfold Tw; rw [eval_map, eval_map]; exact h' _ _ h
theorem onto {p : Prog Z V α} {q} {k : α → β} {k' : α → β'} (h : Tw g g' p q Eq) (h' : ∀ a, R' (k a) (k' a)) : Tw g g' (k <$> p) (k' <$> q) R' :=
  h.map fun a _ e => e ▸ h' a
theorem each {n : ℕ} {p : Fin n → Prog Z V α} {q} (h : ∀ i, Tw g g' (p i) (q i) Eq) : Tw g g' (Common.each n p) (Common.each n q) Eq := by
  unfold Tw; rw [eval_each, eval_each]; exact funext h
theorem mapM {l : List ι} {p : ι → Prog Z V α} {q} (h : ∀ i, Tw g g' (p i) (q i) Eq) : Tw g g' (l.mapM p) (l.mapM q) Eq := by
  unfold Tw; rw [eval_mapM, eval_mapM]; exact congrArg (List.map · l) (funext h)
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {p p' q q'} (e : c ↔ c') (h : c → Tw g g' p q R) (h' : ¬ c → Tw g g' p' q' R) :
    Tw g g' (if c then p else p') (if c' then q else q') R := by
  by_cases m : c
  · rw [if_pos m, if_pos (e.1 m)]; exact h m
  · rw [if_neg m, if_neg (mt e.2 m)]; exact h' m
theorem elim {o : Option β} {o' : Option β'} {p q k k'} (e : Option.Rel R' o o') (h : Tw g g' p q R) (h' : ∀ a b, R' a b → Tw g g' (k a) (k' b) R) :
    Tw g g' (o.elim p k) (o'.elim q k') R := by
  cases e with
  | some e => exact h' _ _ e
  | none => exact h
theorem elim' (o : Option β) {p q k k'} (h : Tw g g' p q R) (h' : ∀ a, o = some a → Tw g g' (k a) (k' a) R) : Tw g g' (o.elim p k) (o.elim q k') R := by
  cases o; exacts [h, h' _ rfl]
theorem run {p : OptionT (Prog Z V) α} {q} (h : TwO g g' p q Eq) : Tw g g' p.run q.run Eq := rel_eq.1 h
theorem orElse {RS : σ → σ' → Prop} {s s'} {p : OptionT (Prog Z V) (α × σ)} {q : OptionT (Prog Z' V') (α × σ')} (h₀ : RS s s')
    (h : TwO g g' p q fun a b => a.1 = b.1 ∧ RS a.2 b.2) : Tw g g' (Ogive.orElse s p) (Ogive.orElse s' q) fun a b => a.1 = b.1 ∧ RS a.2 b.2 := by
  unfold Tw TwO at *; rw [eval_orElse, eval_orElse]
  generalize eval g p.run = a, eval g' q.run = b at h
  cases h with
  | some e => exact ⟨congrArg some e.1, e.2⟩
  | none => exact ⟨rfl, h₀⟩
theorem left {p q} {k : β → α} (h : Tw g g' p q fun a b => R (k a) b) : Tw g g' (k <$> p) q R := by unfold Tw at *; rwa [eval_map]
theorem right {p q} {k : β' → α'} (h : Tw g g' p q fun a b => R a (k b)) : Tw g g' p (k <$> q) R := by unfold Tw at *; rwa [eval_map]
theorem orElse' {R₂ : Option α × σ → Option α' × σ' → Prop} {s s'} {p : OptionT (Prog Z V) (α × σ)} {q : OptionT (Prog Z' V') (α' × σ')}
    (h₀ : R₂ (none, s) (none, s')) (h : TwO g g' p q fun a b => R₂ (some a.1, a.2) (some b.1, b.2)) :
    Tw g g' (Ogive.orElse s p) (Ogive.orElse s' q) R₂ := by
  unfold Tw TwO at *; rw [eval_orElse, eval_orElse]
  generalize eval g p.run = a, eval g' q.run = b at h
  cases h with
  | some e => exact e
  | none => exact h₀
variable {hash : Bytes → Prog Z V Out} {hash' : Bytes → Prog Z' V' Out} (h : ∀ y, Tw g g' (hash y) (hash' y) Eq)
include h
theorem digest (pk msg) : Tw g g' (Common.digest hash pk msg) (Common.digest hash' pk msg) Eq := next (h _) fun _ => next (h _) fun _ => pure rfl
theorem accepts (ω pk msg s) : Tw g g' (Common.accepts hash ω pk msg s) (Common.accepts hash' ω pk msg s) Eq :=
  next (next (next (digest h _ _) fun _ => next (h _) fun _ => pure rfl) fun _ => next (h _) fun _ => pure rfl) fun _ => pure rfl
theorem steer (ρ : Row) (f A t mu w y) : Tw g g' (ρ.steer f hash A t mu w y) (ρ.steer f hash' A t mu w y) Eq :=
  next (each fun _ => h _) fun _ => next (each fun _ => onto (h _) fun _ => rfl) fun _ => pure rfl
end Tw
namespace TwO
theorem pure {a : α} {b : α'} (h : R a b) : TwO g g' (Pure.pure a) (Pure.pure b) R := .some h
theorem fail : TwO g g' failure failure R := .none
theorem mono {R₂ : α → α' → Prop} {p q} (h : TwO g g' p q R) (i : ∀ a b, R a b → R₂ a b) : TwO g g' p q R₂ := rel_mono h i
theorem bind {p q} {k : α → OptionT (Prog Z V) β} {k' : α' → OptionT (Prog Z' V') β'} (h : TwO g g' p q R)
    (h' : ∀ a b, R a b → TwO g g' (k a) (k' b) R') : TwO g g' (p >>= k) (q >>= k') R' := by
  unfold TwO at *; rw [eval_optionBind, eval_optionBind]
  generalize eval g p.run = a, eval g' q.run = b at h
  cases h with
  | some e => exact h' _ _ e
  | none => exact .none
theorem next {p : OptionT (Prog Z V) α} {q} {k : α → OptionT (Prog Z V) β} {k' : α → OptionT (Prog Z' V') β'} (h : TwO g g' p q Eq)
    (h' : ∀ a, TwO g g' (k a) (k' a) R') : TwO g g' (p >>= k) (q >>= k') R' := h.bind fun a _ e => e ▸ h' a
theorem need {o : Option α} {o'} (h : Option.Rel R o o') : TwO g g' (Ogive.need o) (Ogive.need o') R := h
theorem need' (o : Option α) : TwO g g' (Ogive.need o) (Ogive.need o) fun a b => a = b ∧ o = some a := by
  cases o; exacts [.none, .some ⟨rfl, rfl⟩]
theorem test {c c' : Prop} {k : Unit → OptionT (Prog Z V) β} {k' : Unit → OptionT (Prog Z' V') β'} (e : c ↔ c') (h : c → TwO g g' (k ()) (k' ()) R') :
    TwO g g' (Ogive.test c >>= k) (Ogive.test c' >>= k') R' := by
  refine bind (R := fun _ _ => c) ?_ fun _ _ m => h m
  unfold TwO; rw [eval_test, eval_test]
  by_cases m : c
  · rw [if_pos m, if_pos (e.1 m)]; exact .some m
  · rw [if_neg m, if_neg (mt e.2 m)]; exact .none
theorem lift {p q} (h : Tw g g' p q R) : TwO g g' (OptionT.lift p) (OptionT.lift q) R := by
  unfold TwO; rw [eval_optionLift, eval_optionLift]; exact .some h
theorem mk {p : Prog Z V (Option α)} {q} (h : Tw g g' p q Eq) : TwO g g' (OptionT.mk p) (OptionT.mk q) Eq := rel_eq.2 h
theorem discard {p q} (h : TwO g g' p q R) : TwO g g' (discard p) (discard q) Eq := by
  unfold TwO at *; rw [eval_discard, eval_discard]
  generalize eval g p.run = a, eval g' q.run = b at h
  cases h <;> constructor; rfl
theorem each {n : ℕ} {p : Fin n → OptionT (Prog Z V) α} {q} (h : ∀ i, TwO g g' (p i) (q i) Eq) : TwO g g' (Common.each n p) (Common.each n q) Eq := by
  unfold TwO; rw [eval_optionEach, eval_optionEach, rel_eq]; exact congrArg whole (funext fun i => rel_eq.1 (h i))
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {p p' q q'} (e : c ↔ c') (h : c → TwO g g' p q R) (h' : ¬ c → TwO g g' p' q' R) :
    TwO g g' (if c then p else p') (if c' then q else q') R := by
  by_cases m : c
  · rw [if_pos m, if_pos (e.1 m)]; exact h m
  · rw [if_neg m, if_neg (mt e.2 m)]; exact h' m
end TwO
end Logic

/-! ## Single calls -/
variable {f : Form} {Γ : Setting} {j : Γ.Party} {g : Table f Γ} {g' : Table f (Γ.beside j)} {α α' : Type} {R : α → α' → Prop}
theorem TwO.up {p : Code f Γ α} {q : Code f (Γ.beside j) α'} (h : Tw g g' p q R) : TwO g g' (Ogive.up p) (Ogive.up q) R := TwO.lift h
namespace Agree
variable (h : Agree j g g')
include h
theorem onFips (y : Bytes) : Tw g g' (Ogive.fips y) (Ogive.fips y) Eq := h.fips y
theorem onH (x : Point f Γ) : Tw g g' (H x) (H (x.recast j)) fun a b => a = Ora.back j (.inr (.inl x)) b := h.point x
theorem onF (x : Keyed Γ) (k : x.Known) : Tw g g' (F x) (F (x.recast j)) fun a b => a = Ora.back (f := f) j (.inr (.inr x)) b := h.keyed x k
theorem onStream (pid : Hash) (S : Seats f Γ) (c : Fin f.groups) (own : Γ.u ∈ S.group c) (x : Use Γ) :
    Tw g g' (stream pid S c x) (stream (Γ := Γ.beside j) pid S c (x.recast j)) fun a b => a = Ora.back (f := f) j (.inr (.inl (.stream 0 0 ∅ x))) b :=
  Tw.next (h.onF (.pool (S.group c) pid) own) fun k => h.onH (.stream k pid (S.group c) x)
end Agree
theorem mem_group {S : Seats f Γ} {p : Fin f.places} {c : Fin f.groups} (h : f.Holds p c) : S p ∈ S.group c :=
  mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h⟩)
end Ogive.Adaptive
