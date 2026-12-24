import ExactSeeds.Robust.Proof.Join.RunDefs
import ExactSeeds.Robust.Proof.FrontsPair
/-! # Two programs with the same calls of the oracle of runs, and a third that repeats such calls -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Function Common
open Robust.Proof (Pair)

variable {Γ : Profile} {G : Engine Γ} {Q Q' Q'' α β γ α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-- The second table holds all values of the first. -/
def Grew (T T' : Tape G) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grew.refl (T : Tape G) : Grew T T := fun _ _ => id
theorem Grew.trans {T T' T'' : Tape G} (h : Grew T T') (k : Grew T' T'') : Grew T T'' := fun z v e => k z v (h z v e)
theorem Grew.update {T : Tape G} {z : G.Hash} {y : z.Ans} (o : ∀ v, T z = some v → y = v) : Grew T (update T z (some y)) := fun z' v e => by
  by_cases c : z' = z
  · subst c; rw [update_self, o v e]
  · rwa [update_of_ne c]

/-- The programs make the same draws and the same calls, from the table `T` on, and their results meet `P` at the last table. -/
inductive Double (o : (z : G.Hash) → Prog Q R z.Ans) (o' : (z : G.Hash) → Prog Q' R' z.Ans) (P : Tape G → α → β → Prop) :
    Tape G → Prog Q R α → Prog Q' R' β → Prop
  | pure {T a b} : P T a b → Double o o' P T (pure a) (pure b)
  | draw {T} {δ : Type} (l : PMF δ) {k k'} : (∀ y, Double o o' P T (k y) (k' y)) → Double o o' P T (sample l >>= k) (sample l >>= k')
  | call {T} (z : G.Hash) {k k'} : (∀ y, (∀ v, T z = some v → y = v) → Double o o' P (update T z (some y)) (k y) (k' y)) →
      Double o o' P T (o z >>= k) (o' z >>= k')
/-- The program makes only calls that stand in the table, and gives the result. -/
inductive Replays (o : (z : G.Hash) → Prog Q R z.Ans) (T : Tape G) : Prog Q R α → α → Prop
  | pure a : Replays o T (pure a) a
  | call {z v k a} : T z = some v → Replays o T (k v) a → Replays o T (o z >>= k) a

variable {o : (z : G.Hash) → Prog Q R z.Ans} {o' : (z : G.Hash) → Prog Q' R' z.Ans} {o'' : (z : G.Hash) → Prog Q'' R'' z.Ans}
  {T T' : Tape G}

namespace Replays
variable {p : Prog Q R α} {a : α}
theorem mono (h : Replays o T p a) (g : Grew T T') : Replays o T' p a := by
  induction h with
  | pure a => exact .pure a
  | call e _ ih => exact .call (g _ _ e) ih
theorem bind {f : α → Prog Q R β} {b} (h : Replays o T p a) (k : Replays o T (f a) b) : Replays o T (p >>= f) b := by
  induction h with
  | pure a => exact k
  | call e _ ih => rw [bind_assoc]; exact .call e (ih k)
theorem map (f : α → β) (h : Replays o T p a) : Replays o T (f <$> p) (f a) := by
  rw [← bind_pure_comp]; exact h.bind (.pure _)
theorem law (h : Replays o T p a) {e : (y : Q) → σ → PMF (R y × σ)} {s : σ}
    (one : ∀ z v, T z = some v → lawWith e (o z) s = .pure (v, s)) : lawWith e p s = .pure (a, s) := by
  induction h with
  | pure a => rfl
  | call c _ ih => rw [lawWith_seq, one _ _ c, PMF.pure_bind]; exact ih
end Replays

namespace Double
variable {P P' : Tape G → α → β → Prop} {p : Prog Q R α} {p' : Prog Q' R' β}
theorem bind {P₂ : Tape G → α' → β' → Prop} {f : α → Prog Q R α'} {f' : β → Prog Q' R' β'} (h : Double o o' P T p p')
    (k : ∀ T' a b, Grew T T' → P T' a b → Double o o' P₂ T' (f a) (f' b)) : Double o o' P₂ T (p >>= f) (p' >>= f') := by
  induction h with
  | pure r => exact k _ _ _ (.refl _) r
  | draw l _ ih => rw [bind_assoc, bind_assoc]; exact .draw l fun y => ih y k
  | call z _ ih =>
    rw [bind_assoc, bind_assoc]
    exact .call z fun y c => ih y c fun T' a b g => k T' a b ((Grew.update c).trans g)
theorem map {P₂ : Tape G → α' → β' → Prop} {f : α → α'} {f' : β → β'} (h : Double o o' P T p p')
    (k : ∀ T' a b, Grew T T' → P T' a b → P₂ T' (f a) (f' b)) : Double o o' P₂ T (f <$> p) (f' <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind fun T' a b g r => .pure (k T' a b g r)
theorem mono (h : Double o o' P T p p') (k : ∀ T' a b, Grew T T' → P T' a b → P' T' a b) : Double o o' P' T p p' := by
  simpa only [id_map] using h.map (f := id) (f' := id) k
/-- Under two hosts that answer the calls from one table, the programs are coupled. -/
theorem pair (h : Double o o' P T p p') {e : (y : Q) → σ → PMF (R y × σ)} {e' : (y : Q') → σ' → PMF (R' y × σ')} {I : Tape G → σ → σ' → Prop}
    (one : ∀ z T s s', I T s s' → Pair e e' (fun r r' => r'.1 = r.1 ∧ (∀ v, T z = some v → r.1 = v) ∧ I (update T z (some r.1)) r.2 r'.2)
      (o z) s (o' z) s') {s s'} (i : I T s s') : Pair e e' (fun r r' => ∃ T', I T' r.2 r'.2 ∧ P T' r.1 r'.1) p s p' s' := by
  induction h generalizing s s' with
  | pure r => exact .pure ⟨_, i, r⟩
  | draw l _ ih =>
    refine (Pair.sample l).bind ?_
    rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩
    exact ih y i
  | call z _ ih =>
    refine (one z _ s s' i).bind ?_
    rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, c, i⟩
    exact ih _ c i
end Double

/-! ## Code with no draw -/

/-- The program draws nothing. -/
def Dry {Z : Type} {V : Z → Type} : Prog Z V α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ y, Dry (k y)
theorem Dry.bind {Z : Type} {V : Z → Type} {p : Prog Z V α} {f : α → Prog Z V β} (h : Dry p) (k : ∀ a, Dry (f a)) : Dry (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw => exact h.elim
  | ask z _ ih => exact fun y => ih y (h y)
/-- Code of tallies with no draw gives one result on both sides, and a third run repeats it. -/
theorem double_dry {p : G.tallies.Code α} (h : Dry p) (T : Tape G) :
    Double o o' (fun T a b => b = a ∧ Replays o'' T (p.via fun z => o'' (.tally z)) a) T (p.via fun z => o (.tally z))
      (p.via fun z => o' (.tally z)) := by
  induction p generalizing T with
  | ret a => exact .pure ⟨rfl, .pure a⟩
  | draw => exact h.elim
  | ask z k ih =>
    refine Double.call (.tally z) fun y _ => (ih y (h y) _).mono fun T' a b g r => ⟨r.1, ?_⟩
    exact Replays.call (z := .tally z) (g _ _ (update_self ..)) r.2
end ExactSeeds.Robust.Join.Proof.Runs
