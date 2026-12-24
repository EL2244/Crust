import MoulinMajority.Proof.LinkGuessBase
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Defer
open Classical Function Common MoulinMajority.Linking.Guess
open scoped ENNReal
variable {Z D I Q α β σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {μ : Z → PMF D} {φ : (z : Z) → V z → D → V z}

theorem old {T : Tab V} {z : Z} {v : V z} (h : T z = some v) (f : V z → Prog Z V Bool) :
    lazy ν (.ask z f) T true = lazy ν (f v) T true := congrArg (· true) (lazy_ask_some f h)
abbrev Both (V : Z → Type) (D : Type) : Z ⊕ Z → Type := Two V fun _ => D
def two (φ : (z : Z) → V z → D → V z) (z : Z) : Prog (Z ⊕ Z) (Both V D) (V z) :=
  .ask (.inl z) fun a => .ask (.inr z) fun b => .ret (φ z a b)
def Match (φ : (z : Z) → V z → D → V z) (T : Tab V) (U : Tab (Both V D)) : Prop := ∀ z,
  T z = none ∧ U (.inl z) = none ∧ U (.inr z) = none ∨ ∃ a b, T z = some (φ z a b) ∧ U (.inl z) = some a ∧ U (.inr z) = some b
theorem lazy_two (law : ∀ z, (ν z).bind (fun a => (μ z).map (φ z a)) = ν z) (p : Prog Z V Bool) :
    ∀ T U, Match φ T U → lazy ν p T true = lazy (laws ν μ) (p.via (two φ)) U true := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw q k ih => exact fun T U m => (lazy_drawn q k T).trans ((congrArg _ (funext fun b => ih b T U m)).trans (lazy_drawn q _ U).symm)
  | ask z k ih =>
    intro T U m
    show _ = lazy _ (.ask (.inl z) fun a => .ask (.inr z) fun b => (k (φ z a b)).via (two φ)) U true
    rcases m z with ⟨e, ea, eb⟩ | ⟨a, b, e, ea, eb⟩
    · refine (lazy_new k e).trans (Eq.trans ?_ (lazy_new _ ea).symm)
      refine (congrArg (avg · _) (law z).symm).trans ((avg_bind ..).trans (congrArg (avg (ν z)) (funext fun a => ?_)))
      refine (avg_map ..).trans (Eq.trans ?_ (lazy_new _ ((put_ne _ _ (by simp)).trans eb)).symm)
      refine congrArg _ (funext fun b => ih _ _ _ fun y => ?_)
      by_cases c : y = z
      · subst c
        exact .inr ⟨a, b, put_self .., (put_ne _ _ (by simp)).trans (put_self U (.inl y) a), put_self (put U (.inl y) a) (.inr y) b⟩
      · rw [put_ne _ _ c, put_ne _ _ (by simp), put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), put_ne _ _ (by simp)]
        exact m y
    · exact (old e k).trans ((ih _ _ _ m).trans ((old ea _).trans (old eb _)).symm)
theorem chance_two (law : ∀ z, (ν z).bind (fun a => (μ z).map (φ z a)) = ν z) (q : PMF β) (i : β → I) (f : β → σ)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Bool) (A : I → Prog Q R α) :
    (Game.on ν (.draw q fun b => .ret (i b, f b)) h fun a s => pure (l a s)).chance A =
      (Game.on (laws ν μ) (.draw q fun b => .ret (i b, f b)) (fun x s => (h x s).via (two φ)) fun a s => pure (l a s)).chance A := by
  rw [chance_on, chance_on, lazy_two law _ _ (fun _ => none) fun _ => .inl ⟨rfl, rfl, rfl⟩]
  refine congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (congrArg (Prog.draw q) (funext fun b => ?_))
  exact (Hop.via_bind _ ((A (i b)).serve h (f b)) _).trans (congrArg (· >>= _) (Hop.via_serve ..))
theorem read_two {U : Tab (Both V D)} {z : Z} {a : V z} (h : U (.inl z) = some a) (f : V z → Prog (Z ⊕ Z) (Both V D) Bool) (p)
    (e : ∀ b, U (.inr z) = none ∨ U (.inr z) = some b → f (φ z a b) = p) :
    lazy (laws ν μ) (two φ z >>= f) U true = lazy (laws ν μ) p U true := by
  refine (old h fun a => .ask (.inr z) fun b => f (φ z a b)).trans ?_
  cases c : U (.inr z) with
  | some b => exact (old c _).trans (congrArg (lazy _ · U true) (e b (.inr c)))
  | none =>
    refine (lazy_new _ c).trans (Eq.trans (congrArg _ (funext fun b => ?_)) (fill_true p c))
    exact congrArg (lazy _ · _ true) (e b (.inl c))
end MoulinMajority.Linking.Defer
