import Rime.Mldsa87.Proof.IdealSpec
import Rime.Proof.KeyGeneration.NameTool
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {T : ℕ} {Cn : Type} {α : Type}

def route (σ : Slots ρ T) : (z : Cell ρ T) → X ρ T Cn (z.Ans Cn)
  | .seed x => cell (.seed (σ x.2.1, x.2))
  | .coins x => cell (.coins (σ x.2.1, x.2))
  | .f y => cell (.f y)
  | .gm h => cell (.gm h)
  | .own x => cell (.own x)
  | .dice x => cell (.dice x)
def Allowed (σ : Slots ρ T) : Cell ρ T → Prop
  | .f _ | .gm _ => True
  | .seed x | .coins x => x.1 = none ∧ σ x.2.1 ≠ none
  | .own _ | .dice _ => False
abbrev Tb (ρ : Row) (T : ℕ) (Cn : Type) := Tab (Cell.Ans (ρ := ρ) (T := T) Cn)
def pull (σ : Slots ρ T) (U : Tb ρ T Cn) : Tb ρ T Cn
  | .f y => U (.f y)
  | .gm h => U (.gm h)
  | .seed x => if x.1 = none then U (.seed (σ x.2.1, x.2)) else none
  | .coins x => if x.1 = none then U (.coins (σ x.2.1, x.2)) else none
  | .own _ => none
  | .dice _ => none
def Fresh (σ : Slots ρ T) (U : Tb ρ T Cn) : Prop :=
  ∀ tk, σ tk = none → ∀ o mu, U (.seed (o, tk, mu)) = none ∧ U (.coins (o, tk, mu)) = none
def Tie (σ : Slots ρ T) (U U' : Tb ρ T Cn) : Prop := U = pull σ U' ∧ Fresh σ U'

theorem via_ask {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (z : Z) (k : V z → Prog Z V α) :
    (Prog.ask z k).via r = r z >>= fun v => (k v).via r := rfl

section
variable {σ : Slots ρ T} {U' : Tb ρ T Cn}
theorem pull_f (y : Bytes) (v : Out) : pull σ (update U' (.f y) (some v)) = update (pull σ U') (.f y) (some v) := by
  funext w; cases w with
  | f y' => by_cases e : y' = y
            · subst e; simp [pull]
            · simp [pull, e]
  | _ => simp [pull]
theorem pull_gm (h : B 55) (v : B 9) : pull σ (update U' (.gm h) (some v)) = update (pull σ U') (.gm h) (some v) := by
  funext w; cases w with
  | gm h' => by_cases e : h' = h
             · subst e; simp [pull]
             · simp [pull, e]
  | _ => simp [pull]
theorem pull_seed {x : Addr ρ T} (hx : x.1 = none) (v : Fin ρ.K → Digits ρ × Offsets) :
    pull σ (update U' (.seed (σ x.2.1, x.2)) (some v)) = update (pull σ U') (.seed x) (some v) := by
  funext w; cases w with
  | seed x' =>
    by_cases e : x' = x
    · subst e; simp [pull, hx]
    · by_cases h1 : x'.1 = none
      · have : (σ x'.2.1, x'.2) ≠ (σ x.2.1, x.2) := fun c => e (Prod.ext (h1.trans hx.symm) (congrArg (·.2) c))
        simp [pull, h1, e, this]
      · simp [pull, h1, e]
  | _ => simp [pull]
theorem pull_coins {x : Addr ρ T} (hx : x.1 = none) (v : Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)) :
    pull σ (update U' (.coins (σ x.2.1, x.2)) (some v)) = update (pull σ U') (.coins x) (some v) := by
  funext w; cases w with
  | coins x' =>
    by_cases e : x' = x
    · subst e; simp [pull, hx]
    · by_cases h1 : x'.1 = none
      · have : (σ x'.2.1, x'.2) ≠ (σ x.2.1, x.2) := fun c => e (Prod.ext (h1.trans hx.symm) (congrArg (·.2) c))
        simp [pull, h1, e, this]
      · simp [pull, h1, e]
  | _ => simp [pull]
end

theorem fresh_update {σ : Slots ρ T} {U' : Tb ρ T Cn} (h : Fresh σ U') {z : Cell ρ T}
    (hz : ∀ tk, σ tk = none → ∀ o mu, z ≠ .seed (o, tk, mu) ∧ z ≠ .coins (o, tk, mu)) (v : z.Ans Cn) :
    Fresh σ (update U' z (some v)) := fun tk e o mu =>
  ⟨(update_of_ne (hz tk e o mu).1.symm _ _).trans (h tk e o mu).1, (update_of_ne (hz tk e o mu).2.symm _ _).trans (h tk e o mu).2⟩
theorem route_bind [Fintype Cn] [Nonempty Cn] (σ : Slots ρ T) {β : Type} {p : X ρ T Cn α} (hp : Keygen.Asks (Allowed σ) p)
    {P : α → Prop} (hl : Leaves P p) (K K' : α × Tb ρ T Cn → PMF β) (hK : ∀ a W W', P a → Tie σ W W' → K (a, W) = K' (a, W')) :
    ∀ U U', Tie σ U U' → (lazyT Cell.law p U).bind K = (lazyT Cell.law (p.via (route σ)) U').bind K' := by
  induction p with
  | ret a => intro U U' t; rw [lazyT_ret, PMF.pure_bind]; exact (hK a U U' hl t).trans (PMF.pure_bind _ _).symm
  | draw q k ih =>
    intro U U' t
    rw [lazyT_draw, PMF.bind_bind]
    exact (congrArg _ (funext fun b => ih b (hp b) (hl b) U U' t)).trans (PMF.bind_bind ..).symm
  | ask z k ih =>
    intro U U' t
    cases z with
    | f y =>
      have hz : ∀ tk, σ tk = none → ∀ o mu, (Cell.f y : Cell ρ T) ≠ .seed (o, tk, mu) ∧ (Cell.f y : Cell ρ T) ≠ .coins (o, tk, mu) := by simp
      have hU : U (.f y) = U' (.f y) := (congrFun t.1 _).trans (by simp [pull])
      have tie (v : Cell.Ans Cn (.f y)) : Tie σ (update U (.f y) (some v)) (update U' (.f y) (some v)) :=
        ⟨by rw [t.1, pull_f], fresh_update t.2 hz v⟩
      rw [via_ask]
      show _ = (lazyT Cell.law (.ask (.f y) fun v => (k v).via (route σ)) U').bind K'
      cases h : U' (.f y) with
      | some v =>
        rw [lazyT_ask_some _ (hU.trans h), lazyT_ask_some _ h]
        exact ih v (hp.2 v) (hl v) U U' t
      | none =>
        rw [lazyT_ask_none _ (hU.trans h), lazyT_ask_none _ h, PMF.bind_bind, PMF.bind_bind]
        exact congrArg _ (funext fun v => ih v (hp.2 v) (hl v) _ _ (tie v))
    | gm g =>
      have hz : ∀ tk, σ tk = none → ∀ o mu, (Cell.gm g : Cell ρ T) ≠ .seed (o, tk, mu) ∧ (Cell.gm g : Cell ρ T) ≠ .coins (o, tk, mu) := by simp
      have hU : U (.gm g) = U' (.gm g) := (congrFun t.1 _).trans (by simp [pull])
      have tie (v : Cell.Ans Cn (.gm g)) : Tie σ (update U (.gm g) (some v)) (update U' (.gm g) (some v)) :=
        ⟨by rw [t.1, pull_gm], fresh_update t.2 hz v⟩
      rw [via_ask]
      show _ = (lazyT Cell.law (.ask (.gm g) fun v => (k v).via (route σ)) U').bind K'
      cases h : U' (.gm g) with
      | some v =>
        rw [lazyT_ask_some _ (hU.trans h), lazyT_ask_some _ h]
        exact ih v (hp.2 v) (hl v) U U' t
      | none =>
        rw [lazyT_ask_none _ (hU.trans h), lazyT_ask_none _ h, PMF.bind_bind, PMF.bind_bind]
        exact congrArg _ (funext fun v => ih v (hp.2 v) (hl v) _ _ (tie v))
    | seed x =>
      have hz : ∀ tk, σ tk = none → ∀ o mu, Cell.seed (σ x.2.1, x.2) ≠ .seed (o, tk, mu) ∧ Cell.seed (σ x.2.1, x.2) ≠ .coins (o, tk, mu) :=
        fun tk e o mu => ⟨fun c => hp.1.2 (by simp only [Cell.seed.injEq, Prod.mk.injEq] at c; rw [congrArg Prod.fst c.2]; exact e), by simp⟩
      have hU : U (.seed x) = U' (.seed (σ x.2.1, x.2)) := (congrFun t.1 _).trans (by simp [pull, hp.1.1])
      have tie (v : Cell.Ans Cn (.seed x)) : Tie σ (update U (.seed x) (some v)) (update U' (.seed (σ x.2.1, x.2)) (some v)) :=
        ⟨by rw [t.1, pull_seed hp.1.1], fresh_update t.2 hz v⟩
      rw [via_ask]
      show _ = (lazyT Cell.law (.ask (.seed (σ x.2.1, x.2)) fun v => (k v).via (route σ)) U').bind K'
      cases h : U' (.seed (σ x.2.1, x.2)) with
      | some v =>
        rw [lazyT_ask_some _ (hU.trans h), lazyT_ask_some _ h]
        exact ih v (hp.2 v) (hl v) U U' t
      | none =>
        rw [lazyT_ask_none _ (hU.trans h), lazyT_ask_none _ h, PMF.bind_bind, PMF.bind_bind]
        exact congrArg _ (funext fun v => ih v (hp.2 v) (hl v) _ _ (tie v))
    | coins x =>
      have hz : ∀ tk, σ tk = none → ∀ o mu, Cell.coins (σ x.2.1, x.2) ≠ .seed (o, tk, mu) ∧ Cell.coins (σ x.2.1, x.2) ≠ .coins (o, tk, mu) :=
        fun tk e o mu => ⟨by simp, fun c => hp.1.2 (by simp only [Cell.coins.injEq, Prod.mk.injEq] at c; rw [congrArg Prod.fst c.2]; exact e)⟩
      have hU : U (.coins x) = U' (.coins (σ x.2.1, x.2)) := (congrFun t.1 _).trans (by simp [pull, hp.1.1])
      have tie (v : Cell.Ans Cn (.coins x)) : Tie σ (update U (.coins x) (some v)) (update U' (.coins (σ x.2.1, x.2)) (some v)) :=
        ⟨by rw [t.1, pull_coins hp.1.1], fresh_update t.2 hz v⟩
      rw [via_ask]
      show _ = (lazyT Cell.law (.ask (.coins (σ x.2.1, x.2)) fun v => (k v).via (route σ)) U').bind K'
      cases h : U' (.coins (σ x.2.1, x.2)) with
      | some v =>
        rw [lazyT_ask_some _ (hU.trans h), lazyT_ask_some _ h]
        exact ih v (hp.2 v) (hl v) U U' t
      | none =>
        rw [lazyT_ask_none _ (hU.trans h), lazyT_ask_none _ h, PMF.bind_bind, PMF.bind_bind]
        exact congrArg _ (funext fun v => ih v (hp.2 v) (hl v) _ _ (tie v))
    | own x => exact hp.1.elim
    | dice x => exact hp.1.elim
end Rime.Mldsa87.Ideal.Stopping
