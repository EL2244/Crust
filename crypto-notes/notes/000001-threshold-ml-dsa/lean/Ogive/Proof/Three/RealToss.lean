import Ogive.Proof.Plan.ThreeSteps
import Ogive.Proof.Shared.Countable
import AllLive.Proof.Tools.Leaves
import Common.Tools.Prog
import Common.Hops.Proof.On
/-! # The real game on cells, where the second toss of a pool is a cell -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Function Common Common.Hop AllLive.Proof
open scoped ENNReal
variable {Γ : Setting} {α : Type}

theorem upd_ne {ι : Type} {β : ι → Type} {d : DecidableEq ι} {a b : ι} (h : a ≠ b) (v : β b) (f : (i : ι) → β i) : update f b v a = f a := update_of_ne h v f
theorem upd_self {ι : Type} {β : ι → Type} {d : DecidableEq ι} (a : ι) (v : β a) (f : (i : ι) → β i) : update f a v a = v := update_self a v f
theorem on_le_lazy {I Q Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool} (Rel : σ → Tab V → τ → Tab V' → Prop)
    (first : ∀ (F : _ → ℝ≥0∞) (F' : _ → ℝ≥0∞), (∀ i s T t T', Rel s T t T' → F ((i, s), T) ≤ F' ((i, t), T')) →
      avg (lazyT ν f fun _ => none) F ≤ avg (lazyT ν' f' fun _ => none) F')
    (step : ∀ x s T t T' (F : _ → ℝ≥0∞) (F' : _ → ℝ≥0∞), Rel s T t T' → (∀ r s T t T', Rel s T t T' → F ((r, s), T) ≤ F' ((r, t), T')) →
      avg (lazyT ν (h x s) T) F ≤ avg (lazyT ν' (h' x t) T') F')
    (last : ∀ a s T t T', Rel s T t T' → avg (lazyT ν (l a s) T) (fun y => indB y.1) ≤ avg (lazyT ν' (l' a t) T') fun y => indB y.1) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν' f' h' l').chance A := by
  refine chance_le _ _ (fun s t => Rel s.1 s.2 t.1 t.2) (fun F F' le => ?_) (fun x s t F F' r le => ?_) (fun a s t r => ?_) A
  · simp only [Game.on, raise_lower]; exact first _ _ fun i s T t T' r => le i (s, T) (t, T') r
  · simp only [Game.law, Game.on, raise_lower]; 
    exact (avg_map ..).trans_le ((step x _ _ _ _ _ _ r fun y s T t T' r => le y (s, T) (t, T') r).trans_eq (avg_map ..).symm)
  · simp only [Game.fin, Game.on, raise_lower]; rw [← avg_true, ← avg_true, lazy_eq_map, lazy_eq_map, avg_map, avg_map]; exact last a _ _ _ _ r
abbrev Left (Γ : Setting) := (Rho × Mat) × Option Pair × State Γ
def first₀ : Three.Code Γ ((Rho × Mat) × Left Γ) := do let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, State.start)
def host₀ : (x : Ora .three Γ ⊕ Move Γ) → Left Γ → Three.Code Γ (Reply Γ x × Left Γ)
  | .inl z, σ => (·, σ) <$> z.answer
  | .inr m, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> Three.answer a x m σ
def last₀ (o : Forgery) (s : Left Γ) : Three.Code Γ Bool := s.2.2.key.elim (pure false) fun k => wins Unopened (.of s.1 (vector s.1.2 k)) s.2.2.log o
theorem game_eq : game (Γ := Γ) Unopened = .on Ora.law first₀ host₀ last₀ := by
  unfold game; congr 1
/-- Code on the oracles, as code on cells. -/
def up (p : Three.Code Γ α) : L Γ α := p.via fun z => cell (.ora z)
/-- The state after a toss. -/
def tossed (σ : State Γ) (pid : Hash) (P : Making Γ) (named : Named Γ) (toss : Hash) : State Γ :=
  { σ with making := update σ.making pid (some { P with tossed := some (toss, named) }), attempts := σ.attempts + P.J }
def host₁ : (x : Ora .three Γ ⊕ Move Γ) → Left Γ → L Γ (Reply Γ x × Left Γ)
  | .inr (.toss pid named), (a, x, σ) => ((σ.making pid).filter fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa).elim (pure (none, a, x, σ)) fun P =>
      (fun toss : Hash => (some toss, a, x, tossed σ pid P named toss)) <$> cell (.toss pid)
  | x, s => up (host₀ x s)

theorem up_lazy {P : α → Prop} (p : Three.Code Γ α) (hp : Leaves P p) (T : Tab (Ora.Ans (f := .three) (Γ := Γ))) (T' : Tab (Cell.Ans (Γ := Γ)))
    (F : α × _ → ℝ≥0∞) (F' : α × _ → ℝ≥0∞) (same : ∀ z, T' (.ora z) = T z)
    (le : ∀ a U U', P a → (∀ z, U' (.ora z) = U z) → (∀ pid, U' (.toss pid) = T' (.toss pid)) → F (a, U) ≤ F' (a, U')) :
    avg (lazyT Ora.law p T) F ≤ avg (lazyT (Cell.law false) (up p) T') F' := by
  induction p generalizing T T' with
  | ret a => exact (avg_pure ..).trans_le ((le a T T' hp same fun _ => rfl).trans_eq (avg_pure ..).symm)
  | draw q k ih =>
    refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun b _ => ih b (hp b) T T' same le) (avg_bind ..).symm)
  | ask z k ih =>
    show _ ≤ avg (lazyT _ (.ask (Cell.ora z) fun y => up (k y)) T') F'
    cases h : T z with
    | some y => rw [lazyT_ask_some k h, lazyT_ask_some _ ((same z).trans h)]; exact ih y (hp y) T T' same le
    | none =>
      rw [lazyT_ask_none k h, lazyT_ask_none _ ((same z).trans h), avg_bind, avg_bind]
      refine avg_le_avg fun y _ => ih y (hp y) _ _ (fun z' => ?_) fun a U U' pa s t => le a U U' pa s fun pid => (t pid).trans (update_of_ne (by simp) ..)
      by_cases e : z' = z
      · subst e; simp only [update_self]
      · rw [upd_ne (by simpa using e), upd_ne e]; exact same z'
theorem leaves_true {Z : Type} {V : Z → Type} (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih | ask _ _ ih => exact ih
/-- The pool was tossed. -/
def Tossed (σ : State Γ) (pid : Hash) : Prop := ∃ P, σ.making pid = some P ∧ P.tossed.isSome
theorem answer_tossed (a x) (m : Move Γ) (σ : State Γ) : Leaves (fun r => ∀ pid, Tossed σ pid → Tossed r.2 pid) (Three.answer a x m σ) := by
  have at' {β : Type} (i) (step : Keeper Γ → Three.Code Γ (β × Keeper Γ)) : Leaves (fun r => ∀ pid, Tossed σ pid → Tossed r.2 pid) (σ.at i step) :=
    leaves_map' _ fun _ _ h => h
  cases m with
  | deal rest => show ∀ pid, _ → Tossed (Prod.snd (ite _ _ _)) pid; split_ifs <;> exact fun _ h => h
  | pool S J J' =>
    simp only [Three.answer]; split_ifs
    · refine leaves_map' _ fun pid pid' ⟨P, h, t⟩ => ⟨P, ?_, t⟩
      by_cases e : pid' = pid
      · subst e; dsimp only; rw [update_self, h]; rfl
      · dsimp only; rw [update_of_ne e, h]
    · exact fun _ h => h
  | toss pid named =>
    simp only [Three.answer]
    cases (σ.making pid).filter _ with
    | none => exact fun _ h => h
    | some P =>
      refine leaves_map' _ fun toss pid' ⟨P', h, t⟩ => ?_
      by_cases e : pid' = pid
      · subst e; exact ⟨{ P with tossed := some (toss, named) }, by dsimp only; rw [update_self], rfl⟩
      · exact ⟨P', by dsimp only; rw [update_of_ne e, h], t⟩
  | keep i pid => simp only [Three.answer]; refine leaves_ret' ?_; split <;> [split_ifs; skip] <;> exact fun _ h => h
  | commit | «open» | take | reclaim => simp only [Three.answer]; exact at' _ _
  | list i r =>
    refine leaves_then (P := fun y => ∀ z ∈ y, z.2.making = σ.making) ?_ fun y h pid t => ?_
    · refine leaves_bind' fun y => ?_
      cases y with
      | none => exact fun _ h => nomatch h
      | some k => refine leaves_bind' fun y => ?_; cases y <;> intro z h <;> cases h; rfl
    · cases y with
      | none => exact t
      | some y => unfold Tossed at t ⊢; rwa [← h y rfl] at t
  | score | release => simp only [Three.answer]; cases σ.key with
    | none => exact fun _ h => h
    | some s => simp only [Option.elim_some]; exact at' _ _
theorem toss_cell (𝒜 : Adversary Γ) : (game Unopened).chance 𝒜 ≤ (Game.on (Cell.law false) (up first₀) host₁ fun o s => up (last₀ o s)).chance 𝒜 := by
  rw [game_eq]
  refine on_le_lazy (fun s T t T' => s = t ∧ (∀ z, T' (.ora z) = T z) ∧ ∀ pid, (T' (.toss pid)).isSome → Tossed s.2.2 pid) ?_ ?_ ?_ 𝒜
  · exact fun F F' le => up_lazy (P := fun _ => True) _ (leaves_true _) _ _ _ _ (fun _ => rfl)
      fun a U U' _ s t => le _ _ _ _ _ ⟨rfl, s, fun pid h => by rw [t] at h; cases h⟩
  · rintro x s T _ T' F F' ⟨rfl, same, old⟩ le
    have other (h : host₁ x s = up (host₀ x s)) : avg (lazyT Ora.law (host₀ x s) T) F ≤ avg (lazyT (Cell.law false) (host₁ x s) T') F' := by
      rw [h]
      refine up_lazy (P := fun r => ∀ pid, Tossed s.2.2 pid → Tossed r.2.2.2 pid) _ ?_ _ _ _ _ same
        fun a U U' p s t => le _ _ _ _ _ ⟨rfl, s, fun pid h => p pid (old pid (t pid ▸ h))⟩
      rcases x with z | m
      · exact leaves_map' _ fun _ _ h => h
      · exact leaves_then (answer_tossed ..) fun _ h => h
    rcases x with z | m
    · exact other rfl
    obtain ⟨a, x, σ⟩ := s
    cases m with
    | toss pid named =>
      simp only [host₀, host₁, Three.answer]
      cases h : (σ.making pid).filter _ with
      | none => exact (avg_pure ..).trans_le ((le _ _ _ _ _ ⟨rfl, same, old⟩).trans_eq (avg_pure ..).symm)
      | some P =>
        obtain ⟨hP, c⟩ := Option.filter_eq_some_iff.1 h
        have new : T' (.toss pid) = none := Option.not_isSome_iff_eq_none.1 fun y => by
          obtain ⟨P', e, t⟩ := old pid y
          cases hP.symm.trans e; simp [Option.isSome_iff_ne_none.1 t] at c
        refine (avg_bind ..).trans_le (le_of_le_of_eq ?_ (congrArg (avg · _) (lazyT_ask_none _ new)).symm)
        rw [avg_bind]
        refine avg_le_avg fun y _ => (avg_pure ..).trans_le ((le (some y) (a, x, tossed σ pid P named y) T _ (update T' (.toss pid) (some y))
          ⟨rfl, fun z => (upd_ne (by simp) ..).trans (same z), fun pid' h => ?_⟩).trans_eq (avg_pure ..).symm)
        by_cases e : pid' = pid
        · subst e; exact ⟨{ P with tossed := some (y, named) }, by dsimp only [tossed]; rw [update_self], rfl⟩
        · rw [upd_ne (by simpa using e)] at h
          obtain ⟨P', e', t⟩ := old pid' h; exact ⟨P', by dsimp only [tossed]; rw [update_of_ne e]; exact e', t⟩
    | _ => exact other rfl
  · rintro o s T _ T' ⟨rfl, same, _⟩
    exact up_lazy (P := fun _ => True) _ (leaves_true _) _ _ _ _ same fun _ _ _ _ _ _ => le_rfl
end Ogive.Three.Proof.RealStep
