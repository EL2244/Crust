import Base.Dist

namespace Skel
open Dist

/-- Adaptive probabilistic programs with access to an oracle with queries `Q`, answers `A`. -/
inductive Prog (Q A : Type) (α : Type) : Type 1 where
  | ret : α → Prog Q A α
  | ask : Q → (A → Prog Q A α) → Prog Q A α
  | coin : {β : Type} → Dist β → (β → Prog Q A α) → Prog Q A α

/-- One step of a stateful challenger. -/
abbrev Step (σ Q A : Type) := σ → Q → Dist (A × σ)

/-- A challenger with a (possibly hidden) state and an initial distribution. -/
structure Sys (Q A : Type) : Type 1 where
  σ : Type
  init : Dist σ
  step : Step σ Q A

namespace Prog
variable {Q A Q' A' α β σ τ : Type}

/-- Joint distribution of the program's output and the challenger's final state. -/
def run (st : Step σ Q A) : Prog Q A α → σ → Dist (α × σ)
  | ret x, s => Dist.pure (x, s)
  | ask q k, s => (st s q).bind (fun r => run st (k r.1) r.2)
  | coin d k, s => d.bind (fun b => run st (k b) s)

/-- Distribution of the output against a system whose state stays hidden. -/
def out (T : Prog Q A α) (S : Sys Q A) : Dist α :=
  (S.init.bind (fun s => T.run S.step s)).map Prod.fst

def bind : Prog Q A α → (α → Prog Q A β) → Prog Q A β
  | ret x, f => f x
  | ask q k, f => ask q (fun a => (k a).bind f)
  | coin d k, f => coin d (fun b => (k b).bind f)

def map (f : α → β) (T : Prog Q A α) : Prog Q A β := T.bind (fun x => ret (f x))

theorem E_run_bind (st : Step σ Q A) (T : Prog Q A α) (f : α → Prog Q A β) (s : σ)
    (g : β × σ → Rat) :
    ((T.bind f).run st s).E g = (T.run st s).E (fun r => ((f r.1).run st r.2).E g) := by
  induction T generalizing s with
  | ret x => simp [bind, run]
  | ask q k ih => simp only [bind, run, E_bind]; exact E_congr _ (fun r => ih r.1 r.2)
  | coin d k ih => simp only [bind, run, E_bind]; exact E_congr _ (fun b => ih b s)

theorem E_run_map (st : Step σ Q A) (T : Prog Q A α) (f : α → β) (s : σ) (g : β × σ → Rat) :
    ((T.map f).run st s).E g = (T.run st s).E (fun r => g (f r.1, r.2)) := by
  unfold map; rw [E_run_bind]; simp [run]

/-- Answer each query of `T` by a stateful program over a lower interface (a reduction's wrapper). -/
def via (impl : τ → Q → Prog Q' A' (A × τ)) : Prog Q A α → τ → Prog Q' A' (α × τ)
  | ret x, t => ret (x, t)
  | ask q k, t => (impl t q).bind (fun r => via impl (k r.1) r.2)
  | coin d k, t => coin d (fun b => via impl (k b) t)

/-- The challenger obtained by putting a wrapper on top of a lower challenger. -/
def wrap (impl : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') : Step (τ × σ) Q A :=
  fun s q => ((impl s.1 q).run st s.2).map (fun r => (r.1.1, (r.1.2, r.2)))

theorem E_run_via (impl : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') (T : Prog Q A α)
    (t : τ) (s : σ) (g : α × (τ × σ) → Rat) :
    ((T.via impl t).run st s).E (fun r => g (r.1.1, (r.1.2, r.2)))
      = (T.run (wrap impl st) (t, s)).E g := by
  induction T generalizing t s with
  | ret x => simp [via, run]
  | ask q k ih =>
    simp only [via, run, E_run_bind, E_bind, wrap, E_map]
    exact E_congr _ (fun r => ih r.1.1 r.1.2 r.2)
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ (fun b => ih b t s)

/-- Along every path the costs of the queries add up to at most `n` (a cap of the proof). -/
def Budget (c : Q → Nat) : Prog Q A α → Nat → Prop
  | ret _, _ => True
  | ask q k, n => c q ≤ n ∧ ∀ a, Budget c (k a) (n - c q)
  | coin d k, n => ∀ b, d.Supp b → Budget c (k b) n

theorem Budget.mono {c : Q → Nat} {T : Prog Q A α} {n m : Nat} (h : Budget c T n) (hnm : n ≤ m) :
    Budget c T m := by
  induction T generalizing n m with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans h.1 hnm, fun a => ih a (h.2 a) (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) hnm

theorem run_congr {st st' : Step σ Q A} (h : ∀ s q, Eqv (st s q) (st' s q)) (T : Prog Q A α)
    (s : σ) : Eqv (T.run st s) (T.run st' s) := by
  induction T generalizing s with
  | ret x => exact Eqv.refl _
  | ask q k ih => exact bind_congr (h s q) (fun r => ih r.1 r.2)
  | coin d k ih => exact bind_congr (Eqv.refl d) (fun b => ih b s)

theorem run_sim {σ' : Type} {st : Step σ Q A} {st' : Step σ' Q A} (Rel : σ → σ' → Prop)
    (hstep : ∀ s s' q, Rel s s' → ∀ (f : A × σ → Rat) (f' : A × σ' → Rat),
      (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) →
      (st s q).E f ≤ (st' s' q).E f')
    (T : Prog Q A α) (s : σ) (s' : σ') (h : Rel s s') (g : α × σ → Rat) (g' : α × σ' → Rat)
    (hg : ∀ x t t', Rel t t' → g (x, t) ≤ g' (x, t')) (hg' : ∀ r, 0 ≤ g' r) :
    (T.run st s).E g ≤ (T.run st' s').E g' := by
  induction T generalizing s s' with
  | ret x => simp only [run, E_pure]; exact hg x s s' h
  | ask q k ih =>
    simp only [run, E_bind]
    exact hstep s s' q h _ _ (fun a t t' ht => ih a t t' ht) (fun r => E_nonneg _ hg')
  | coin d k ih => simp only [run, E_bind]; exact E_mono _ (fun b => ih b s s' h)

end Prog

end Skel

namespace Skel
open Dist Prog

variable {Q A α σ : Type}

structure StateMap (S' S : Sys Q A) (φ : S'.σ → S.σ) : Prop where
  init : ∀ G, S.init.E G = S'.init.E (fun s => G (φ s))
  step : ∀ s q G, (S.step (φ s) q).E G = (S'.step s q).E (fun r => G (r.1, φ r.2))

theorem StateMap.run {S' S : Sys Q A} {φ} (H : StateMap S' S φ) (T : Prog Q A α) (s : S'.σ)
    (g : α → Rat) :
    (T.run S.step (φ s)).E (fun r => g r.1) = (T.run S'.step s).E (fun r => g r.1) := by
  induction T generalizing s with
  | ret x => simp [Prog.run]
  | ask q k ih => simp only [Prog.run, E_bind]; rw [H.step]; exact E_congr _ (fun r => ih r.1 r.2)
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_congr _ (fun b => ih b s)

theorem StateMap.out {S' S : Sys Q A} {φ} (H : StateMap S' S φ) (T : Prog Q A α) :
    Eqv (T.out S) (T.out S') := fun g => by
  simp only [Prog.out, E_map, E_bind]; rw [H.init]; exact E_congr _ (fun s => H.run T s g)

/-- n independent draws. -/
def iid (d : Dist σ) : Nat → Dist (List σ)
  | 0 => Dist.pure []
  | n + 1 => d.bind (fun s => (iid d n).map (fun l => s :: l))

/-- P ≤ S + δ for every adaptive program. -/
def SysClose (δ : Rat) (P S : Sys Q A) : Prop :=
  ∀ (α : Type) (T : Prog Q A α), Close δ (T.out P) (T.out S)

end Skel

namespace Skel
open Dist Prog

abbrev Table (X Y : Type) := List (X × Y)

variable {X Y α : Type} [DecidableEq X]

/-- First entry of the table at `x`. -/
def look : Table X Y → X → Option Y
  | [], _ => none
  | (x', y) :: τ, x => if x' = x then some y else look τ x

/-- The lazily sampled random oracle with outputs uniform on `uY`. -/
def lazy (uY : List Y) : Step (Table X Y) X Y := fun τ x =>
  match look τ x with
  | some y => Dist.pure (y, τ)
  | none => (unif uY).map (fun y => (y, (x, y) :: τ))

theorem E_lazy_some {uY : List Y} {τ : Table X Y} {x : X} {y : Y} (h : look τ x = some y)
    (g : Y × Table X Y → Rat) : (lazy uY τ x).E g = g (y, τ) := by simp [lazy, h]

theorem E_lazy_none {uY : List Y} {τ : Table X Y} {x : X} (h : look τ x = none)
    (g : Y × Table X Y → Rat) :
    (lazy uY τ x).E g = (unif uY).E (fun y => g (y, (x, y) :: τ)) := by simp [lazy, h]

theorem run_lazy_congr (uY : List Y) (T : Prog X Y α) (τ τ' : Table X Y)
    (h : ∀ x, look τ x = look τ' x) (g : α → Rat) :
    (T.run (lazy uY) τ).E (fun r => g r.1) = (T.run (lazy uY) τ').E (fun r => g r.1) := by
  induction T generalizing τ τ' with
  | ret x => simp [run]
  | ask x k ih =>
    simp only [run, E_bind]
    cases hx : look τ x with
    | some y => rw [E_lazy_some hx, E_lazy_some (h x ▸ hx)]; exact ih y τ τ' h
    | none =>
      rw [E_lazy_none hx, E_lazy_none (h x ▸ hx)]
      exact E_congr _ (fun y => ih y _ _ (fun z => by simp only [look, h z]))
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ (fun b => ih b τ τ' h)

theorem run_lazy_presample {uY : List Y} (hY : uY ≠ []) (T : Prog X Y α) (τ : Table X Y) (x₀ : X)
    (g : α → Rat) :
    (T.run (lazy uY) τ).E (fun r => g r.1)
      = (lazy uY τ x₀).E (fun r₀ => (T.run (lazy uY) r₀.2).E (fun r => g r.1)) := by
  cases h₀ : look τ x₀ with
  | some y => rw [E_lazy_some h₀]
  | none =>
    rw [E_lazy_none h₀]
    induction T generalizing τ with
    | ret x => simp only [run, E_pure]; rw [E_const, mass_unif hY]; simp
    | ask x k ih =>
      simp only [run, E_bind]
      by_cases e : x₀ = x
      · subst e
        rw [E_lazy_none h₀]
        exact E_congr _ (fun y => by rw [E_lazy_some (y := y) (by simp [look])])
      · have hl : ∀ y, look ((x₀, y) :: τ) x = look τ x := fun y => by simp [look, e]
        cases hx : look τ x with
        | some y =>
          rw [E_lazy_some hx, ih y τ h₀]
          exact E_congr _ (fun y₀ => by rw [E_lazy_some ((hl y₀).trans hx)])
        | none =>
          rw [E_lazy_none hx]
          have h1 : ∀ y, look ((x, y) :: τ) x₀ = none := fun y => by
            have : ¬ x = x₀ := fun z => e z.symm
            simp [look, this, h₀]
          rw [E_congr _ (fun y => ih y _ (h1 y)), E_comm]
          apply E_congr; intro y₀
          rw [E_lazy_none ((hl y₀).trans hx)]
          apply E_congr; intro y
          apply run_lazy_congr
          intro z
          by_cases a : x₀ = z <;> by_cases b : x = z <;> simp [look, a, b]
          exact absurd (a.trans b.symm) e
    | coin d k ih =>
      simp only [run, E_bind]; rw [E_comm]; exact E_congr _ (fun b => ih b τ h₀)

end Skel

namespace Skel
open Dist

section prod
variable {J Ev : Type} [DecidableEq J]

def setAt {γ : Type} (e : J → γ) (j : J) (x : γ) : J → γ := fun j' => if j' = j then x else e j'

@[simp] theorem setAt_self {γ : Type} (e : J → γ) (j : J) (x : γ) : setAt e j x j = x := by
  simp [setAt]
theorem setAt_ne {γ : Type} (e : J → γ) {j j' : J} (x : γ) (h : j' ≠ j) : setAt e j x j' = e j' := by
  simp [setAt, h]
@[simp] theorem setAt_setAt {γ : Type} (e : J → γ) (j : J) (x y : γ) :
    setAt (setAt e j x) j y = setAt e j y := by
  funext j'; unfold setAt; split <;> rfl
theorem setAt_comm {γ : Type} (e : J → γ) {j j' : J} (h : j ≠ j') (x y : γ) :
    setAt (setAt e j x) j' y = setAt (setAt e j' y) j x := by
  funext i; unfold setAt
  by_cases a : i = j' <;> by_cases b : i = j <;> simp [a, b]
  · exact absurd (b.symm.trans a) h
  · intro e; exact absurd e.symm h
  · intro e; exact absurd e h

/-- Entry j drawn from `k j`, independently, for each j in the list. -/
def prodF (k : J → Dist Ev) (e₀ : J → Ev) : List J → Dist (J → Ev)
  | [] => Dist.pure e₀
  | j :: u => (k j).bind (fun x => (prodF k e₀ u).map (fun e => setAt e j x))

theorem prodF_congr {k k' : J → Dist Ev} (e₀ : J → Ev) {u : List J}
    (h : ∀ j ∈ u, Eqv (k j) (k' j)) : Eqv (prodF k e₀ u) (prodF k' e₀ u) := by
  induction u with
  | nil => exact Eqv.refl _
  | cons j u ih =>
    intro G
    simp only [prodF, E_bind, E_map]
    rw [h j (by simp)]
    exact E_congr _ (fun x => ih (fun i hi => h i (by simp [hi])) _)

theorem prodF_mass {k : J → Dist Ev} (e₀ : J → Ev) (h : ∀ j, (k j).mass = 1) (u : List J) :
    (prodF k e₀ u).mass = 1 := by
  induction u with
  | nil => simp [prodF, mass]
  | cons j u ih =>
    unfold mass at *
    simp only [prodF, E_bind, E_map, ih]; exact h j

theorem prodF_supp {k : J → Dist Ev} {e₀ : J → Ev} {u : List J} {e : J → Ev}
    (h : (prodF k e₀ u).Supp e) : ∀ j ∈ u, (k j).Supp (e j) := by
  induction u generalizing e with
  | nil => simp
  | cons i u ih =>
    obtain ⟨x, hx, h⟩ := supp_bind h
    obtain ⟨e', he', rfl⟩ := supp_map h
    intro j hj
    by_cases a : j = i
    · subst a; rw [setAt_self]; exact hx
    · rw [setAt_ne _ _ a]
      rcases List.mem_cons.mp hj with b | b
      · exact absurd b a
      · exact ih he' j b

theorem prodF_extract (k : J → Dist Ev) (e₀ : J → Ev) {u : List J} (hn : u.Nodup) {j : J}
    (hj : j ∈ u) (x₀ : Ev) (G : (J → Ev) → Rat) :
    (prodF k e₀ u).E G = (k j).E (fun x =>
      (prodF (setAt k j (Dist.pure x₀)) e₀ u).E (fun e => G (setAt e j x))) := by
  induction u generalizing G with
  | nil => simp at hj
  | cons i u ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases e : j = i
    · subst e
      simp only [prodF, E_bind, E_map, setAt_self, E_pure, setAt_setAt]
      exact E_congr _ (fun x => prodF_congr e₀ (fun i hi => by
        rw [setAt_ne _ _ (fun e : i = j => hn'.1 (e ▸ hi))]; exact Eqv.refl _) _)
    · have hj' : j ∈ u := by
        rcases List.mem_cons.mp hj with a | a
        · exact absurd a e
        · exact a
      simp only [prodF, E_bind, E_map, setAt_ne _ _ (Ne.symm e)]
      rw [E_congr _ (fun x => ih hn'.2 hj' _), E_comm]
      exact E_congr _ (fun x => E_congr _ (fun y => E_congr _ (fun z => by rw [setAt_comm _ e])))

end prod
end Skel

namespace Skel
open Prog

theorem Prog.Budget.bind {Q A α β : Type} {c : Q → Nat} {T : Prog Q A α} {f : α → Prog Q A β}
    {n m : Nat} (h : Budget c T n) (hf : ∀ x, Budget c (f x) m) : Budget c (T.bind f) (n + m) := by
  induction T generalizing n with
  | ret x => exact (hf x).mono (by omega)
  | ask q k ih =>
    refine ⟨Nat.le_trans h.1 (by omega), fun a => ?_⟩
    have := ih a (h.2 a)
    have h1 := h.1
    exact this.mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb)

end Skel

namespace Skel
open Prog

theorem Prog.Budget.via {Q A Q' A' α τ : Type} {c : Q → Nat} {c' : Q' → Nat}
    {impl : τ → Q → Prog Q' A' (A × τ)} (hi : ∀ t q, Budget c' (impl t q) (c q))
    {T : Prog Q A α} {n : Nat} (h : Budget c T n) (t : τ) : Budget c' (T.via impl t) n := by
  induction T generalizing n t with
  | ret x => trivial
  | ask q k ih =>
    have a := h.1
    exact ((hi t q).bind (fun r => ih r.1 (h.2 r.1) r.2)).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) t

end Skel

namespace Skel
open Dist Prog

theorem Prog.run_map {Q A α ρ ρ' : Type} {st : Step ρ Q A} {st' : Step ρ' Q A} (φ : ρ → ρ')
    (h : ∀ s q G, (st' (φ s) q).E G = (st s q).E (fun r => G (r.1, φ r.2)))
    (T : Prog Q A α) (s : ρ) (G : α × ρ' → Rat) :
    (T.run st' (φ s)).E G = (T.run st s).E (fun r => G (r.1, φ r.2)) := by
  induction T generalizing s with
  | ret x => simp [run]
  | ask q k ih => simp only [run, E_bind]; rw [h]; exact E_congr _ (fun r => ih r.1 r.2)
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ (fun b => ih b s)

end Skel

namespace Skel
open Dist Prog

theorem iid_length {γ : Type} (d : Dist γ) (n : Nat) {l : List γ} (h : (iid d n).Supp l) :
    l.length = n := by
  induction n generalizing l with
  | zero => rw [supp_pure h]; rfl
  | succ n ih =>
    obtain ⟨x, _, h⟩ := supp_bind h
    obtain ⟨l', hl, rfl⟩ := supp_map h
    simp [ih hl]

theorem iid_resample {γ : Type} {d : Dist γ} (hd : d.mass = 1) (n j : Nat) (hj : j < n)
    (G : List γ → Rat) : (iid d n).E G = d.E (fun x => (iid d n).E (fun l => G (l.set j x))) := by
  induction n generalizing j G with
  | zero => omega
  | succ n ih =>
    simp only [iid, E_bind, E_map]
    cases j with
    | zero =>
      apply E_congr; intro x
      simp only [List.set_cons_zero]; rw [E_const, hd]; simp
    | succ j =>
      simp only [List.set_cons_succ]
      rw [E_comm d d]
      exact E_congr _ (fun y => ih j (by omega) _)

theorem Prog.Budget.scale {Q A α : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (m : Nat)
    (h : Budget c T n) : Budget (fun q => m * c q) T (m * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih =>
    exact ⟨Nat.mul_le_mul_left _ h.1, fun a => by rw [← Nat.mul_sub]; exact ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)

/-- Abort. -/
def Prog.fail {Q A α : Type} : Prog Q A α := .coin (Dist.zero : Dist Empty) Empty.elim

@[simp] theorem E_run_fail {Q A α ρ : Type} (st : Step ρ Q A) (s : ρ) (g : α × ρ → Rat) :
    ((Prog.fail : Prog Q A α).run st s).E g = 0 := by simp [Prog.fail, run]

theorem budget_fail {Q A α : Type} (c : Q → Nat) (n : Nat) : Budget c (Prog.fail : Prog Q A α) n :=
  fun b _ => b.elim

end Skel
