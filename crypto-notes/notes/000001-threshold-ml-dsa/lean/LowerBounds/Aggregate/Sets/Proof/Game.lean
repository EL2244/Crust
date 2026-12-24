import LowerBounds.Aggregate.Sets.Statement.Game
import LowerBounds.Aggregate.Sets.Proof.Late
/-! # The forger as a program repeats the redirected run -/
noncomputable section
namespace LowerBounds.Aggregate.Sets
open Classical Function Finset

namespace Step
variable {A D W C O O' : Type} (H : D × W → C) (μ : A → D)
/-- The result of a move. -/
def eval : Step A D W C O → O
  | ret o => o
  | hash x k => (k (H x)).eval
  | digest a k => (k (μ a)).eval

theorem eval_andThen (p : Step A D W C O) (f : O → Run A D W C O') : (p.andThen f).eval H μ = (f (p.eval H μ)).eval H μ := by
  induction p with
  | ret o => rfl
  | hash x k ih => exact ih _
  | digest a k ih => exact ih _

theorem pinned_andThen (x : D × W) (y : C) (p : Step A D W C O) (f : O → Run A D W C O') :
    (p.andThen f).pinned H μ x y = (f (p.eval H μ)).pinned H μ x y := by
  induction p with
  | ret o => rfl
  | hash x' k ih => rw [andThen, Run.pinned, if_neg fun h => Bool.noConfusion h.1]; exact ih _
  | digest a k ih => exact ih _

theorem redirect_andThen {S M : Type} (μ : S × M → D) (m m' : M) (p : Step (S × M) D W C O)
    (f : O → Run (S × M) D W C O') (log : List S) (t : ℕ) :
    redirect H μ m m' (p.andThen f) log t = redirect H μ m m' (f (p.eval H μ)) log t := by
  induction p with
  | ret o => rfl
  | hash x k ih => rw [andThen, redirect]; exact ih _
  | digest a k ih => rw [andThen, redirect, if_neg fun h => Bool.noConfusion h.1]; exact ih _
end Step

namespace Side
variable {A D W C I J O O' Hs : Type} (honest : Hs → I → Step A D W C (J × Hs)) (H : D × W → C) (μ : A → D)

theorem eval_pin (x : D × W) (y : C) (g : O → O') (c : Side A D W C I J O) : ∀ h,
    ((c.pin x y g).play honest h).eval H μ = Prod.map g id ((c.play honest h).pinned H μ x y) := by
  induction c with
  | ret o => exact fun _ => rfl
  | hash x' k ih =>
    intro h
    rw [pin, play, Run.pinned]
    by_cases e : x' = x
    · rw [if_pos e, if_pos ⟨rfl, e⟩]; exact ih _ _
    · rw [if_neg e, if_neg fun a => e a.2]; exact ih _ _
  | digest a k ih => exact fun _ => ih _ _
  | send i k ih => intro h; rw [pin, play, play, Step.eval_andThen, Step.pinned_andThen]; exact ih _ _

theorem Within.mono (c : Side A D W C I J O) : ∀ {q q' r : ℕ}, c.Within q r → q ≤ q' → c.Within q' r := by
  induction c with
  | ret o => exact fun _ _ => trivial
  | hash x k ih => exact fun h e => ⟨h.1.trans_le e, fun c => ih c (h.2 c) (Nat.sub_le_sub_right e 1)⟩
  | digest a k ih => exact fun h e => ⟨h.1.trans_le e, fun d => ih d (h.2 d) (Nat.sub_le_sub_right e 1)⟩
  | send i k ih => exact fun h e => ⟨h.1, fun j => ih j (h.2 j) e⟩

theorem Within.pin (x : D × W) (y : C) (g : O → O') (c : Side A D W C I J O) :
    ∀ {q r : ℕ}, c.Within q r → (c.pin x y g).Within q r := by
  induction c with
  | ret o => exact fun _ => trivial
  | hash x' k ih =>
    intro q r h
    rw [Side.pin]
    split_ifs
    · exact Within.mono _ (ih _ (h.2 y)) (Nat.sub_le _ _)
    · exact ⟨h.1, fun c => ih c (h.2 c)⟩
  | digest a k ih => exact fun h => ⟨h.1, fun d => ih d (h.2 d)⟩
  | send i k ih => exact fun h => ⟨h.1, fun j => ih j (h.2 j)⟩
end Side

variable {S M D W C I J O Sig Hs : Type} (output : O → S → Option Sig) (m m' : M)

theorem forger_eval (honest : Hs → I → Step (S × M) D W C (J × Hs)) (H : D × W → C) (μ : S × M → D)
    (c : Side (S × M) D W C I J O) {s : S} {w : W} : ∀ h (log : List S) t,
    (redirect H μ m m' (c.play honest h) log t).2 = some (s, w) →
    ((forger output m m' c (log.map fun s => (s, μ (s, m))) t).play honest h).eval H μ =
      Prod.map (fun o => (output o s).map fun σ => (s, m', σ)) id (redirect H μ m m' (c.play honest h) log t).1 := by
  induction c with
  | ret o => exact fun _ _ _ e => nomatch e
  | send i k ih =>
    intro h log t
    rw [forger, Side.play, Side.play, Step.eval_andThen, Step.redirect_andThen]
    exact ih _ _ _ _
  | digest a k ih =>
    intro h log t
    rw [forger, Side.play, Side.play, Run.eval, redirect]
    by_cases e : a.2 = m
    · rw [if_pos e, if_pos ⟨rfl, e⟩, show μ a = μ (a.1, m) by rw [← e]]
      exact ih _ _ (a.1 :: log) _
    · rw [if_neg e, if_neg fun x => e x.2]
      exact ih _ _ _ _
  | hash x k ih =>
    intro h log t
    cases t with
    | succ t => rw [forger, Side.play, Side.play, Run.eval, redirect]; exact ih _ _ _ _
    | zero =>
      rw [forger, Side.play, redirect, List.find?_map]
      have e : ((fun p : S × D => decide (p.2 = x.1)) ∘ fun s => (s, μ (s, m))) = fun s => decide (μ (s, m) = x.1) := rfl
      rw [e]
      cases log.find? fun s => decide (μ (s, m) = x.1) with
      | none => exact fun e => nomatch e
      | some s' =>
        intro e
        obtain rfl : s' = s := congrArg Prod.fst (Option.some.inj e)
        exact Side.eval_pin ..

theorem forger_within (c : Side (S × M) D W C I J O) :
    ∀ log t {q r : ℕ}, c.Within q r → (forger output m m' c log t).Within (q + 1) r := by
  induction c with
  | ret o => exact fun _ _ _ _ _ => trivial
  | send i k ih => exact fun _ _ _ _ h => ⟨h.1, fun j => ih j _ _ (h.2 j)⟩
  | digest a k ih =>
    exact fun _ _ q _ h => ⟨q.succ_pos, fun d => Side.Within.mono _ (ih d _ _ (h.2 d)) (by have := h.1; omega)⟩
  | hash x k ih =>
    intro log t q r h
    cases t with
    | succ t => exact ⟨q.succ_pos, fun c => Side.Within.mono _ (ih c _ _ (h.2 c)) (by have := h.1; omega)⟩
    | zero =>
      rw [forger]
      cases log.find? fun p => decide (p.2 = x.1) with
      | none => trivial
      | some p => exact ⟨q.succ_pos, fun d => ⟨h.1, fun c => Side.Within.pin _ _ _ _ (h.2 c)⟩⟩

theorem tied_holds : Tied := by
  intro S M D W C G F O P corrupt output msg pick t z ⟨s, w, h1, ⟨σ, h2, h3⟩, h4⟩
  have e := forger_eval output (msg z.g) (pick z.f) P.honest z.H z.μ _ _ [] t h1
  refine ⟨s, pick z.f, σ, w, (congrArg Prod.fst e).trans (congrArg (Option.map _) h2), h3, fun h => h4 ?_⟩
  exact (congrArg (fun r => pick z.f ∈ P.joined r.2) e).mp h

theorem cheap_holds : Cheap := fun output m m' c t _ _ h => forger_within output m m' c [] t h

theorem inGame_holds : InGame := by
  intro S M D W C G F O _ _ _ _ _ _ _ _ _ _ _ P corrupt output msg pick q₀ Q q n ε hm hp A h hB
  exact late_holds A msg pick q₀ Q q n ε hm hp ⟨h.before, h.session, h.corrupt, h.joined, h.verified, fun t ht =>
    le_trans (Pr_mono fun z hz => tied_holds P corrupt output msg pick t z hz) (hB t ht)⟩
end LowerBounds.Aggregate.Sets
