import Gyre.Async.Proof.Keys.EagerTape
import Gyre.Async.Proof.Keys.LevelRoute
import Gyre.Async.Proof.Keys.Run
open Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Base.Eager (mean_update valOn valOn_unif nextAt nextOn_congr Fresh)
open Common (mean ind mean_congr mean_comm)
open scoped ENNReal

structure Src where (H : Bytes → Common.Out) (t : ℕ → ℕ → ℕ → Fq) (β : ℕ → Blank) (ρ : ℕ → Vec 14 Bool)
def plainS (u : Public) (z : Src) : (x : Ask) → ISt → x.Reply × ISt
  | .hash x, g => (z.H x, g)
  | .commit κ c l x, g => (fun i => u.1.app (bits (z.ρ g.count)) i +
      if 256 ≤ i.1 then nth (x + l • (z.β κ).chunk c) (i - 256) else 0, { g with count := g.count + 1 })
  | .omega κ, g => ((z.β κ).ω, if κ ∈ g.order then g else { g with
      order := g.order ++ [κ], attempts := Function.update g.attempts κ fun _ => (prepare ((z.β κ).key u).A, 0)
      msgs := Function.update g.msgs κ [] })
  | .tee κ, g => (if κ ∈ g.order then ((z.β κ).key u).t else 0, g)
  | .step κ i, g => let r := nextOn z.H (z.t κ i) (g.attempts κ i).1 (g.attempts κ i).2
    (r.1, { g with attempts := Function.update g.attempts κ (Function.update (g.attempts κ) i r.2) })
  | .message κ i m, g => if κ ∈ g.order then match (g.attempts κ i).1 with
      | .ret (some rd) => let k := (z.β κ).key u
        let r := nextOn z.H (z.t κ i) (finish k.A k.t (z.β κ).s1 rd (Base.muOf z.H k m)) (g.attempts κ i).2
        (r.1, { g with attempts := Function.update g.attempts κ (Function.update (g.attempts κ) i r.2)
                       msgs := Function.update g.msgs κ (m :: g.msgs κ) })
      | _ => ([], g)
    else ([], g)
theorem plain_eq {L : Type} [Field L] [Algebra Fq L] {I : Idx L} (E : Env L) (ω : Ω I) :
    plain E ω = plainS E.u ⟨ω.H, ω.t, ω.β, ω.ρ⟩ := by
  funext x g
  cases x <;> rfl
def inner (u : Public) := many Level.outW u (fun _ => some (opened u.1)) none
def worldRest (u : Public) (p : Game.Sim Forgery) (test : Test) : Coin.P Bool := do
  let (f, g) ← p.serve (inner u) .init
  test Coin.call (g.order.filterMap fun κ => (g.blank κ).map fun b => (b.key u, (g.st κ).msgs)) f
theorem world_eq (Ex : Game.Rho → Arith.Mat) (𝒮 : User) (test : Test) (B : Com) : world (fun _ => some (opened B)) Ex 𝒮 test B =
    Coin.unif _ >>= fun h => worldRest (B, h, Ex) (𝒮 (B, h, Ex)) test := rfl

namespace Eager
variable {α : Type} {u : Public}
structure Alike (z z' : Src) (g : ISt) : Prop where
  (H : z.H = z'.H) (β : z.β = z'.β) (ρ : ∀ k, g.count ≤ k → z.ρ k = z'.ρ k)
  t : ∀ κ j w, (g.attempts κ j).2 ≤ w ∨ κ ∉ g.order → z.t κ j w = z'.t κ j w
theorem Alike.move {z z' : Src} {g : ISt} (e : Alike z z' g) (κ i : ℕ) (c : Attempt) (ms : ℕ → List Bytes) :
    nextOn z.H (z.t κ i) c (g.attempts κ i).2 = nextOn z'.H (z'.t κ i) c (g.attempts κ i).2 ∧
      Alike z z' ⟨g.order, g.count, Function.update g.attempts κ
        (Function.update (g.attempts κ) i (nextOn z'.H (z'.t κ i) c (g.attempts κ i).2).2), ms⟩ := by
  have h := nextOn_congr (H := z.H) c _ fun w hw => e.t κ i w (.inl hw)
  rw [← e.H]
  refine ⟨h.1, e.H, e.β, e.ρ, fun κ' j w hw => e.t κ' j w (hw.imp_left fun hw => ?_)⟩
  by_cases hκ : κ' = κ
  · subst hκ
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, ← h.1] at hw
      exact h.2.trans hw
    · simpa only [Function.update_self, Function.update_of_ne hj] using hw
  · simpa only [Function.update_of_ne hκ] using hw
theorem worth_congr (G : α → ISt → ℝ≥0∞) {z z' : Src} (p : Game.Sim α) :
    ∀ g, Alike z z' g → worth (plainS u z) G p g = worth (plainS u z') G p g := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | coin n c ih => exact fun g e => congrArg _ (funext fun i => ih i g e)
  | ask x c ih =>
    intro g e
    cases x with
    | hash y => simp only [worth, plainS, e.H]; exact ih _ g e
    | commit κ k l x =>
      simp only [worth, plainS, e.β, e.ρ _ le_rfl]
      exact ih _ _ ⟨e.H, e.β, fun k hk => e.ρ k (Nat.le_of_succ_le hk), e.t⟩
    | omega κ =>
      simp only [worth, plainS, e.β]
      split
      · exact ih _ g e
      · rename_i hκ
        refine ih _ _ ⟨e.H, e.β, e.ρ, fun κ' j w hw => e.t κ' j w ?_⟩
        by_cases h : κ' = κ
        · exact .inr (h ▸ hκ)
        · exact hw.imp (by simp only [Function.update_of_ne h]; exact id) fun h1 h2 => h1 (List.mem_append_left _ h2)
    | tee κ => simp only [worth, plainS, e.β]; exact ih _ g e
    | step κ i =>
      simp only [worth, plainS, (e.move κ i _ g.msgs).1]
      exact ih _ _ (e.move κ i _ g.msgs).2
    | message κ i m =>
      simp only [worth, plainS]
      split
      · split
        · simp only [(e.move κ i _ g.msgs).1, e.β]
          rw [show Base.muOf z.H = Base.muOf z'.H from congrArg _ e.H]
          exact ih _ _ (e.move κ i _ _).2
        · exact ih _ g e
      · exact ih _ g e

variable (H : Bytes → Common.Out) (T : Finset (ℕ × ℕ)) (K C : Finset ℕ)
def src (c : ℕ → Option Blank) (t : Tapes T) (β : K → Raw) (ρ : C → Vec 14 Bool) : Src :=
  ⟨H, fun κ i => read t (κ, i), fun κ => (c κ).getD (table K β κ).blank, fun k => if h : k ∈ C then ρ ⟨k, h⟩ else fun _ => false⟩
def avg (c : ℕ → Option Blank) (f : Src → ℝ≥0∞) : ℝ≥0∞ := mean (Common.unif (Tapes T)) fun t =>
  mean (Common.unif (K → Raw)) fun β => mean (Common.unif (C → Vec 14 Bool)) fun ρ => f (src H T K C c t β ρ)
variable {H T K C} {c : ℕ → Option Blank}
theorem avg_congr {f f' : Src → ℝ≥0∞} (h : ∀ z, z.H = H → (∀ κ b, c κ = some b → z.β κ = b) → f z = f' z) :
    avg H T K C c f = avg H T K C c f' :=
  mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ => h _ rfl fun κ b e => by simp only [src, e, Option.getD_some]
theorem avg_const (x : ℝ≥0∞) : avg H T K C c (fun _ => x) = x := by simp only [avg, mean_const]
theorem avg_mean {γ : Type} (μ : PMF γ) (f : Src → γ → ℝ≥0∞) :
    avg H T K C c (fun z => mean μ (f z)) = mean μ fun i => avg H T K C c (f · i) := by
  unfold avg
  refine Eq.trans ?_ (mean_comm _ _ _)
  refine mean_congr _ fun _ _ => Eq.trans ?_ (mean_comm _ _ _)
  exact mean_congr _ fun _ _ => mean_comm _ _ _
theorem avg_rho {k : ℕ} (hk : k ∈ C) (f : Src → ℝ≥0∞) : avg H T K C c f =
    mean (Common.unif (Vec 14 Bool)) fun r => avg H T K C c fun z => f { z with ρ := Function.update z.ρ k r } := by
  rw [← avg_mean]
  refine mean_congr _ fun t _ => mean_congr _ fun β _ => ?_
  rw [mean_update (⟨k, hk⟩ : C), mean_comm]
  refine mean_congr _ fun ρ _ => mean_congr _ fun r _ => congrArg f ?_
  simp only [src, Src.mk.injEq, true_and]
  funext j
  by_cases hj : j = k
  · subst hj
    simp only [hk, dif_pos, Function.update_self]
  · rw [Function.update_of_ne hj]
    split
    · exact Function.update_of_ne (fun e => hj (congrArg Subtype.val e)) _ _
    · rfl
theorem avg_blank {κ : ℕ} (hκ : κ ∈ K) (hc : c κ = none) (f : Src → ℝ≥0∞) : avg H T K C c f =
    mean (Common.unif Raw) fun x => avg H T K C (Function.update c κ (some x.blank)) f := by
  unfold avg
  rw [mean_comm (Common.unif Raw)]
  refine mean_congr _ fun t _ => ?_
  rw [mean_update (⟨κ, hκ⟩ : K)]
  refine mean_congr _ fun x _ => mean_congr _ fun β _ => mean_congr _ fun ρ _ => congrArg f ?_
  simp only [src, Src.mk.injEq, true_and, and_true]
  funext j
  by_cases hj : j = κ
  · subst hj
    simp only [hc, table, hκ, dif_pos, Function.update_self, Option.getD_none, Option.getD_some]
  · rw [Function.update_of_ne hj]
    unfold table
    split
    · rw [Function.update_of_ne fun e => hj (congrArg Subtype.val e)]
    · rfl
theorem avg_next {κ i : ℕ} (hi : (κ, i) ∈ T) (Φ : List Fq × Attempt × ℕ → Src → ℝ≥0∞)
    (hΦ : ∀ r z z', z.H = z'.H → z.β = z'.β → z.ρ = z'.ρ →
      (∀ κ' j w, (κ', j) ≠ (κ, i) ∨ r.2.2 ≤ w → z.t κ' j w = z'.t κ' j w) → Φ r z = Φ r z')
    (d : Attempt) (n : ℕ) (hn : n ≤ 137077) (hd : Fresh d (137077 - n)) :
    avg H T K C c (fun z => Φ (nextOn z.H (z.t κ i) d n) z) = valOn H (fun r => avg H T K C c (Φ r)) (nextAt d n) := by
  unfold avg
  have := mean_nextOn (H := H) hi (fun r t => mean (Common.unif (K → Raw)) fun β =>
    mean (Common.unif (C → Vec 14 Bool)) fun ρ => Φ r (src H T K C c t β ρ)) (fun r t t' e => by
      refine mean_congr _ fun β _ => mean_congr _ fun ρ _ => hΦ r _ _ ?_ ?_ ?_ fun κ' j w hw => ?_
      · simp only [src]
      · simp only [src]
      · simp only [src]
      · simp only [src]
        exact e (κ', j) w hw) d n hn hd
  simpa only [src] using this
end Eager
end Gyre.Async.Coupling
