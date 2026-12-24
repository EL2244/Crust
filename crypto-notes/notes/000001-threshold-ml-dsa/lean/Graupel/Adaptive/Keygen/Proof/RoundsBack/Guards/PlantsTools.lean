import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Plan
import Graupel.Keygen.Links.Proof.Both
import Graupel.Keygen.Links.Proof.Planted
import Graupel.Keygen.Links.Proof.Starts
/-! # Part (b) on real messages, values that are drawn before the run: tools -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard.Planting
open Classical Finset Function Common
open Common.Channels (win win_ret win_draw win_ask)
open Graupel.Keygen.Whole (Point)
open Graupel.Keygen.Links (Tools Lines Hosting Gap Mix)
open Graupel.Keygen.Links.Tapes (unif_eq mean_prod Even)
open scoped ENNReal

/-! ## A verdict as a coin -/
section
variable {Q Q' σ σ' τ α : Type} {R : Q → Type} {R' : Q' → Type}
/-- A coin that falls true with the chance v, if v is at most 1. -/
def coin (v : ℝ≥0∞) : PMF Bool := PMF.ofFintype (fun b => if b then min v 1 else 1 - min v 1) (by
  rw [Fintype.sum_bool, if_pos rfl, if_neg nofun, add_tsub_cancel_of_le (min_le_right ..)])
theorem mean_coin {v : ℝ≥0∞} (l : v ≤ 1) : mean (coin v) (fun b => ind (b = true)) = v := by
  rw [mean, tsum_fintype, Fintype.sum_bool]
  simp [coin, ind, min_eq_left l]
/-- The program with the left host inside, which ends with a coin for the verdict ψ. -/
def judged (h : Hosting R σ) (ψ : α → σ → ℝ≥0∞) : Prog (Q ⊕ Q') (Two R R') α → σ → Prog Q' R' Prop
  | .ret a, s => .draw (coin (ψ a s)) fun b => .ret (b = true)
  | .draw p k, s => .draw p fun b => judged h ψ (k b) s
  | .ask (.inl x) k, s => .draw (h x s) fun r => judged h ψ (k r.1) r.2
  | .ask (.inr x) k, s => .ask x fun r => judged h ψ (k r) s
theorem mean_judged (h : Hosting R σ) (h' : Hosting R' σ') {ψ : α → σ → ℝ≥0∞} (one : ∀ a s, ψ a s ≤ 1) (A : Prog (Q ⊕ Q') (Two R R') α)
    (s : σ) (s' : σ') : mean (lawWith (Keygen.Links.both h h') A (s, s')) (fun r => ψ r.1 r.2.1) = win h' (judged h ψ A s) s' := by
  induction A generalizing s s' with
  | ret a => simp only [judged, win_draw, win_ret, mean_coin (one a s)]; exact mean_pure ..
  | draw p k ih => rw [judged, win_draw, lawWith, mean_bind]; simp only [ih]
  | ask x k ih => cases x <;> simp only [judged, win_draw, win_ask, lawWith, mean_bind, Keygen.Links.both, mean_map, ih]
theorem calls_judged (h : Hosting R σ) (ψ : α → σ → ℝ≥0∞) {o : Q ⊕ Q' → Bool} {A : Prog (Q ⊕ Q') (Two R R') α} {n : ℕ}
    (hA : Law.Calls o A n) (s : σ) : Law.Calls (fun x => o (.inr x)) (judged h ψ A s) n := by
  induction A generalizing s n with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact fun b m => ih b (hA b m) s
  | ask x k ih =>
    cases x
    exacts [fun r _ => Law.calls_mono (ih r.1 (hA.2 _) _) (Nat.sub_le ..), ⟨hA.1, fun r => ih r (hA.2 r) s⟩]
theorem win_not (h : Hosting R σ) (A : Prog Q R Prop) (s : σ) : win h (Not <$> A) s + win h A s = 1 := by
  rw [win, win, mean_lawWith_map, ← mean_add]
  refine (congrArg _ (funext fun r => ?_)).trans (mean_const _ 1)
  by_cases c : r.1
  exacts [by rw [ind_neg (not_not.2 c), ind_pos c, zero_add], by rw [ind_pos c, ind_neg c, add_zero]]
theorem calls_not {o : Q → Bool} {A : Prog Q R Prop} {n : ℕ} (hA : A.Calls o n) : (Not <$> A).Calls o n := by
  induction A generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hA b)
  | ask x k ih => exact ⟨hA.1, fun r => ih r (hA.2 r)⟩
/-- A gap between two hosts holds in both directions. -/
theorem flipped {o : Q → Bool} {n : ℕ} {ε : ℝ≥0∞} {h₁ : Hosting R σ} {s₁ : σ} {h₂ : Hosting R τ} {s₂ : τ} (g : Gap o n ε h₁ s₁ h₂ s₂) :
    Gap o n ε h₂ s₂ h₁ s₁ := fun A hA => by
  have a := win_not h₁ A s₁
  have b := win_not h₂ A s₂
  have fin : win h₂ (Not <$> A) s₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (b ▸ le_self_add)
  refine ENNReal.le_of_add_le_add_left fin (b.trans_le (a.symm.trans_le ?_))
  rw [add_comm (win h₁ A s₁), ← add_assoc]
  exact add_le_add_left (g _ (calls_not hA)) _
end

/-! ## The table of the streams -/
section
variable {Λ : Tools}
theorem again (n : Party) (F : (Party → Lines) → ℝ≥0∞) :
    mean (unif _) F = mean (unif Lines) fun w => mean (unif _) fun v => F (update v n w) := by
  convert Keygen.Links.Plant.mean_again (W := fun _ : Party => Lines) n F
theorem used (v : Party → Lines) (n : Party) (w : Lines) (A : Prog (Shelf Λ) Shelf.Ans Prop) {s : Wire.Guard.Streams Λ × (Party → Prop)}
    (hs : s.2 n) : win (shelf (some (update v n w))) A s = win (shelf (some v)) A s := by
  refine congrArg (mean · _) (lawWith_congr (Inv := fun s : Wire.Guard.Streams Λ × (Party → Prop) => s.2 n) (fun c s hs => ?_)
    (fun c s hs r hr => ?_) A hs)
  · rcases c with c | _ | _
    swap; · rfl
    swap; · rfl
    simp only [shelf, Option.elim_some]
    unfold Keygen.Links.Plant.planted
    split
    · rfl
    · rename_i m _ _
      split_ifs with u
      · rfl
      · rw [update_of_ne fun e : m.1 = n => u (e ▸ hs)]
    · rfl
  · rcases c with c | _ | _
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
    simp only [shelf, Option.elim_some] at hr
    unfold Keygen.Links.Plant.planted at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
    · rename_i m _ _
      split_ifs at hr with u
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hs
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        dsimp only
        rwa [Wire.Guard.put_ne (f := s.2) fun e : n = m.1 => u (e ▸ hs)]
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hs
theorem run (A : Prog (Shelf Λ) Shelf.Ans Prop) (t : Wire.Guard.Streams Λ) (X X' : Party → Prop) :
    win (shelf none) A (t, X') = mean (unif (Party → Lines)) fun v => win (shelf (some v)) A (t, X) := by
  induction A generalizing t X with
  | ret a => simp only [win_ret, mean_const]
  | draw p k ih => simp only [win_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b t X
  | ask c k ih =>
    rcases c with ⟨x, o⟩ | _ | _
    swap; · simp only [win_ask, shelf, mean_pure]; exact ih _ _ X
    swap; · simp only [win_ask, shelf, mean_pure]; exact ih _ _ X
    simp only [win_ask, shelf, Option.elim_some, Option.elim_none, Keygen.Links.Plant.real, Keygen.Links.Plant.planted, Env.random, mean_map]
    have plain {d} : mean (unif (Value Λ x)) (fun y => win (shelf none) (k y) (@update _ _ d t x (some y), X')) = mean (unif (Party → Lines)) fun v =>
        mean (unif (Value Λ x)) fun y => win (shelf (some v)) (k y) (@update _ _ d t x (some y), X) := by
      rw [mean_comm]; exact mean_congr _ fun y _ => ih y _ X
    cases t x with
    | some y => simp only [mean_pure]; exact ih y t X
    | none =>
      rcases o with _ | n
      · simp only [mean_map]; exact plain
      · by_cases u : X n.1
        · simp only [if_pos u, mean_map]; exact plain
        · simp only [if_neg u, mean_map, mean_pure]
          rw [again n.1, ← mean_unif_congr n.2]
          refine mean_congr _ fun w _ => (ih _ _ (@update _ _ (fun _ _ => propDecidable _) X n.1 True)).trans (mean_congr _ fun v _ => ?_)
          rw [update_self, used v n.1 w _ (by dsimp only; rw [Wire.Guard.put_self X]; trivial)]
theorem mixed : Mix (shelf (Λ := Λ) none) (fun _ => none, fun _ => False) (unif (Party → Lines)) (fun v => shelf (some v))
    (fun _ => none, fun _ => False) := fun A => run A _ _ _
end

/-! ## The law of the values -/
local instance : _root_.Finite Lines := inferInstance
local instance : _root_.Finite Point := inferInstance
/-- The values change places with the parts that they replace. -/
def swap (D : Finset Party) : (Party → Lines) × (Party → Point) × (Party → Point) → (Party → Lines) × (Party → Point) × (Party → Point) :=
  fun (d, s, x) => (fun j => ((d j).1, if j ∈ D then x j else s j, (d j).2.2), fun j => if j ∈ D then s j else (d j).2.1,
    fun j => if j ∈ D then (d j).2.1 else x j)
theorem swap_swap (D : Finset Party) : Involutive (swap D) := fun (d, s, x) => by
  simp only [swap, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> split_ifs <;> rfl
theorem early (D : Finset Party) (φ : (Party → Lines) → ℝ≥0∞) : mean (unif _) φ = mean (unif (Party → Lines)) fun d =>
    mean (unif (Party → Point)) fun s => mean (unif (Party → Point)) fun x => φ fun j => ((d j).1, if j ∈ D then x j else s j, (d j).2.2) := by
  rw [unif_eq, ← (Even.fst.comp (Even.equiv (swap_swap D).toPerm)) φ]
  simp only [unif_eq]
  iterate 2 refine (mean_prod _).trans (congrArg _ (funext fun _ => ?_))
  rfl
end Graupel.Adaptive.Keygen.RoundsBack.Guard.Planting
