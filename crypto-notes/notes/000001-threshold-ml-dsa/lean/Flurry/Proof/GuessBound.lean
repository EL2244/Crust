import Flurry.Proof.GuessClaims
import Flurry.Proof.MaskBase
import Common.Prog
import Common.Laws
import Common.Dist
import Common.Oracle
import Common.OracleGames.Proof.Law
import Common.Tools.Mean
/-! # Proofs of the claims on guessed tags and repeated draws -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {Q X Y Z α β : Type} {R : Q → Type} {W : Z → Type}

/-- The same call in two programs, whose tails are near on each table that the call leaves. -/
theorem mean_ask_le {ν : (z : Z) → PMF (W z)} (z : Z) (K : W z → Prog Z W α) (K' : W z → Prog Z W β) (T : Tab W)
    (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞) (d : ℝ≥0∞) (h : ∀ v T', (∀ z', z' ≠ z → T' z' = T z') →
      mean (lazy ν (K v) T') φ ≤ mean (lazy ν (K' v) T') φ' + d) :
    mean (lazy ν (.ask z K) T) φ ≤ mean (lazy ν (.ask z K') T) φ' + d := by
  cases e : T z with
  | some v => rw [lazy_ask_some _ e, lazy_ask_some _ e]; exact h v T fun _ _ => rfl
  | none =>
    rw [lazy_ask_none _ e, lazy_ask_none _ e, mean_bind, mean_bind, ← mean_const (ν z) d, ← mean_add]
    exact mean_mono _ fun v _ => h v _ fun _ e => update_of_ne e ..
/-- A call of an undrawn point, after which the program goes on as p but for a loss that the value fixes. -/
theorem mean_fresh_le {ν : (z : Z) → PMF (W z)} (z : Z) (K : W z → Prog Z W α) (p : Prog Z W α) (T : Tab W) (e : T z = none)
    (φ : α → ℝ≥0∞) (loss : W z → ℝ≥0∞) (h : ∀ v T', mean (lazy ν (K v) T') φ ≤ loss v + mean (lazy ν p T') φ) :
    mean (lazy ν (.ask z K) T) φ ≤ mean (ν z) loss + mean (lazy ν p T) φ := by
  rw [lazy_ask_none _ e, mean_bind, ← fill p e, mean_bind, ← mean_add]
  exact mean_mono _ fun v _ => h v _
theorem lazy_ask_twice {ν : (z : Z) → PMF (W z)} (z : Z) (K : W z → W z → Prog Z W α) (T : Tab W) :
    lazy ν (.ask z fun v => .ask z (K v)) T = lazy ν (.ask z fun v => K v v) T := by
  cases e : T z with
  | some v => rw [lazy_ask_some _ e, lazy_ask_some _ e, lazy_ask_some _ e]
  | none =>
    rw [lazy_ask_none _ e, lazy_ask_none _ e]
    exact congrArg _ (funext fun v => lazy_ask_some _ (update_self ..))
theorem mean_ind_eq (p : PMF α) (y : α) : mean p (fun a => ind (a = y)) = p y := by
  rw [mean, tsum_eq_single y fun a ha => by simp [ind, ha]]; simp [ind]
theorem chance_eq_mean {ν : (z : Z) → PMF (W z)} (p : Prog Z W α) (E : α → Prop) (T : Tab W) :
    lazy ν (E <$> p) T True = mean (lazy ν p T) fun a => ind (E a) := by rw [← mean_ind_true, lazy_map, mean_map]

namespace Guess
variable [Fintype Y] [Nonempty Y] {ν : (z : Z) → PMF (W z)}
abbrev Both (W : Z → Type) (X Y : Type) := Two W fun _ : X => Y
theorem bound_from (φ : α × List X → ℝ≥0∞) (one : ∀ r, φ r ≤ 1) (p : Prog (Z ⊕ Call X Y) (Two W Call.Reply) α) :
    ∀ (m : ℕ) (l : List X) (T : Tab (Both W X Y)), Law.Calls Call.isTest p m → (∀ x ∉ l, T (.inr x) = none) →
      mean (lazy (laws ν fun _ => unif Y) (p.serve (hosting (world False)) l) T) φ ≤
        mean (lazy (laws ν fun _ => unif Y) (p.serve (hosting (world True)) l) T) φ + m / Fintype.card Y := by
  induction p with
  | ret a => intro m l T _ _; exact le_self_add
  | draw q k ih =>
    intro m l T hm inv
    simp only [Prog.serve, lazy_draw, mean_bind]
    rw [← mean_const q (m / _), ← mean_add]
    exact mean_mono _ fun b hb => ih b m l T (hm b hb) inv
  | ask c k ih =>
    intro m l T hm inv
    rcases c with z | x | ⟨x, y⟩
    · refine mean_ask_le (ν := laws ν fun _ => unif Y) (.inl z) (fun v => (k v).serve (hosting (world False)) l)
        (fun v => (k v).serve (hosting (world True)) l) T φ φ _ fun v T' hT => ih v m l T' (hm.2 v) fun x hx => ?_
      exact (hT _ (by simp)).trans (inv x hx)
    · refine mean_ask_le (ν := laws ν fun _ => unif Y) (.inr x) (fun v => (k v).serve (hosting (world False)) (x :: l))
        (fun v => (k v).serve (hosting (world True)) (x :: l)) T φ φ _ fun v T' hT => ih v m _ T' (hm.2 v) fun x' hx => ?_
      rw [List.mem_cons, not_or] at hx
      exact (hT _ (by simpa using hx.1)).trans (inv x' hx.2)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from hm.1)
      have tail (v) : Law.Calls Call.isTest (k v) m := hm.2 v
      have real : (Prog.ask (.inr (.test x y)) k).serve (hosting (V := W) (world False)) l =
          .ask (.inr x) fun v : Y => (k (v = y)).serve (hosting (world False)) l := by
        simp only [Prog.serve, hosting, world, false_and, if_false]; rfl
      by_cases hx : x ∈ l
      · have ideal : (Prog.ask (.inr (.test x y)) k).serve (hosting (V := W) (world True)) l =
            .ask (.inr x) fun v : Y => (k (v = y)).serve (hosting (world True)) l := by
          simp only [Prog.serve, hosting, world, hx, not_true, and_false, if_false]; rfl
        rw [real, ideal]
        refine mean_ask_le (ν := laws ν fun _ => unif Y) (.inr x) _ _ T φ φ _ fun v T' hT =>
          (ih _ m l T' (tail _) fun x' hx' => ?_).trans (by gcongr; simp)
        exact (hT _ (by simpa using fun e : x' = x => hx' (e ▸ hx))).trans (inv x' hx')
      · have ideal : (Prog.ask (.inr (.test x y)) k).serve (hosting (V := W) (world True)) l =
            (k False).serve (hosting (world True)) l := by
          simp only [Prog.serve, hosting, world, hx, not_false_iff, and_self, if_true]; rfl
        rw [real, ideal]
        refine (mean_fresh_le (ν := laws ν fun _ => unif Y) (.inr x) _ ((k False).serve (hosting (world False)) l) T
          (inv x hx) φ (fun v : Y => ind (v = y)) fun (v : Y) T' => ?_).trans ?_
        · by_cases e : v = y
          · exact (mean_le _ fun r _ => one r).trans (by simp [e])
          · simp [e]
        rw [show mean (laws ν (fun _ : X => unif Y) (.inr x)) (fun v : Y => ind (v = y)) = unif Y y from mean_ind_eq _ y,
          Nat.cast_add, ENNReal.add_div, ← add_assoc, add_comm, PMF.uniformOfFintype_apply, Nat.cast_one, one_div]
        exact add_le_add (ih _ m l T (tail _) inv) le_rfl
theorem bound : Bound := fun X Y Z α _ _ W ν p E m hm => by
  simp only [chance, chance_eq_mean]
  exact bound_from _ (fun _ => ind_le_one _) p m [] _ hm fun _ _ => rfl
theorem tight : Tight := by
  intro X Y _ _ x y ν blind shown
  refine ⟨⟨le_rfl, fun _ => trivial⟩, ?_, ?_, fun ideal => ?_⟩
  · have e : blind.serve (hosting (world False)) [] = .ask (.inr x) fun v : Y => .ret (v = y, []) := by
      simp only [blind, call, Prog.serve, hosting, world, false_and, if_false]; rfl
    rw [chance, chance_eq_mean, e, lazy_ask_none _ rfl, mean_bind]
    simp only [lazy_ret, mean_pure]
    exact (mean_ind_eq (unif Y) y).trans (by simp)
  · have e : blind.serve (hosting (world True)) [] = .ret (False, []) := by
      simp only [blind, call, Prog.serve, hosting, world, List.not_mem_nil, not_false_iff, and_self, if_true]; rfl
    rw [chance, chance_eq_mean, e]; simp [lazy_ret]
  · have e : shown.serve (hosting (world ideal)) [] =
        .ask (.inr x) fun v : Y => .ask (.inr x) fun v' : Y => .ret (v' = v, [x]) := by
      have (v : Y) : world ideal (.test x v) [x] = (fun v' => (v' = v, [x])) <$> call x := by simp [world]
      refine congrArg (Prog.ask (R := Both (fun _ : Empty => Unit) X Y) (.inr x)) (funext fun v : Y => ?_)
      show (hosting (world ideal) (.inr (.test x v)) [x]).bind _ = _
      simp only [hosting, this]; rfl
    rw [chance, chance_eq_mean, e, lazy_ask_twice, lazy_ask_none _ rfl, mean_bind]
    exact (mean_congr _ fun v _ => by simp [lazy_ret]).trans (mean_const _ 1)
end Guess
end Flurry
