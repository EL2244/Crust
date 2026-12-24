import Model.Lighter.AsDef
import Model.Reject.NumL
/-! The mean over patterns. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
variable {p : Nat → ℝ} {ok : Nat → XI → Prop} {N : Nat} {v : Vs} {b : Pat}
def PR (p : Nat → ℝ) : Prop := ∀ v, v < 𝐩ₙ → 0 < p v ∧ 2 * p v < 1
/-- Scalars in range, and both vectors trivial from the place 32 on. -/
def Norm (v : Vs) (b : Pat) : Prop := InV v ∧ ∀ a, 32 ≤ a → v a = (0, 0) ∧ b a = none

namespace M
def Few {α : Type} (ok : α → Prop) : Prop :=
  ∀ P : α → Nat → Prop, (∀ a, ok a → Ev (P a)) → Ev fun N => ∀ a, ok a → P a N
theorem ev_vec {α : Type} {ok : α → Prop} (hf : Few ok) (a₀ : α) (m : Nat) : ∀ {P : (Nat → α) → Nat → Prop},
    (∀ x, (∀ i, i < m → ok (x i)) → (∀ i, m ≤ i → x i = a₀) → Ev (P x)) →
    Ev fun N => ∀ x, (∀ i, i < m → ok (x i)) → (∀ i, m ≤ i → x i = a₀) → P x N := by
  induction m with
  | zero =>
    intro P h
    refine (h (fun _ => a₀) (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ _ => rfl)).mono (fun N hN x _ hx => ?_)
    rwa [show x = fun _ => a₀ from funext (fun i => hx i (Nat.zero_le _))]
  | succ m ih =>
    intro P h
    have key := ih (P := fun x N => ∀ a, ok a → P (upd x m a) N) (fun x h1 h2 => hf _ (fun a ha => h _
      (fun i hi => by
        by_cases e : i = m
        · rw [e, upd_self]; exact ha
        · rw [upd_ne _ _ e]; exact h1 i (by omega))
      (fun i hi => by rw [upd_ne _ _ (by omega)]; exact h2 i (by omega))))
    refine key.mono (fun N hN x h1 h2 => ?_)
    have := hN (upd x m a₀) (fun i hi => by rw [upd_ne _ _ (by omega)]; exact h1 i (by omega)) (fun i hi => by
      by_cases e : i = m
      · rw [e, upd_self]
      · rw [upd_ne _ _ e]; exact h2 i (by omega)) (x m) (h1 m (by omega))
    rwa [upd_upd] at this
theorem few_two (n : Nat) : Few (fun v : Nat × Nat => v.1 < n ∧ v.2 < n) := fun P h =>
  (ev_forall_lt n (P := fun i N => ∀ j, j < n → P (i, j) N) (fun i hi => ev_forall_lt n (P := fun j N => P (i, j) N)
    (fun j hj => h (i, j) ⟨hi, hj⟩))).mono (fun _ hN a ha => hN a.1 ha.1 a.2 ha.2)
theorem few_opt : Few (fun _ : Option Bool => True) := fun P h =>
  ((h none trivial).and ((h (some false) trivial).and (h (some true) trivial))).mono (fun _ hN a _ => by
    rcases a with _ | _ | _
    · exact hN.1
    · exact hN.2.1
    · exact hN.2.2)
theorem ev_pat {P : Pat → Nat → Prop} (h : ∀ b, (∀ a, 32 ≤ a → b a = none) → Ev (P b)) :
    Ev fun N => ∀ b, (∀ a, 32 ≤ a → b a = none) → P b N :=
  (ev_vec few_opt none 32 (P := P) (fun b _ hb => h b hb)).mono (fun _ hN b hb => hN b (fun _ _ => trivial) hb)

noncomputable def avgP (n : Nat) (F : Nat × Nat → ℝ) : ℝ := Noise.avg n fun v => Noise.avg n fun v' => F (v, v')
theorem lin_avgP (n : Nat) : LinExp (avgP n) where
  add F G := by
    unfold avgP
    rw [← Noise.avg_add]
    exact Noise.avg_congr (fun v _ => Noise.avg_add n (fun v' => F (v, v')) (fun v' => G (v, v')))
  smul c F := by
    unfold avgP
    rw [← Noise.avg_mul_left]
    exact Noise.avg_congr (fun v _ => Noise.avg_mul_left n c (fun v' => F (v, v')))
theorem avgP_mono (n : Nat) (F G : Nat × Nat → ℝ) (h : ∀ v : Nat × Nat, v.1 < n ∧ v.2 < n → F v ≤ G v) : avgP n F ≤ avgP n G :=
  Noise.avg_le (fun v hv => Noise.avg_le (fun v' hv' => h (v, v') ⟨hv, hv'⟩))
theorem avgP_const {n : Nat} (hn : 0 < n) (c : ℝ) : avgP n (fun _ => c) = c := by
  unfold avgP
  rw [Noise.avg_congr (g := fun _ => c) (fun v _ => Noise.avg_const hn c), Noise.avg_const hn]
theorem avgP_two {n : Nat} (hn : 0 < n) (p : Nat → ℝ) : avgP n (fun v => p v.1 + p v.2) = 2 * Noise.avg n p := by
  unfold avgP
  rw [Noise.avg_congr (g := fun v => p v + Noise.avg n p) (fun v _ => by
    show Noise.avg n (fun v' => p v + p v') = _
    rw [Noise.avg_add n (fun _ => p v) p, Noise.avg_const hn]), Noise.avg_add n p (fun _ => Noise.avg n p), Noise.avg_const hn]
  grind
theorem avg2_eq : avg2 = avgP 𝐩ₙ := rfl
theorem lin_avg2 : LinExp avg2 := avg2_eq ▸ lin_avgP _
theorem avg2_mono (F G : Nat × Nat → ℝ) (h : ∀ v, In2 v → F v ≤ G v) : avg2 F ≤ avg2 G := avg2_eq ▸ avgP_mono _ F G h
theorem avg2_const (c : ℝ) : avg2 (fun _ => c) = c := avg2_eq ▸ avgP_const (by decide) c
theorem avg2_two (p : Nat → ℝ) : avg2 (fun v => p v.1 + p v.2) = 2 * Noise.avg 𝐩ₙ p := avg2_eq ▸ avgP_two (by decide) p
theorem lin_sum3 : LinExp sum3 where
  add F G := by unfold sum3; grind
  smul c F := by unfold sum3; grind
theorem sum3_mono (F G : Option Bool → ℝ) (h : ∀ o, True → F o ≤ G o) : sum3 F ≤ sum3 G := by
  have := h none trivial; have := h (some false) trivial; have := h (some true) trivial
  unfold sum3; grind
theorem linV : LinExp (vecE avg2 (0, 0) 32) := BasicAux.lin_vecE lin_avg2 _ _
theorem linB : LinExp (vecE sum3 none 32) := BasicAux.lin_vecE lin_sum3 _ _
theorem V_mono {F G : Vs → ℝ} (h : ∀ v, InV v → (∀ a, 32 ≤ a → v a = (0, 0)) → F v ≤ G v) :
    vecE avg2 (0, 0) 32 F ≤ vecE avg2 (0, 0) 32 G := vecE_mono_supp In2 avg2_mono _ _ h
theorem B_mono {F G : Pat → ℝ} (h : ∀ b, (∀ a, 32 ≤ a → b a = none) → F b ≤ G b) :
    vecE sum3 none 32 F ≤ vecE sum3 none 32 G := vecE_mono_supp (fun _ => True) sum3_mono _ _ (fun b _ hb => h b hb)
theorem V_const (c : ℝ) : vecE avg2 (0, 0) 32 (fun _ => c) = c := by
  have a := vecE_prod lin_avg2 (0, 0) 32 (fun _ _ => (1 : ℝ))
  have b := linV.smul c (fun _ => prodTo 32 fun _ => (1 : ℝ))
  rw [a] at b
  simp only [avg2_const, prodTo_one, Semiring.mul_one] at b
  exact b
theorem sum3_wt (p : Nat → ℝ) (v : Nat × Nat) : sum3 (wt p v) = 1 := by
  simp only [sum3, wt, sd, if_true, Bool.false_eq_true, if_false]; grind
theorem wt_pos (hp : PR p) {v : Nat × Nat} (hv : In2 v) (o : Option Bool) : 0 < wt p v o := by
  have a := hp _ hv.1; have c := hp _ hv.2
  rcases o with _ | _ | _ <;> simp only [wt, sd, if_true, Bool.false_eq_true, if_false] <;> grind
theorem prod_single (n a : Nat) (ha : a < n) (c : ℝ) : prodTo n (fun j => if j = a then c else 1) = c := by
  rw [prodTo_upd ha, prodTo_congr (g := fun _ => 1) (fun j _ => by
    by_cases e : j = a
    · rw [e, upd_self]
    · rw [upd_ne _ _ e, if_neg e]), prodTo_one, if_pos rfl, Semiring.mul_one]
end M
open M

theorem ev_norm {P : Vs → Pat → Nat → Prop} (h : ∀ v b, Norm v b → Ev (P v b)) : Ev fun N => ∀ v b, Norm v b → P v b N :=
  (ev_vec (few_two 𝐩ₙ) (0, 0) 32 (P := fun v N => ∀ b, (∀ a, 32 ≤ a → b a = none) → P v b N)
    (fun v h1 h2 => ev_pat (fun b hb => h v b ⟨h1, fun a ha => ⟨h2 a ha, hb a ha⟩⟩))).mono
    (fun _ hN v b hn => hN v hn.1 (fun a ha => (hn.2 a ha).1) b (fun a ha => (hn.2 a ha).2))
theorem Epat_add (p : Nat → ℝ) (F G : Vs → Pat → ℝ) : Epat p (fun v b => F v b + G v b) = Epat p F + Epat p G := by
  unfold Epat
  rw [← linV.add]; congr 1; funext v
  rw [← linB.add]; congr 1; funext b
  exact Semiring.left_distrib _ _ _
theorem Epat_smul (p : Nat → ℝ) (c : ℝ) (F : Vs → Pat → ℝ) : Epat p (fun v b => c * F v b) = c * Epat p F := by
  unfold Epat
  rw [← linV.smul]; congr 1; funext v
  rw [← linB.smul]; congr 1; funext b
  generalize prodTo 32 _ = w
  grind
theorem Epat_const (p : Nat → ℝ) (c : ℝ) : Epat p (fun _ _ => c) = c := by
  unfold Epat
  have e : ∀ v : Vs, vecE sum3 none 32 (fun b => prodTo 32 (fun a => wt p (v a) (b a)) * c) = c := fun v => by
    rw [lin_mul_right linB, vecE_prod lin_sum3 none 32 (fun a o => wt p (v a) o),
      prodTo_congr (g := fun _ => 1) (fun a _ => sum3_wt p (v a)), prodTo_one, Semiring.one_mul]
  rw [funext e, V_const]
theorem Epat_mono (hp : PR p) {F G : Vs → Pat → ℝ} (h : ∀ v b, Norm v b → F v b ≤ G v b) : Epat p F ≤ Epat p G := by
  unfold Epat
  exact V_mono (fun v h1 h2 => B_mono (fun b hb => mul_le_left
    (prodTo_nonneg (fun a ha => Std.le_of_lt (wt_pos hp (h1 a ha) _))) (h v b ⟨h1, fun a ha => ⟨h2 a ha, hb a ha⟩⟩)))
theorem M.lin_Epat (p : Nat → ℝ) : LinExp (fun F : Vs × Pat → ℝ => Epat p (fun v b => F (v, b))) :=
  ⟨fun F G => Epat_add p (fun v b => F (v, b)) (fun v b => G (v, b)), fun c F => Epat_smul p c (fun v b => F (v, b))⟩
theorem M.Epat_one (p : Nat → ℝ) {a : Nat} (ha : a < 32) :
    Epat p (fun _ b => (((if (b a).isSome then 1 else 0 : Nat)) : ℝ)) = 2 * Noise.avg 𝐩ₙ p := by
  unfold Epat
  have e : ∀ v : Vs, vecE sum3 none 32 (fun b => prodTo 32 (fun j => wt p (v j) (b j)) * (((if (b a).isSome then 1 else 0 : Nat)) : ℝ))
      = prodTo 32 (fun j => if j = a then p (v j).1 + p (v j).2 else 1) := fun v => by
    have e1 : ∀ b : Pat, prodTo 32 (fun j => wt p (v j) (b j)) * (((if (b a).isSome then 1 else 0 : Nat)) : ℝ)
        = prodTo 32 (fun j => (fun j (o : Option Bool) => wt p (v j) o * (if j = a then (((if o.isSome then 1 else 0 : Nat)) : ℝ) else 1)) j (b j)) := fun b => by
      rw [← prod_single 32 a ha (((if (b a).isSome then 1 else 0 : Nat)) : ℝ), ← prodTo_mul]
      apply prodTo_congr; intro j _
      by_cases e : j = a
      · simp only [e]
      · simp only [if_neg e]
    rw [funext e1]
    refine (vecE_prod lin_sum3 none 32 (fun j (o : Option Bool) =>
      wt p (v j) o * (if j = a then (((if o.isSome then 1 else 0 : Nat)) : ℝ) else 1))).trans ?_
    apply prodTo_congr; intro j _
    by_cases e : j = a
    · simp only [if_pos e, sum3, wt, sd, Option.isSome, if_true, Bool.false_eq_true, if_false, Noise.cast_one, Noise.cast_zero]
      grind
    · simp only [if_neg e, Semiring.mul_one]; exact sum3_wt p (v j)
  rw [funext e, vecE_prod lin_avg2 (0, 0) 32 (fun j (w : Nat × Nat) => if j = a then p w.1 + p w.2 else 1),
    ← prod_single 32 a ha (2 * Noise.avg 𝐩ₙ p)]
  apply prodTo_congr; intro j _
  by_cases e : j = a
  · simp only [if_pos e]; exact avg2_two p
  · simp only [if_neg e]; exact avg2_const 1
theorem Epat_cnt (p : Nat → ℝ) : Epat p (fun _ b => ((cnt b : Nat) : ℝ)) = 32 * (2 * Noise.avg 𝐩ₙ p) := by
  have a := lin_sumTo (lin_Epat p) 32 (fun a (x : Vs × Pat) => (((if (x.2 a).isSome then 1 else 0 : Nat)) : ℝ))
  have e : (fun (_ : Vs) (b : Pat) => ((cnt b : Nat) : ℝ))
      = fun _ b => sumTo 32 fun a => (((if (b a).isSome then 1 else 0 : Nat)) : ℝ) := by
    funext _ b; exact Rej.Num.cast_sumTo 32 _
  rw [e]
  refine a.trans ?_
  rw [sumTo_congr (g := fun _ => 2 * Noise.avg 𝐩ₙ p) (fun a ha => Epat_one p ha), sumTo_const, Noise.cast_lit]
end Lighter.As
