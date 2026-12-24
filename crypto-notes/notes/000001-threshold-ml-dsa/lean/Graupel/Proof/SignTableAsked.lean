import Graupel.Proof.SignSpec
import Graupel.Proof.SignTableRun
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign
namespace Table
open Classical Function Graupel.Proof.Games Common
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {Q Z S α β : Type} {R : Q → Type} {V : Z → Type} (C : Caps) (E : Engine)

def tell (a : (x : Q) → PMF (R x)) : (y : Q ⊕ Z) → Prog Z V (Two R V y) | .inl x => sample (a x) | .inr z => call z
theorem asked_aside (ν : (z : Z) → PMF (V z)) (secret : PMF S) (answer : S → (x : Q) → PMF (R x))
    (p : Prog (Q ⊕ Z) (Two R V) Bool) : (asked secret answer).chance (fun _ => aside ν p) =
      (avg secret fun s => lazy ν (p.via (tell (answer s))) (fun _ => none) true).toReal := by
  have key (s : S) (T : Tab V) : lazy (Z := Empty) (V := Nothing) (fun e => e.elim) ((Prod.fst <$> p.serve (keeps ν) T).serve
      (fun x s => (·, s) <$> sample (answer s x)) s >>= fun r => pure r.1) (fun _ => none) = lazy ν (p.via (tell (answer s))) T := by
    induction p generalizing T with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
    | ask y k ih =>
      rcases y with x | z
      · exact congrArg (answer s x).bind (funext fun b => ih b T)
      · have e : (Prog.ask (Sum.inr z) k).via (tell (answer s)) = .ask z fun v => (k v).via (tell (answer s)) := rfl
        rw [e, Prog.serve, keeps]
        cases h : T z with
        | some v => rw [lazy_ask_some _ h]; exact ih v T
        | none => rw [lazy_ask_none _ h]; exact congrArg (ν z).bind (funext fun v => ih v _)
  rw [asked, chance_on, play, bind_map_left, lazy_sample]
  exact congrArg _ (congrArg _ (funext fun s => congrArg (· true) (key s _)))
theorem via_read {Q' : Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (P : Plant E)
    (other : (z : Fixed) → Prog Q R (z.Ans E)) (z : Fixed) : (P.read other z).via r = P.read (fun z => (other z).via r) z := by
  rcases z with z | z | z <;> simp only [Plant.read] <;> split_ifs <;> rfl
theorem planted_eq (P : Plant E) (k : Holder × GeneratorSeed) : planted C E (R := R) (P, k) =
    routed (fun z => (route P z).via fun z => call (Sum.inr z)) (signing C E k) := by
  rw [signing, routed_real, planted]
  simp only [via_batch, via_call, route]
  congr 1
  funext _ z
  rcases z with z | z
  · rfl
  · simp only [via_read, via_call]

theorem avg_le_of_sets {p p' : PMF α} {e : ℝ≥0∞} (h : ∀ X, chance p X ≤ chance p' X + e) {F : α → ℝ≥0∞}
    (hF : ∀ a, F a ≤ 1) : avg p F ≤ avg p' F + e := by
  have h1 := h fun a => p' a < p a
  simp only [chance, PMF.toOuterMeasure_apply] at h1
  have h2 : ∑' a, Set.indicator {a | p' a < p a} p a = ∑' a, Set.indicator {a | p' a < p a} p' a + ∑' a, (p a - p' a) := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    by_cases c : p' a < p a
    · simp [Set.indicator, c, add_tsub_cancel_of_le c.le]
    · simp [Set.indicator, c, tsub_eq_zero_of_le (not_lt.1 c)]
  rw [h2, ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a).trans p'.tsum_coe.le))] at h1
  refine le_trans ?_ (add_le_add_right h1 _)
  rw [avg, avg, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => (mul_le_mul_left (le_add_tsub (b := p' a)) _).trans ?_
  rw [add_mul]
  exact add_le_add_right (mul_le_of_le_one_right' (hF a)) _
def beside (K : GeneratorSeed) : PMF (Rowed E) := (unif _).bind fun r => (unif _).map (K, r, ·)
end Table
end Graupel.Proof.Sign
