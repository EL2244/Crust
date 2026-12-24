import Gyre.Unfiltered.Proof.Base
import Gyre.Unfiltered.Proof.MetFree
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Met
open Classical Finset
open scoped ENNReal

variable {α β : Type} {n : ℕ}

attribute [local irreducible] Coin.unif box masks

abbrev Masks := Vec 5 Fq × Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16)
def xAt (A : Mat) (a : Masks) : Vec 6 Fq := xOf A a.2.2.1 (A.app a.1 - a.2.1) a.2.2.2
def w1At (A : Mat) (d : Vec 6 Fq) (a : Masks) : Vec 6 (ZMod 16) := w1Of d (xAt A a) a.2.2.2
def tryAt (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (d : Vec 6 Fq) (a : Masks) (o : Out) : Attempt :=
  let c := sampleInBall o
  let v : View := (w1At A d a, a.2.2.1 + 8 • scale c s1, xAt A a - 16 • scale c (t - A.app s1))
  shown d v a.1 (accepts d v.2.1 v.2.2)
abbrev drawn (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Finisher :=
  draw A s1 (t - A.app s1) 0 (fun _ => none) fun _ => False

theorem unset_eq (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (s : St) (r : Ready Fq) (mu : Bytes) :
    unset A t s1 s r mu = masks >>= fun a => s.hash (mu ++ w1Encode (w1At A r.d a)) >>= fun out =>
      s.hash (take 48 out) >>= fun o => pure (tryAt A t s1 r.d a o, s) := rfl

theorem scale_zero (c : Fin 256 → Fq) : scale c (0 : Vec n Fq) = 0 := by
  funext i
  simp only [scale, ringMul, Pi.zero_apply, smul_zero, sum_const_zero]

theorem drawn_eq (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (s : St) (r : Ready Fq) (mu : Bytes) :
    drawn A t s1 s r mu = Coin.unif Out >>= fun out => s.hash (take 48 out) >>= fun o => masks >>= fun a =>
      pure (tryAt A t s1 r.d a o,
        { s with set := Function.update s.set (mu ++ w1Encode (w1At A r.d a)) (some out) }) := by
  rw [drawn, draw_eq]
  refine congrArg _ (funext fun out => congrArg _ (funext fun o => congrArg _ (funext fun ⟨lam, lam', xi, u⟩ => ?_)))
  simp only [Option.getD_none, scale_zero, add_zero, and_false, if_false, pure_bind]
  rfl

theorem masks_first (H : Out → Coin.P Out) (k : Out → Out → Masks → Coin.P α) :
    Eqv (Coin.unif Out >>= fun out => H out >>= fun o => masks >>= fun a => k out o a)
      (masks >>= fun a => Coin.unif Out >>= fun out => H out >>= fun o => k out o a) :=
  (Eqv.bind_right fun out _ => Eqv.comm (H out) masks fun o a => k out o a).trans
    (Eqv.comm (Coin.unif Out) masks fun out a => H out >>= fun o => k out o a)

theorem mass_mem {ι κ : Type} (w : PMF ι) (x : ι → κ) {m : ℝ≥0∞}
    (h : ∀ y, ∑' a, w a * (if x a = y then 1 else 0) ≤ m) (K : Finset κ) :
    ∑' a, w a * (if x a ∈ K then 1 else 0) ≤ K.card * m := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert y K hy ih =>
    calc ∑' a, w a * (if x a ∈ insert y K then 1 else 0)
        ≤ ∑' a, (w a * (if x a ∈ K then 1 else 0) + w a * (if x a = y then 1 else 0)) := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          by_cases h1 : x a = y
          · simp [h1]
          · simp [h1]
      _ ≤ K.card * m + m := by rw [ENNReal.tsum_add]; exact add_le_add ih (h y)
      _ = _ := by rw [card_insert_of_notMem hy, Nat.cast_succ, add_mul, one_mul]

theorem tsum_le_apart {ι : Type} (w : PMF ι) (bad : ι → Prop) {f g : ι → ℝ≥0∞} {δ ε : ℝ≥0∞}
    (hb : ∑' a, w a * (if bad a then 1 else 0) ≤ δ) (h1 : ∀ a, f a ≤ 1) (h : ∀ a, ¬ bad a → f a ≤ g a + ε) :
    ∑' a, w a * f a ≤ ∑' a, w a * g a + (δ + ε) := by
  calc ∑' a, w a * f a ≤ ∑' a, w a * (g a + if bad a then 1 else 0) + ε := by
        refine tsum_le_add w fun a _ => ?_
        by_cases ha : bad a
        · rw [if_pos ha]
          exact (h1 a).trans (le_add_right le_add_self)
        · rw [if_neg ha, add_zero]
          exact h a ha
    _ ≤ _ := by
        simp only [mul_add, ENNReal.tsum_add]
        rw [← add_assoc]
        gcongr

theorem mass_input (he : Encodings) {A : Mat} {m : ℝ≥0∞} (hm : MassLe A m) (d : Vec 6 Fq) (mu y : Bytes) :
    ∑' a, Coin.law masks (fun _ => none) a * (if mu ++ w1Encode (w1At A d a) = y then 1 else 0) ≤ m := by
  by_cases hy : ∃ w, mu ++ w1Encode w = y
  · obtain ⟨w, rfl⟩ := hy
    have h := hm d w
    rw [NoAsk.masks.prob_bind] at h
    refine le_trans (le_of_eq (tsum_congr fun ⟨lam, lam', xi, u⟩ => congrArg _ ?_)) h
    simp only [pure_def, prob_ret, List.append_cancel_left_eq, he.2.1.eq_iff, decide_eq_true_eq]
    rfl
  · have : ∀ a, ¬ mu ++ w1Encode (w1At A d a) = y := fun a e => hy ⟨_, e⟩
    simp only [this, if_false, mul_zero, tsum_zero, zero_le]

theorem fresh_le {s : St} {T T' : Table} {K : Finset Bytes} (h : Split s.set T T') (hK : Covers K T) {x : Bytes}
    (hx : x ∉ K) (hl : ∀ out, take 48 out ≠ x) {f g : Out → Out → Coin.P Bool} {ε : ℝ≥0∞}
    (hf : ∀ out o U U', Split (Function.update s.set x (some out)) U U' →
      Covers (insert (take 48 out) (insert x K)) U → prob (f out o) U ≤ prob (g out o) U' + ε) :
    prob (Coin.call x >>= fun out => Coin.call (take 48 out) >>= f out) T ≤
      prob (Coin.unif Out >>= fun out => s.hash (take 48 out) >>= g out) T' + ε := by
  have hT : T x = none := by_contra fun hne => hx (hK x hne)
  rw [call_bind, prob_ask_none hT, prob_unif_bind]
  refine tsum_le_add _ fun out _ => ?_
  have e : s.hash (take 48 out) = St.hash { s with set := Function.update s.set x (some out) } (take 48 out) := by
    simp only [St.hash, Function.update_of_ne (hl out)]
  rw [e]
  refine couple (s := { s with set := Function.update s.set x (some out) }) (K := insert x K) (fun y => ?_)
    (fun y hy => ?_) _ (hf out)
  · by_cases hy : y = x
    · subst hy; simp
    · simpa [Function.update_of_ne hy] using h y
  · by_cases hyx : y = x
    · exact hyx ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (hK y (by simpa [Function.update_of_ne hyx] using hy))

theorem take_ne (he : Encodings) (out : Out) (mu : Bytes) (w : Vec 6 (ZMod 16)) : take 48 out ≠ mu ++ w1Encode w := by
  intro e
  have := congrArg List.length e
  rw [List.length_append, he.1, take, List.length_take] at this
  omega

theorem fin_le (he : Encodings) {A : Mat} {m : ℝ≥0∞} (hm : MassLe A m) (t : Vec 6 Fq) (s1 : Vec 5 Fq) {s : St}
    {T T' : Table} {K : Finset Bytes} (h : Split s.set T T') (hK : Covers K T) (r : Ready Fq) (mu : Bytes)
    {f g : Attempt × St → Coin.P Bool} {ε : ℝ≥0∞}
    (hf : ∀ c set U U' (K' : Finset Bytes), Free c → Split set U U' → Covers K' U → K'.card ≤ K.card + 2 →
      prob (f (c, bare s)) U ≤ prob (g (c, { s with set := set })) U' + ε) :
    prob (unset A t s1 (bare s) r mu >>= f) T ≤ prob (drawn A t s1 s r mu >>= g) T' + (K.card * m + ε) := by
  rw [unset_eq, drawn_eq, ((masks_first _ _).bind_left g).prob, bind_assoc, bind_assoc, NoAsk.masks.prob_bind,
    NoAsk.masks.prob_bind]
  refine tsum_le_apart _ (fun a => mu ++ w1Encode (w1At A r.d a) ∈ K) ?_ (fun _ => prob_le_one _ _) fun a hx => ?_
  · convert mass_mem _ _ ?_ K
    intro y
    convert mass_input he hm r.d mu y
  · simp only [bind_assoc, pure_bind, bare_hash]
    refine fresh_le h hK hx (fun out => take_ne he out mu _) fun out o U U' hU hc =>
      hf _ _ U U' _ (Free.shown _ _ _ _) hU hc ?_
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))

end Gyre.Unfiltered.Met
