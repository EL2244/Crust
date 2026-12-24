import Gyre.Unfiltered.Proof.Base2
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Met
open Classical Finset
open scoped ENNReal

variable {α β : Type}

def Split (set T T' : Table) : Prop := ∀ x, T x = (set x).or (T' x)
def Covers (K : Finset Bytes) (T : Table) : Prop := ∀ x, T x ≠ none → x ∈ K
def bare (s : St) : St := { s with set := fun _ => none }

theorem bare_hash (s : St) : (bare s).hash = Coin.call := rfl

theorem tsum_le_add {ι : Type} (w : PMF ι) {f g : ι → ℝ≥0∞} {ε : ℝ≥0∞} (h : ∀ a, w a ≠ 0 → f a ≤ g a + ε) :
    ∑' a, w a * f a ≤ ∑' a, w a * g a + ε := by
  calc ∑' a, w a * f a ≤ ∑' a, (w a * g a + w a * ε) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : w a = 0
        · simp [ha]
        · rw [← mul_add]; exact mul_le_mul_right (h a ha) _
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, w.tsum_coe, one_mul]

theorem prob_ask_some {x : Bytes} {k : Out → Coin.P Bool} {T : Table} {o : Out} (h : T x = some o) :
    prob (.ask x k) T = prob (k o) T := by
  simp only [prob, Coin.law, h]

theorem prob_ask_none {x : Bytes} {k : Out → Coin.P Bool} {T : Table} (h : T x = none) :
    prob (.ask x k) T = ∑' o, PMF.uniformOfFintype Out o * prob (k o) (Function.update T x (some o)) := by
  simp only [prob, Coin.law, h, PMF.bind_apply]

theorem prob_coin (n : ℕ) (k : Fin (n + 1) → Coin.P Bool) (T : Table) :
    prob (.coin n k) T = ∑' i, PMF.uniformOfFintype (Fin (n + 1)) i * prob (k i) T := by
  simp only [prob, Coin.law, PMF.bind_apply]

theorem prob_ret (b : Bool) (T : Table) : prob (.ret b) T = if b then 1 else 0 := by
  cases b <;> simp [prob, Coin.law]

theorem couple_of {s : St} {T T' : Table} (h : Split s.set T T') (x : Bytes) {f g : Out → Coin.P Bool} {ε : ℝ≥0∞}
    (hf : ∀ o U U', Split s.set U U' → (∀ y, U y ≠ none → y = x ∨ T y ≠ none) → prob (f o) U ≤ prob (g o) U' + ε) :
    prob (Coin.call x >>= f) T ≤ prob (s.hash x >>= g) T' + ε := by
  have hx := h x
  unfold St.hash
  rcases hs : s.set x with _ | o
  · rw [hs, Option.none_or] at hx
    simp only [Option.elim_none, call_bind]
    rcases ht : T' x with _ | o
    · rw [prob_ask_none ht, prob_ask_none (hx.trans ht)]
      refine tsum_le_add _ fun o _ => hf o _ _ (fun y => ?_) fun y hy => ?_
      · by_cases hy : y = x
        · subst hy; simp [hs]
        · simpa [Function.update_of_ne hy] using h y
      · by_cases hyx : y = x
        · exact .inl hyx
        · exact .inr (by simpa [Function.update_of_ne hyx] using hy)
    · rw [prob_ask_some ht, prob_ask_some (hx.trans ht)]
      exact hf o _ _ h fun y hy => .inr hy
  · rw [hs, Option.some_or] at hx
    simp only [Option.elim_some, call_bind, pure_def, ret_bind]
    rw [prob_ask_some hx]
    exact hf o _ _ h fun y hy => .inr hy

theorem couple {s : St} {T T' : Table} {K : Finset Bytes} (h : Split s.set T T') (hK : Covers K T) (x : Bytes)
    {f g : Out → Coin.P Bool} {ε : ℝ≥0∞}
    (hf : ∀ o U U', Split s.set U U' → Covers (insert x K) U → prob (f o) U ≤ prob (g o) U' + ε) :
    prob (Coin.call x >>= f) T ≤ prob (s.hash x >>= g) T' + ε :=
  couple_of h x fun o U U' hU hc => hf o U U' hU fun y hy =>
    (hc y hy).elim (fun e => e ▸ mem_insert_self _ _) fun hy => mem_insert_of_mem (hK y hy)

theorem leaf_of_law {p : Coin.P α} {T : Table} {a : α} (h : Coin.law p T a ≠ 0) : Leaf p a := by
  rw [law_eq_run, ← PMF.mem_support_iff, PMF.support_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact leaf_of_run hr

theorem noAsk_le {p : Coin.P α} (hp : NoAsk p) {f g : α → Coin.P Bool} {T T' : Table} {ε : ℝ≥0∞}
    (h : ∀ a, Leaf p a → prob (f a) T ≤ prob (g a) T' + ε) : prob (p >>= f) T ≤ prob (p >>= g) T' + ε := by
  rw [hp.prob_bind, hp.prob_bind]
  exact tsum_le_add _ fun a ha => h a (leaf_of_law ha)

def Alike (set : Table) (p p' : Coin.P α) : Prop := ∀ (f g : α → Coin.P Bool) (T T' : Table), Split set T T' →
  (∀ a U U', Split set U U' → prob (f a) U ≤ prob (g a) U') → prob (p >>= f) T ≤ prob (p' >>= g) T'

theorem Alike.pure (set : Table) (a : α) : Alike set (Pure.pure a) (Pure.pure a) := fun _ _ T T' h hf => hf a T T' h

theorem Alike.hash (s : St) (x : Bytes) : Alike s.set (Coin.call x) (s.hash x) := fun f g T T' h hf => by
  simpa using couple_of (f := f) (g := g) (ε := 0) h x fun o U U' hU _ => by simpa using hf o U U' hU

theorem Alike.bind {set : Table} {p p' : Coin.P α} {k k' : α → Coin.P β} (hp : Alike set p p') (hk : ∀ a, Alike set (k a) (k' a)) :
    Alike set (p >>= k) (p' >>= k') := fun f g T T' h hf => by
  rw [bind_assoc, bind_assoc]
  exact hp _ _ T T' h fun a U U' hU => hk a f g U U' hU hf

theorem alike_verify (s : St) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 6 Fq) (f : Forgery) :
    Alike s.set (verify Coin.call rho A t f) (verify s.hash rho A t f) := by
  unfold verify recompute
  refine .bind (.bind (.hash s _) fun _ => .bind (.hash s _) fun _ => .bind (.hash s _) fun _ => .pure _ _) ?_
  rintro ⟨mu, w1⟩
  exact .bind (.hash s _) fun _ => .pure _ _

theorem wins_le {s : St} {T T' : Table} (h : Split s.set T T') (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq)
    (f : Forgery) : prob (wins A rho t f (bare s)) T ≤ prob (wins A rho t f s) T' := by
  refine alike_verify s rho A t f _ _ T T' h fun b U U' _ => ?_
  simp only [pure_def, prob_ret]
  exact le_rfl

end Gyre.Unfiltered.Met
