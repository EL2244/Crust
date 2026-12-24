import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Proof.Adaptive.Event
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal

namespace Union
section
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}
theorem map_then (f : α → β) (p : Prog Q R σ) (g : σ → Prog Q R α) : f <$> (p >>= g) = p >>= fun a => f <$> g a :=
  Law.bind_assoc ..
theorem lazy_test (ν : (z : Z) → PMF (V z)) (q : Prog Z V β) (T : Tab V) (E : β → Prop) [DecidablePred E] :
    lazy ν ((fun b => decide (E b)) <$> q) T true = avg (lazyT ν q T) fun r => if E r.1 then 1 else 0 := by
  refine (congrArg (· true) (lazy_bind q _ T)).trans ((bind_true _ _).trans (congrArg _ (funext fun r => ?_)))
  show PMF.pure (decide (E r.1)) true = _
  by_cases e : E r.1 <;> simp [e]
theorem lazy_union {ι : Type} (ν : (z : Z) → PMF (V z)) (q : Prog Z V β) (T : Tab V) (E : β → Prop) (l : Finset ι)
    (F : ι → β → Prop) [DecidablePred E] [∀ i, DecidablePred (F i)] (c : ∀ b, E b → ∃ i ∈ l, F i b) :
    (lazy ν ((fun b => decide (E b)) <$> q) T true).toReal ≤
      ∑ i ∈ l, (lazy ν ((fun b => decide (F i b)) <$> q) T true).toReal := by
  rw [← ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => PMF.apply_ne_top _ _) ?_
  simp only [lazy_test]
  refine (avg_le_avg (F' := fun r => ∑ i ∈ l, if F i r.1 then 1 else 0) fun r _ => ?_).trans (le_of_eq ?_)
  · split
    · obtain ⟨i, hi, e⟩ := c _ ‹_›
      exact le_of_eq_of_le (if_pos e).symm
        (single_le_sum (f := fun i => if F i r.1 then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hi)
    · exact zero_le
  · unfold avg
    simp only [mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
end

variable {ρ : Row} {W : World ρ.n}
def core (f : Output ρ W) (s : Model.State ρ W) : X (signer ρ W) (Option (Dig × Bytes × Bytes)) :=
  s.description.elim (pure none) fun p => do
    (← (check p f.recoveryData).run).elim (pure none) fun g => do
      let msg := format f.ctx f.msg
      let a ← pointOf (fun y => call (Ora.f y)) g.pk msg f.sig
      pure (if f.ctx.length < 256 then a.map (g.gid, msg, ·) else none)
theorem judge_core (E : Dig → Bytes → Bytes → Prop) (f : Output ρ W) (s : Model.State ρ W) :
    judge E f s = (fun o => decide (∃ v ∈ o, E v.1 v.2.1 v.2.2)) <$> core f s := by
  unfold judge core
  cases s.description with
  | none => simp
  | some p =>
    simp only [Option.elim_some, map_then]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => simp
    | some g =>
      simp only [Option.elim_some, map_then, map_pure]
      refine congrArg _ (funext fun a => congrArg pure (decide_eq_decide.2 ?_))
      by_cases h : f.ctx.length < 256 <;> cases a <;> simp [h]
variable (Φ : Face (signer ρ W)) (x : Tests)
def run (A : Player Φ (Output ρ W)) : Prog Φ.Z Φ.V (Option (Dig × Bytes × Bytes) × State ρ W) :=
  play (opening.via Φ.text) (host Φ x) (fun f s => (·, s) <$> (core f s.1).via Φ.text) A
theorem judged_run (E : State ρ W → Dig → Bytes → Bytes → Prop) (A : Player Φ (Output ρ W)) : (judged Φ x E).chance A =
    (lazy Φ.ν ((fun r => decide (∃ v ∈ r.1, E r.2 v.1 v.2.1 v.2.2)) <$> run Φ x A) (fun _ => none) true).toReal := by
  unfold judged
  rw [chance_on]
  simp only [run, play, map_then, judge_core, Hop.via_map, Functor.map_map]
end Union

variable {ρ : Row} {W : World ρ.n}
theorem judged_le_sum (Φ : Face (signer ρ W)) (x : Tests) {ι : Type} (I : Finset ι) (E : State ρ W → Dig → Bytes → Bytes → Prop)
    (E' : ι → State ρ W → Dig → Bytes → Bytes → Prop) (h : ∀ s gid msg y, E s gid msg y → ∃ i ∈ I, E' i s gid msg y)
    (A : Player Φ (Output ρ W)) : (judged Φ x E).chance A ≤ ∑ i ∈ I, (judged Φ x (E' i)).chance A := by
  simp only [Union.judged_run]
  exact Union.lazy_union _ _ _ (fun r : Option (Dig × Bytes × Bytes) × State ρ W => ∃ v ∈ r.1, E r.2 v.1 v.2.1 v.2.2) _
    (fun i r => ∃ v ∈ r.1, E' i r.2 v.1 v.2.1 v.2.2)
    fun r ⟨v, hv, e⟩ => (h _ _ _ _ e).imp fun i b => ⟨b.1, v, hv, b.2⟩

theorem fits_some {c : ℕ} {k : Counts} {least : Prop} {weak : Bool} (hc : weak = true → c ≤ ρ.n) {s : State ρ W} {gid : Dig}
    {msg y : Bytes} (w : Wins c k least weak s gid msg y) : ∃ C ∈ guesses ρ.n c weak, Fits k least weak C s gid msg := by
  cases weak with
  | false =>
    simp only [Wins, Bool.false_eq_true, if_false] at w
    exact ⟨s.2.bad, by simpa [guesses] using w.1, by simp [Fits]⟩
  | true =>
    simp only [Wins, if_true] at w
    obtain ⟨few, -, ⟨j, hj, hl⟩, -⟩ := w
    have sub : spent s gid msg ⊆ univ.erase j := fun i hi => mem_erase.2 ⟨fun e => hj (e ▸ hi), mem_univ i⟩
    have big : c - 1 ≤ #(univ.erase j) := by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
      exact Nat.sub_le_sub_right (hc rfl) 1
    obtain ⟨C, a, b, e⟩ := exists_subsuperset_card_eq sub (Nat.le_sub_one_of_lt few) big
    refine ⟨C, by simp [guesses, mem_powersetCard, e], ?_⟩
    simp only [Fits, if_true]
    exact ⟨a, j, fun h => (mem_erase.1 (b h)).1 rfl, hl⟩

theorem card_weak (n c : ℕ) : #(guesses n c true) = n.choose (c - 1) := by
  simp [guesses, card_powersetCard]
theorem card_released (n c : ℕ) : #(guesses n c false) = ∑ f ∈ range c, n.choose f := by
  have fib (f : ℕ) (hf : f ∈ range c) : {C ∈ guesses n c false | #C = f} = univ.powersetCard f := by
    ext C
    simp only [guesses, Bool.false_eq_true, if_false, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_range.1 hf, h⟩⟩
  rw [card_eq_sum_card_fiberwise (f := fun C : Finset (Fin n) => #C) (t := range c) fun C hC => by
    simpa [guesses] using hC]
  exact sum_congr rfl fun f hf => by rw [fib f hf, card_powersetCard, card_univ, Fintype.card_fin]
theorem sum_le_card_mul {ι : Type} (S : Finset ι) (f : ι → ℝ) (b : ℝ) (h : ∀ C ∈ S, f C ≤ b) : ∑ C ∈ S, f C ≤ #S * b :=
  (sum_le_card_nsmul S f b h).trans_eq (nsmul_eq_mul ..)

theorem few_heavy {c : ℕ} (k : Counts) (s : Model.State ρ W) (D : Finset (Fin ρ.n))
    (heavy : #{j : Fin ρ.n | k.qG < s.runs.countP (·.1 = j)} ≤ ρ.n - c) (hc : c ≤ ρ.n) (hD : #D < c) :
    ∃ j ∉ D, s.runs.countP (·.1 = j) ≤ k.qG := by
  by_contra no
  push Not at no
  have cover : (univ : Finset (Fin ρ.n)) ⊆ D ∪ univ.filter fun j : Fin ρ.n => k.qG < s.runs.countP (·.1 = j) := fun j _ => by
    by_cases hj : j ∈ D
    · exact mem_union_left _ hj
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ j, no j hj⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ, Fintype.card_fin] at size
  omega
end Rime.Mldsa87.MaskedForm.Model.Adaptive
