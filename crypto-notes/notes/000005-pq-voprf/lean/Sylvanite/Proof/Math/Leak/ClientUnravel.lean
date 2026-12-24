import Sylvanite.Proof.Math.Quantum.CC
import Sylvanite.Proof.Math.Protocol.Bytes.SeedsGen
/-! Programs that are close under every classical oracle are close under quantum ones: a program of
Kraus operators is a random walk on vectors. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy Seeds
variable {B : Type} [Fintype B] {α : Type}

theorem nsq_lt (ψ : Vec B) : nsq ψ ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ => by simp

theorem nsq_mul_div {a : ℝ≥0∞} {ψ : Vec B} (h : a ≤ nsq ψ) : nsq ψ * (a / nsq ψ) = a := by
  by_cases h0 : nsq ψ = 0
  · rw [h0, zero_mul]; exact (le_zero_iff.1 (h0 ▸ h)).symm
  · exact ENNReal.mul_div_cancel h0 (nsq_lt ψ)

/-- The result and the final vector, or nothing for the weight that is lost. -/
theorem Sub.unravel {m : KProg B α} (hm : Sub m) (ψ : Vec B) :
    ∃ p : PMF (Option (α × Vec B)), ∀ f : α → Vec B → ℝ≥0∞, (∀ a φ, f a φ ≤ nsq φ) →
      wp m f ψ = nsq ψ * Ex p fun o => o.elim 0 fun x => f x.1 x.2 / nsq x.2 := by
  induction hm generalizing ψ with
  | pure a => exact ⟨.pure (some (a, ψ)), fun f hf => by
      rw [ex_pure]; exact (nsq_mul_div (hf a ψ)).symm⟩
  | sample p k _ ih =>
    choose q hq using fun b => ih b ψ
    refine ⟨p.bind q, fun f hf => ?_⟩
    rw [ex_bind, Ex, ← ENNReal.tsum_mul_left]
    simp only [wp, hq _ f hf, mul_left_comm]
  | query i k hi _ ih =>
    choose q hq using fun j => ih j (i.2 j ψ)
    have le (j) : nsq (i.2 j ψ) ≤ nsq ψ :=
      (Finset.single_le_sum (f := fun j => nsq (i.2 j ψ)) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (hi ψ)
    have hs : ∑ j, nsq (i.2 j ψ) / nsq ψ ≤ 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact ENNReal.div_le_of_le_mul (by simpa using hi ψ)
    let w : PMF (Option (Fin i.1)) := PMF.ofFintype
      (fun o => o.elim (1 - ∑ j, nsq (i.2 j ψ) / nsq ψ) fun j => nsq (i.2 j ψ) / nsq ψ)
      (by rw [Fintype.sum_option]; exact tsub_add_cancel_of_le hs)
    refine ⟨w.bind fun o => o.elim (.pure none) q, fun f hf => ?_⟩
    rw [ex_bind, Ex, tsum_fintype, Fintype.sum_option]
    simp only [Option.elim, ex_pure, mul_zero, zero_add, Finset.mul_sum, wp, hq _ f hf, w,
      PMF.ofFintype_apply, ← mul_assoc, nsq_mul_div (le _)]

variable {Q σ : Type} {R : Q → Type} [∀ q, Nonempty (R q)] {h : ∀ q, σ → KProg B (R q × σ)}
  (hh : ∀ q s, Sub (h q s))

open Classical in
/-- The oracle `h` as a random walk. -/
noncomputable def walk (q : Q) : Option (σ × Vec B) → PMF (R q × Option (σ × Vec B))
  | none => .pure (Classical.arbitrary _, none)
  | some s => ((hh q s.1).unravel s.2).choose.map fun o => o.elim (Classical.arbitrary _, none)
      fun x => (x.1.1, if nsq x.2 = 0 then none else some (x.1.2, x.2))

theorem walk_none (c : Comp Q R α) : ∀ o ∈ (c.run (walk hh) none).support, o.2 = none :=
  run_inv (walk hh) (· = none) (by rintro q _ rfl o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; rfl)
    c none rfl

theorem wp_walk (c : Comp Q R α) {F : α × σ → Vec B → ℝ≥0∞} (hF : ∀ a φ, F a φ ≤ nsq φ) (s ψ) :
    wp (c.sim h s) F ψ = nsq ψ * Ex (c.run (walk hh) (some (s, ψ)))
      fun o => o.2.elim 0 fun t => F (o.1, t.1) t.2 / nsq t.2 := by
  induction c generalizing s ψ with
  | pure a => rw [run_pure, ex_pure]; exact (nsq_mul_div (hF _ ψ)).symm
  | sample p k ih =>
    rw [run_sample, ex_bind, Ex, ← ENNReal.tsum_mul_left]
    simp only [sim_sample, wp, ih, mul_left_comm]
  | query q k ih =>
    have le (o : R q × σ) (φ) : wp ((k o.1).sim h o.2) F φ ≤ nsq φ :=
      (wp_mono _ hF φ).trans (wp_nsq_le (Sub.sim hh _ _) φ)
    rw [sim_query, wp_bind, ((hh q s).unravel ψ).choose_spec _ le, run_query, ex_bind, walk, ex_map]
    congr 2; funext o
    have dead (r) : Ex ((k r).run (walk hh) none)
        (fun o => o.2.elim 0 fun t => F (o.1, t.1) t.2 / nsq t.2) = 0 :=
      le_zero_iff.1 (ex_le_of_le _ fun o ho => by rw [walk_none hh _ o ho]; exact le_rfl)
    rcases o with _ | ⟨x, φ⟩
    · exact (dead _).symm
    · dsimp only [Option.elim]
      split_ifs with h0
      · rw [le_zero_iff.1 ((le x φ).trans h0.le), ENNReal.zero_div]; exact (dead _).symm
      · rw [ih, mul_comm, mul_div_assoc, ENNReal.div_self h0 (nsq_lt φ), mul_one]; rfl

include hh in
theorem wp_le_of_RC {c c' : Comp Q R α} {ε} (e : RC ε c c') {F : α × σ → Vec B → ℝ≥0∞}
    (hF : ∀ a φ, F a φ ≤ nsq φ) (s ψ) :
    wp (c.sim h s) F ψ ≤ wp (c'.sim h s) F ψ + ε * nsq ψ := by
  rw [wp_walk hh c hF, wp_walk hh c' hF, mul_comm ε, ← mul_add]
  gcongr
  refine (e _ _ _).ex_le _ fun o => ?_
  rcases o with ⟨a, _ | t⟩
  · exact zero_le
  · exact ENNReal.div_le_of_le_mul (by simpa using hF _ _)

end Sylvanite.Quantum
