import Quantum.Proof.BaseServe
import MoulinHelped.Proof.Blame.Plan
import MoulinHelped.Proof.FlowStStage
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {t : Task G} {s : Finset (Party G)} {f : ℕ}

theorem lined_pi {ι V : Type} [AddCommGroup V] [Module Twin V] {v : Party G → ι → V}
    (h : ∀ x, ∃ c, ∀ j ∈ s, v j x = curve f c (G.point j)) : ∃ c, ∀ j ∈ s, v j = curve f c (G.point j) := by
  choose c hc using h
  exact ⟨fun m x => c x m, fun j hj => funext fun x => by simp [hc x j hj, curve, Finset.sum_apply]⟩
theorem lined_twin {a : Party G → Fp} {b : Party G → Fq} {α : ℕ → Fp} {β : ℕ → Fq}
    (ha : ∀ j ∈ s, a j = ∑ m ∈ range (f + 1), (G.point j : Fp) ^ m * α m)
    (hb : ∀ j ∈ s, b j = ∑ m ∈ range (f + 1), (G.point j : Fq) ^ m * β m) :
    ∃ c : ℕ → Twin, ∀ j ∈ s, (a j, b j) = curve f c (G.point j) :=
  ⟨fun m => (α m, β m), fun j hj => by ext <;> simp [curve, Prod.fst_sum, Prod.snd_sum, ha j hj, hb j hj]⟩
theorem vals_curve_fst (c : ℕ → Vals) (e n : ℕ) : (curve f c e n).1 = ∑ m ∈ range (f + 1), (e : Fp) ^ m * (c m n).1 := by
  simp [curve, Finset.sum_apply, Prod.fst_sum]
theorem vals_curve_snd (c : ℕ → Vals) (e n : ℕ) : (curve f c e n).2 = ∑ m ∈ range (f + 1), (e : Fq) ^ m * (c m n).2 := by
  simp [curve, Finset.sum_apply, Prod.snd_sum]
theorem held_on_curve {P : Plan} {x : Affine} {top : ℕ} (hx : Below (if · then top else 0) x) {j : Party G} {o : PartyState G} {c : ℕ → Vals}
    (hc : P.points t j o true = curve f c (G.point j)) : P.eval t j o x = ∑ m ∈ range (f + 1), (G.point j : Fp) ^ m *
      (x.linear (fun b n => if b then (c m n).1 else 0) + if m = 0 then x 0 else 0) := by
  have e : P.eval t j o x = x (∑ m ∈ range (f + 1), (G.point j : Fp) ^ m • fun (b : Bool) n => if b then (c m n).1 else 0) := by
    refine hx _ _ fun b k hk => ?_
    cases b
    · simp at hk
    · simp [hc, vals_curve_fst, Finset.sum_apply]
  rw [e, congrFun (AffineMap.decomp x)]
  simp [map_sum, mul_add, sum_add_distrib]
theorem lined_entry {P : Plan} {out : Outputs Affine} (hout : ∀ x k, Below (if · then P.kept else 0) (out.shared x k)) (r : Broadcast G)
    {o : Party G → PartyState G} (h : ∃ c, ∀ j ∈ t.parties \ G.corrupt, P.points t j (o j) true = curve t.f c (G.point j)) (pad : Party G → Vals)
    (u : ℕ → Vals) : Lined t fun j =>
      Function.update ((P.ended t out r).out j (o j) + Pi.single .pad (pad j)) .key (curve t.f u (G.point j)) := by
  obtain ⟨c, hc⟩ := h
  refine lined_pi fun x => ?_
  by_cases h1 : x = .pad
  · exact ⟨0, fun j _ => by simp [h1, curve]⟩
  by_cases h2 : x = .key
  · exact ⟨u, fun j _ => by subst h2; simp⟩
  simp only [Function.update_of_ne h1, Function.update_of_ne h2, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero]
  refine lined_pi fun k => ?_
  have zero (j : Party G) : (0 : Fq) = ∑ m ∈ range (t.f + 1), (G.point j : Fq) ^ m * 0 := by simp
  have at' (p : Prop) [Decidable p] (n : ℕ) (j) (hj : j ∈ t.parties \ G.corrupt) : (if p then (P.points t j (o j) true n).2 else 0) =
      ∑ m ∈ range (t.f + 1), (G.point j : Fq) ^ m * if p then (c m n).2 else 0 := by
    split_ifs
    · rw [hc j hj, vals_curve_snd]
    · simp
  cases x
  case tieMask => exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (t.attempts = 0 ∧ k < 1301) k)
  case nonce τ =>
    exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' ((out.revealed τ).isSome ∧ k < 2816) (2816 * candidateOf t r τ + k))
  case macKeys =>
    let n : ℕ × ℕ := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
    exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (k < n.2) (n.1 + k))
  case tagTest => exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (t.attempts = 0 ∧ k < 112) (2629 + k))
  all_goals exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) fun j _ => zero j

theorem last_of_reach {β : Type} {p : Program Affine β} {top n last st cl pr seen b l} {γ γ' : List (Got G)}
    (hp : p.Within top last n st cl pr) (h : reach p n seen γ = some (.inl (b, l, γ'))) : last b := by
  induction γ generalizing p n seen st cl pr with
  | nil => cases p <;> simp_all [reach, Program.Within]
  | cons g γ ih =>
    cases p with
    | done b' => cases h; exact hp
    | fail => cases h
    | step c k => exact ih (hp.2.2.2.2.2.2 _ (by simp)) h
theorem done_ended {P : Plan} (fits : P.Fits t) (hn : t.receivers = ∅) {γ : List (Got G)} {κ : PrepResult G} (h : P.stage t γ = some (.inr κ)) :
    ∃ out r, κ = P.ended t out r ∧ ∀ x k, Below (if · then P.kept else 0) (out.shared x k) := by
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · simp [Plan.stage] at h
  · simp [Plan.stage] at h
  · simp [Plan.stage, hn, Plan.engineStage] at h
  simp only [Plan.stage, if_pos hn, Plan.engineStage] at h
  split_ifs at h
  rcases e' : reach (P.program (signsOf g₃.1.sum) (candidateOf t g₃.1)) P.start (squares P g₃.1) γ with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨⟨c, cur, s⟩⟩
    <;> rw [e'] at h
  · cases h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := checkStage_inr h
    exact ⟨out, _, rfl, (last_of_reach (fits.within _ _) e').1⟩
  · simp at h
end MoulinHelped
