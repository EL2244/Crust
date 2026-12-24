import Graupel.Outside.Witness.GameSpec
import Graupel.Witness.Correct
import Graupel.Witness.Delivery.EveryBlock
import Graupel.Witness.Bound
import Graupel.Witness.RunBase
/-! The premises of the claims on outside evaluators, and the figures -/
noncomputable section
namespace Graupel.Outside.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
set_option maxRecDepth 100000

theorem carried : Carried := fun E value reject κ => by
  have lock (i T b k c v' j) : (split E).evaluator.lockInput i T (E.ctNonce b, b, E.passes b) k c v' j = E.lockInput i T b k c v' j := by
    unfold Evaluator.lockInput; rw [value, reject]; rfl
  constructor
  · intro h
    refine ⟨fun α k p => h.nonce α k p, fun α k c i p g => ?_, fun α k c v' i j p g => ?_⟩
    · rw [value, reject]; exact h.test α k c i p g
    · rw [← lock]; exact h.product α k c v' i j p g
  · intro h
    refine ⟨fun α k p => h.nonce α k p, fun α k c i p g => ?_, fun α k c v' i j p g => ?_⟩
    · have := h.test α k c i p g
      rw [value, reject] at this; exact this
    · have := h.product α k c v' i j p g
      rw [← lock] at this; exact this
theorem split_correct {E : Evaluator} {ε} (alike : E.Alike) (h : E.Correct ε) : (split E).evaluator.Correct ε := by
  unfold Evaluator.Correct at h ⊢
  simpa only [carried E alike.value alike.reject] using h
theorem encodes (E : Evaluator) : ∃ encode : Vouched (split E) → Bytes, Injective encode := by
  let d (x : Digests (split E)) : (Fin 8 → Digest × Digest) × Digest × Prop := (x.halves, x.rest, x.bounds)
  have hd : Injective d := fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by cases e; rfl
  let f : Vouched (split E) → (Digest × Fin 8 × ((Fin 8 → Digest × Digest) × Digest × Prop)) ⊕
      (Digest × Attempt × Seed × Option (Fin P4) × Digest × Digest)
    | .block sid b x => .inl (sid, b, d x)
    | .value bid a c h => .inr (bid, a, c, none, h)
    | .verdict bid a c v h => .inr (bid, a, c, some v, h)
  have hf : Injective f := by
    rintro (_ | _ | _) (_ | _ | _) e <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, Option.some.injEq] at e
    · obtain ⟨rfl, rfl, e⟩ := e; rw [hd e]
    all_goals simp_all
  have : Countable (Vouched (split E)) := hf.countable
  obtain ⟨n, hn⟩ := exists_injective_nat (Vouched (split E))
  exact ⟨fun s => List.replicate (n s) 0, fun _ _ e => hn (by simpa using congrArg List.length e)⟩
theorem met : Met := by
  obtain ⟨E₀, ⟨value, same, C, bounds, fits, test, runs₀⟩, -, passes, -⟩ := Evaluator.met
  let z (T : Table) : Table := { T with t := 0 }
  let E : Evaluator := { E₀ with
    eval T := E₀.eval (z T), ctValue T := E₀.ctValue (z T), ctReject T := E₀.ctReject (z T)
    valueAt _ T := E₀.ctValue (z T), rejectAt _ T := E₀.ctReject (z T), switch _ := Table.timesLockSecret }
  have runs : E.RunsCircuit := ⟨fun T => value (z T), fun T => same (z T), C, bounds, fits, test, fun T α p => runs₀ { T with T := 0 } α p⟩
  have alike : E.Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨E', all, ok', alike'⟩ := Luck.Every.everyBlock
  exact ⟨⟨E, runs, split_correct alike (Evaluator.circuit E runs alike), fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun T => passes (z T), encodes E⟩, split E', split_correct alike' ok', fun _ _ => all _, encodes E'⟩
theorem skipped : Skipped := by
  refine ⟨fun V K h γ => ⟨?_, fun e n k => ?_⟩, fun Λ γ t ne same => ?_⟩
  · have : high 0 = high 1 := funext fun _ => (by decide +kernel : high 0 0 = high 1 0)
    simp only [Build.calls, skipping, this]
  · have this (j : Member) : (if j ∈ γ.lists.members then some (update γ.entries e k j) else none) = if j ∈ γ.lists.members then some (γ.entries j) else none := by
      split_ifs with c
      exacts [by rw [update_of_ne fun u : j = e => n (u ▸ c)], rfl]
    simp only [Build.calls, skipping, this]
  intro l e
  have k : kidPart { γ.pub with t } = kidPart γ.pub := by simp only [kidPart, same]
  refine ⟨fun s => List.find?_eq_none.1 s (.group γ, .group { γ with pub.t := t }) (by simp [l]) ?_, List.find?_eq_none.2 fun x m => ?_⟩
  · exact decide_eq_true ⟨fun c => ne (congrArg (·.pub.t) (Hashed.group.inj c)).symm, e.symm⟩
  · obtain ⟨a, b⟩ := List.mem_product.1 m
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at a b
    obtain ⟨x, y⟩ := x
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp [Hashed.Apart, k]
theorem rows : Rows := fun Λ C D₀ out ins high few => by
  refine ⟨few.imp (fun h => (card_le_card fun e m => ?_).trans_lt h) fun h =>
    ((card_le_card fun e m => ?_).trans (card_image_le (f := member))).trans_lt h, fun i m => mem_union_right _ (mem_image_of_mem _ m)⟩
  · obtain ⟨a, b⟩ := mem_inter.1 m
    refine (mem_union.1 b).resolve_right fun c => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 c
    exact absurd (out _ a) (not_le.2 j.2)
  · obtain ⟨a, b⟩ := mem_inter.1 m
    exact (mem_union.1 b).resolve_left fun c => absurd (high _ c) (not_le.2 (ins _ a))
theorem atSize : AtSize := fun x hx Λ ahead e => by
  have out : ∀ e ∈ Λ.lists.outside, 128 ≤ e.val := by rw [e]; dsimp only; decide
  have ins : ∀ e ∈ Λ.lists.inside, e.val < 128 := by
    rw [e]; intro k m; have := (mem_filter.1 m).2; omega
  have three : #Λ.lists.outside = 3 := by rw [e]; dsimp only; decide
  have many : #Λ.lists.inside = 25 := by rw [e]; dsimp only; decide +kernel
  have n₁ : Λ.lists.n₁ = x.1 := by rw [e]
  have n₂ : Λ.lists.n₂ = x.2.1 := by rw [e]
  have low : #({j | j.val < 25} : Finset Party) = 25 := by decide +kernel
  have fit : x.1 ≤ 3 ∧ x.2.1 ≤ 25 ∧ x.2.2.1 ≤ 3 ∧ x.2.2.2 ≤ 25 ∧ (x.2.2.1 < x.1 ∨ x.2.2.2 < x.2.1) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨D₀, sub, c⟩ := exists_subset_card_eq (s := Λ.lists.outside) (n := x.2.2.1) (by omega)
  obtain ⟨C, sub', c'⟩ := exists_subset_card_eq (s := ({j | j.val < 25} : Finset Party)) (n := x.2.2.2) (by omega)
  exact ⟨by omega, by omega, D₀, sub, C, c, c', fun j m => (mem_filter.1 (sub' m)).2,
    rows Λ C D₀ out ins (fun e m => out e (sub m)) (by omega)⟩
theorem served : Served := by
  refine ⟨fun S tag pair e i p k m s => ?_, fun S Γ members encode listed e i ok mem same k m s => ?_⟩
  · have := law_sure G.dist (P := fun k : (tagged tag pair).Dealt => k.2.1 e i = k.2.2 i e) (p := dealTags pair)
      (fun g => by unfold dealTags; exact sure_skip fun _ => sure_skip fun _ => rfl) k m
    exact ⟨_, if_pos p, p, by rw [this]⟩
  · have := law_sure G.dist (P := fun k : (signed Γ members encode listed).Dealt => (k.1 e, k.2.1 e) ∈ Γ.keygen.support)
      (p := (signed Γ members encode listed).deal) (fun g v hv => by
        show (listed (fun e => (v e).1) e, (v e).2) ∈ _
        rw [same]
        rw [PMF.mem_support_iff, each_apply, prod_ne_zero_iff] at hv
        exact hv e (mem_univ _)) k m
    obtain ⟨σ, a, b⟩ := ok _ this (encode s)
    exact ⟨σ, a, mem, b⟩
open Real Graupel.Proof.Two.Flood Graupel.Sizes in
theorem figures : Figures := by
  have n : 0 ≤ calls (2 ^ 84 + 9000 * 2 ^ 64 + 20 * 2 ^ 64) (2 ^ 64) / 2 ^ 255 ∧ calls (2 ^ 84 + 9000 * 2 ^ 64 + 20 * 2 ^ 64) (2 ^ 64) / 2 ^ 255 ≤ 1 / 2 ^ 168 := by
    norm_num [calls]
  obtain ⟨n0, n⟩ := n
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ)
  have a := least_le; have e := error_le
  have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t := two_le (x := -187.9) (-188) 1 10 1.0718 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (0 + calls (2 ^ 84 + 9000 * 2 ^ 64 + 20 * 2 ^ 64) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-136.4 : ℝ) :=
    power_le (a := -136.5) (by linarith) (le_trans (by norm_num at a n ⊢; linarith) b) (by norm_num) (by norm_num)
  simp only [Figures, bound, rejection_zero]
  exact le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by norm_num)))
    (add_le_add (add_le_add le_rfl e) (u.trans d))) (le_trans (by norm_num) c)
end Graupel.Outside.Control
