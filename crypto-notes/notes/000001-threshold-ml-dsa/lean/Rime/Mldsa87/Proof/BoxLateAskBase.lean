import Rime.Mldsa87.Proof.BoxLateDefs
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Common
open Rime.Core.Late (mean_each_two)
open Rime.Lemmas.GadgetBinding (piPMF)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn} {A : Mat}
  {G : (z : Deep ρ W) → z.Ans}
theorem mean_outs (N : Pair) (y : Img ρ) (u : Mixes ρ) (p : Fin ρ.K → Option Pick) (Φ : Outs ρ → ℝ≥0∞) :
    mean (nonces O A y u) (fun z => mean (each ρ.K fun k => toss ρ N (p k) (z k).1) fun f =>
      Φ fun k => (f k, worth N y.cols (u k) (p k) (z k))) = mean (each ρ.K fun k => out O A N y k (u k) (p k)) Φ :=
  (mean_each_two (fun k => member ρ .real A (y.cell O A k (u k)) 0) (fun k z => toss ρ N (p k) z.1)
    (fun k z b => (b, worth N y.cols (u k) (p k) z)) Φ).symm
theorem give_quiet {b : Book ρ W} {n : Fin W.qC} {a : Slot ρ W} {c : Content ρ W} {f : Fin ρ.K → Bool} {x : Fin ρ.K → Bytes}
    (h : ∀ k, ¬ (b.note n c f).Released a c k) : b.give n a c f x = b.note n c f := by
  unfold Book.give
  have e : (List.finRange ρ.K).filter (fun k => decide ((b.note n c f).Released a c k)) = [] :=
    List.filter_eq_nil_iff.2 fun k _ => by simp [h k]
  simp only [e, List.map_nil, List.nil_append]
theorem filter_self (x : Content ρ W) (f : Fin ρ.K → Bool) :
    Option.filter (fun y : Content ρ W × (Fin ρ.K → Bool) => decide (y.1 = x)) (some (x, f)) = some (x, f) :=
  Option.filter_eq_some_iff.2 ⟨rfl, by simp⟩
variable {said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool))} {z : Fin W.qC → Fin ρ.K → Vec 7 Fq} {a : Slot ρ W}
  {n : Fin W.qC} {i : Fin ρ.n} {c : Fin W.qC × Dig} {f : Fin ρ.K → Bool} {o : Outs ρ}
theorem known_after (hm : a.mates i = some n) (hn : said n = none) (hu : ∀ j n', a.mates j = some n' → n' = n → j = i)
    (o' : Fin ρ.n → Outs ρ) (j : Fin ρ.n) :
    (known (update said n (some (.inl c, fun k => (o k).1))) (update z n fun k => (o k).2) a (.inl c) j).getD (o' j) =
      (known said z a (.inl c) j).getD (update o' i o j) := by
  by_cases e : j = i
  · subst e
    simp only [known, hm, Option.bind_some, update_self, filter_self, Option.map_some, Option.getD_some, hn,
      Option.filter_none, Option.map_none, Option.getD_none]
  · rw [update_of_ne e]
    unfold known
    cases hj : a.mates j with
    | none => rfl
    | some n' =>
      have : n' ≠ n := fun k => e (hu j n' hj k)
      simp only [Option.bind_some, update_of_ne this]
theorem mean_rest (sh : Fin ρ.n → Option (Pieces ρ W)) (x : Fin W.qC → Img ρ) (hm : a.mates i = some n) (hn : said n = none)
    (hu : ∀ j n', a.mates j = some n' → n' = n → j = i) (Φ : Plan ρ → ℝ≥0∞) :
    mean (rest O A G sh x said z a c) Φ = mean (fresh O A G sh x a c i) fun o =>
      mean (rest O A G sh x (update said n (some (.inl c, fun k => (o k).1))) (update z n fun k => (o k).2) a c) Φ := by
  unfold rest
  rw [mean_map, mean_each_update _ i]
  refine mean_congr _ fun o _ => ?_
  rw [mean_map]
  exact mean_congr _ fun o' _ => congrArg Φ (congrArg (planOf (honest a.S)) (funext fun j => (known_after hm hn hu o' j).symm))
theorem plan_released {b : Book ρ W} (o' : Fin ρ.n → Outs ρ) (k : Fin ρ.K) (h : b.Released a (.inl c) k) :
    (planOf (honest a.S) (fun j => (known b.said z a (.inl c) j).getD (o' j)) k).2 = some (a.sum fun n => z n k) := by
  have e (j) (hj : j ∈ honest a.S) : ∃ n f, a.mates j = some n ∧ b.said n = some (.inl c, f) ∧ f k ∧
      (known b.said z a (.inl c) j).getD (o' j) = fun k => (f k, z n k) := by
    obtain ⟨n, hn, f, e, hf⟩ := h j hj
    have hn' : a.mates j = some n := hn
    exact ⟨n, f, hn', e, hf, by simp only [known, hn', Option.bind_some, e, filter_self, Option.map_some, Option.getD_some]⟩
  unfold planOf
  rw [if_pos fun j hj => by obtain ⟨n, f, -, -, hf, e⟩ := e j hj; dsimp only; rw [e]; exact hf]
  refine congrArg some (sum_congr rfl fun j hj => ?_)
  obtain ⟨n, f, hn, -, -, e⟩ := e j hj
  dsimp only; rw [e, hn]; rfl
end Rime.Mldsa87.Box.Late
