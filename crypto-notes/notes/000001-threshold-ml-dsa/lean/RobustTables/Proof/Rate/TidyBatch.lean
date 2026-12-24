import RobustTables.Proof.Rate.Plan
import RobustTables.Proof.Sound.Books

/-! # What a batch gives, on each path -/
noncomputable section
namespace RobustTables.Rate.Tidied
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {σ α β : Type} {step : (x : Bytes ⊕ X.Order) → σ → Two (fun _ => Out) Order.Reply x → σ → Prop} {s t : σ}

theorem ok_bind {x : X.Work α} {f : α → X.Work β} {b : β} (h : Path step (x >>= f).run s (.ok b) t) :
    ∃ a u, Path step x.run s (.ok a) u ∧ Path step (f a).run u (.ok b) t := (path_run_bind.1 h).resolve_left fun ⟨_, _, e⟩ => by cases e
theorem ok_mapM {f : Name → X.Work Stock} (hf : ∀ a s y t, Path step (f a).run s (.ok y) t → y.attempt = a) {l : List Name} {x : List Stock}
    (h : Path step (l.mapM f).run s (.ok x) t) : x.map (·.attempt) = l := by
  induction l generalizing s x with
  | nil => rw [List.mapM_nil] at h; cases (path_run_pure.1 h).1; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, u, h₁, h⟩ := ok_bind h
    obtain ⟨z, w, h₂, h⟩ := ok_bind h
    cases (path_run_pure.1 h).1
    obtain rfl := (path_run_pure.1 h).2
    exact congrArg₂ List.cons (hf _ _ _ _ h₁) (ih h₂)
/-- A batch with no event gives its attempts outside a set of `size` of them. -/
theorem prepare_ok {A : Mat} {b size : ℕ} {x : List Stock} (hs : size ≤ #(X.attempts b).toFinset) (h : Path step (prepare (X := X) A b size).run s (.ok x) t) :
    ∃ K ⊆ (X.attempts b).toFinset, #K = size ∧ x.map (·.attempt) = (X.attempts b).filter (· ∉ K) := by
  unfold prepare at h
  iterate 4 obtain ⟨_, _, -, h⟩ := ok_bind h
  obtain ⟨K, _, hK, h⟩ := ok_bind h
  iterate 7 obtain ⟨_, _, -, h⟩ := ok_bind h
  obtain ⟨K', hK, e⟩ := path_run_lift.1 hK
  cases e
  replace hK := (path_sample.1 hK).1
  rw [subsets, dif_pos (powersetCard_nonempty.2 hs), PMF.mem_support_uniformOfFinset_iff, mem_powersetCard] at hK
  refine ⟨K, hK.1, hK.2, ok_mapM (fun a _ y _ h => ?_) h⟩
  obtain ⟨_, _, -, h⟩ := ok_bind h
  cases (path_run_pure.1 h).1; rfl
/-- The number of attempts outside such a set. -/
theorem length_outside {l : List Name} (nd : l.Nodup) {K : Finset Name} (sub : K ⊆ l.toFinset) : (l.filter (· ∉ K)).length + #K = l.length := by
  rw [← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter, show ({a ∈ l.toFinset | decide (a ∉ K) = true} : Finset ℕ) = l.toFinset \ K by ext; simp,
    card_sdiff_add_card_eq_card sub, List.toFinset_card_of_nodup nd]

end RobustTables.Rate.Tidied
