import LowerBounds.Copies.Proof.BurnedFree
import LowerBounds.Copies.Proof.BurnedSharp
import LowerBounds.Copies.Proof.BurnedRestart
/-! # Witnesses and controls for the count of burned blocks -/
noncomputable section
namespace LowerBounds.Copies.Burned
open Classical Finset
variable {N ℓ : ℕ}

theorem mean_le {f b : ℕ} (hf : f ≤ N) {g : List (Fin N) → ℕ} (hg : ∀ xs, xs.Nodup → xs.length = f → g xs ≤ b) :
    mean f g ≤ b := by
  refine (div_le_iff₀ (orders_pos hf)).2 ?_
  rw [mul_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun c hc =>
    Nat.cast_le.2 (hg _ (List.nodup_ofFn.2 (mem_filter.1 hc).2) List.length_ofFn)

/-- **Witness.** At 25 parties the design that lists all free parties meets the premises. It loses exactly 44 blocks to the
scheduler that spares the cheater. -/
theorem free_at_25 : Robust (freeDesign (N := 25) 17) 17 8 (8 - ·) ∧ ListsAllFree (freeDesign (N := 25) 17) ∧
    ∀ xs, xs.Nodup → xs.length = 8 → lost (freeDesign (N := 25) 17) (sparing (8 - ·)) xs = 44 := by
  refine ⟨freeDesign_robust 8, freeDesign_lists, fun xs nd len => ?_⟩
  obtain ⟨q, low⟩ := allFree.1 _ _ 8 _ xs (by norm_num) (freeDesign_robust 8) freeDesign_lists nd len
  have up := freeDesign_upper 8 _ xs nd len.le q
  rw [len, show ∑ j ∈ range 8, (8 - j + 1) = 44 by decide] at up
  exact le_antisymm up low

/-- **Witness and control.** At 25 parties some design meets the premises and loses between 40.7 and 42.4 blocks on average to
the strategy of `Sharp`. To the scheduler that spares the cheater it loses fewer than 44 on average, so the count of `AllFree`
needs lists of all free parties. -/
theorem narrow_at_25 : ∃ (D : Design 25) (σ : Fin 25 → List (Fin 25) → Strategy 25), Robust D 17 8 (8 - ·) ∧
    40.7 ≤ mean 8 (lost D (online σ)) ∧ mean 8 (lost D (online σ)) ≤ 42.4 ∧ mean 8 (lost D (sparing (8 - ·))) < 44 := by
  obtain ⟨D, R, up⟩ := close 8
  obtain ⟨σ, h⟩ := sharp 25 17 8 (by norm_num) (by norm_num)
  obtain ⟨q, -, low⟩ := h Unit (fun _ => 1) (fun _ => D) (by simp) (by simp) fun _ => R
  refine ⟨D, σ, R, by simpa using (low rfl).2.1 rfl, (up _ (q ())).2 rfl, ((up _ fun xs _ len => ?_).2 rfl).trans_lt (by norm_num)⟩
  exact quiet_of (k := 8) (fun x xs hx => (R.open (S := sparing (8 - ·)) (A := {x}) (by simp) hx).2.1) xs len

/-- The design that gives out one round in each stage, on all parties but the earlier cheaters, and then waits. -/
def once (ℓ : ℕ) : Design N := fun p s => if s = [] then freeDesign ℓ p [] else []

theorem once_rounds (p s) : (rounds (once (N := N) ℓ p) s).length ≤ 1 := by
  induction s with
  | nil => simp only [rounds, once, freeDesign, freeEngine]; split_ifs <;> simp
  | cons H s ih => simpa [length_rounds, once] using ih

theorem once_lost (S : Scheduler N) : ∀ xs, lost (once ℓ) S xs ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
    have := once_lost S xs
    have : ((stage (once ℓ) S x xs).countP fun r => ∃ y ∈ x :: xs, y ∈ r.1) ≤ 1 :=
      List.countP_le_length.trans (once_rounds _ _)
    simp only [lost, List.length_cons]
    omega

/-- **Control.** A design that needs timely links keeps one block open. It makes progress when no honest party is held, and
loses at most 8 blocks at 25 parties, far below the bounds. So progress beside late parties is what forces the loss. -/
theorem once_at_25 : Robust (once (N := 25) 17) 17 8 (fun _ => 0) ∧
    ∀ S, mean 8 (lost (once (N := 25) 17) S) ≤ 8 := by
  refine ⟨⟨fun p s L hL => ?_, fun p hp s H hH => ?_⟩, fun S => ?_⟩
  · unfold once at hL
    split_ifs at hL
    · exact (mem_freeEngine hL).2
    · simp at hL
  · have big : 17 ≤ #((p.map Prod.fst).toFinsetᶜ : Finset (Fin 25)) := by
      have := (p.map Prod.fst).toFinset_card_le
      rw [card_compl, Fintype.card_fin]
      simp only [List.length_map] at this
      omega
    have some : ∀ s, ∃ r ∈ rounds (once (N := 25) 17 p) s, r.2 ⊆ (p.map Prod.fst).toFinsetᶜ := fun s => by
      induction s with
      | nil =>
        exact ⟨(_, _), List.mem_map.2 ⟨(p.map Prod.fst).toFinsetᶜ, by simp [once, freeDesign, freeEngine, big], rfl⟩, subset_rfl⟩
      | cons H s ih =>
        obtain ⟨r, hr, h⟩ := ih
        exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩), inter_subset_left.trans h⟩
    obtain ⟨r, hr, sub⟩ := some s
    have few := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 (hH H List.mem_cons_self)))
    exact ⟨1, _, List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩),
      disjoint_iff_inter_eq_empty.1 (disjoint_compl_left.mono sub few)⟩
  · exact_mod_cast mean_le (N := 25) (f := 8) (b := 8) (by norm_num) fun xs _ len => len ▸ once_lost S xs

/-- The engine that deals a new block after each step, on the parties that were not held. -/
def fresh (ℓ : ℕ) : Dealer N := fun s =>
  if ℓ ≤ #(s.headD (∅, ∅)).1ᶜ then [(s.length, (s.headD (∅, ∅)).1ᶜ)] else []

/-- **Witness.** At 25 parties it meets the premises of `Stranded`. -/
theorem fresh_meets (H : Finset (Fin 25)) (hH : #H = 8) : (∀ s, ∀ r ∈ fresh (N := 25) 17 s, r.1 ≤ s.length ∧ 17 ≤ #r.2) ∧
    ∀ s, ∃ n, ∃ r ∈ owed (fresh 17) (List.replicate n (H, ∅) ++ s), r.2 = ∅ := by
  refine ⟨fun s r hr => ?_, fun s => ⟨2, (s.length + 1, Hᶜ ∩ (H ∪ gone (s.length + 1) ((H, ∅) :: (H, ∅) :: s))), ?_, ?_⟩⟩
  · unfold fresh at hr
    split_ifs at hr with h
    · rw [List.mem_singleton.1 hr]; exact ⟨le_rfl, h⟩
    · simp at hr
  · have big : 17 ≤ #Hᶜ := by rw [card_compl, Fintype.card_fin, hH]
    exact List.mem_append_right _ (List.mem_map.2 ⟨(s.length + 1, Hᶜ), List.mem_append_left _ (by simp [fresh, big]), rfl⟩)
  · simpa [gone] using disjoint_iff_inter_eq_empty.1 (disjoint_compl_left (a := H))

/-- The engine that keeps its first block and sends its round again, on the parties that were not held and never restarted. -/
def roomy (ℓ : ℕ) : Dealer N := fun s =>
  if ℓ ≤ #((s.headD (∅, ∅)).1 ∪ gone 0 s)ᶜ then [(0, ((s.headD (∅, ∅)).1 ∪ gone 0 s)ᶜ)] else []

/-- **Control.** With one party more, at 26 parties, one block serves: the premises of `Stranded` on the engine hold, and only
one block is ever dealt. -/
theorem roomy_serves (H : Finset (Fin 26)) (hH : #H = 8) (x : Fin 26) :
    (∀ s, ∀ r ∈ roomy (N := 26) 17 s, r.1 ≤ s.length ∧ 17 ≤ #r.2) ∧
    (∀ s : List (Finset (Fin 26) × Finset (Fin 26)), (∀ m ∈ s, m.1 = H ∧ m.2 ⊆ {x}) →
      ∃ n, ∃ r ∈ owed (roomy 17) (List.replicate n (H, ∅) ++ s), r.2 = ∅) ∧
    ∀ s, #((owed (roomy (N := 26) 17) s).map Prod.fst).toFinset ≤ 1 := by
  have form : ∀ s, ∀ r ∈ roomy (N := 26) 17 s, r.1 = 0 ∧ 17 ≤ #r.2 := fun s r hr => by
    unfold roomy at hr
    split_ifs at hr with h
    · rw [List.mem_singleton.1 hr]; exact ⟨rfl, h⟩
    · simp at hr
  refine ⟨fun s r hr => ⟨(form s r hr).1 ▸ Nat.zero_le _, (form s r hr).2⟩, fun s hs => ?_, fun s => ?_⟩
  · have few : gone 0 s ⊆ {x} := by
      induction s with
      | nil => simp [gone]
      | cons m s ih =>
        simpa only [gone, Nat.zero_le, if_true] using
          union_subset (hs m List.mem_cons_self).2 (ih fun m hm => hs m (List.mem_cons_of_mem _ hm))
    have big : 17 ≤ #(H ∪ gone 0 s)ᶜ := by
      have := card_union_le H (gone 0 s)
      have := card_le_card few
      rw [card_compl, Fintype.card_fin]
      simp only [card_singleton] at this
      omega
    refine ⟨2, (0, (H ∪ gone 0 s)ᶜ ∩ (H ∪ gone 0 ((H, ∅) :: (H, ∅) :: s))), List.mem_append_right _ (List.mem_map.2
      ⟨(0, (H ∪ gone 0 s)ᶜ), List.mem_append_left _ (by simpa [roomy, gone] using big), rfl⟩), ?_⟩
    simp only [gone, Nat.zero_le, if_true, empty_union]
    exact disjoint_iff_inter_eq_empty.1 disjoint_compl_left
  · have zero : ∀ r ∈ owed (roomy (N := 26) 17) s, r.1 = 0 := by
      induction s with
      | nil => exact fun r hr => (form _ r hr).1
      | cons m s ih =>
        intro r hr
        rcases List.mem_append.1 hr with hr | hr
        · exact (form _ r hr).1
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
          exact ih q hq
    refine (card_le_card fun t ht => ?_).trans (card_singleton 0).le
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    exact mem_singleton.2 (zero r hr)
end LowerBounds.Copies.Burned
