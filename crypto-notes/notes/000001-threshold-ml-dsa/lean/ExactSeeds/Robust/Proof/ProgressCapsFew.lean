import ExactSeeds.Robust.Statement.Progress
import ExactSeeds.Robust.Proof.TopFigures
/-! Progress: the number of events, and the size of the terms. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open Shares (Rg)

/-- Each marked report takes a blamed member of its online set, which no later report has. -/
theorem events_le {Γ : Profile} {G : Engine Γ} (p : G.Report → Bool) : ∀ (l : List G.Report) (D : Finset G.H),
    (∀ x ∈ l, p x → ∃ j ∈ D, j ∈ x.blame.named ∪ x.blame.late ∧ j ∈ x.req.O) →
    l.Pairwise (fun x y => Disjoint (x.blame.named ∪ x.blame.late) y.req.O) → l.countP p ≤ #D
  | [], _, _, _ => Nat.zero_le _
  | x :: l, D, h, d => by
    obtain ⟨d₁, d₂⟩ := List.pairwise_cons.1 d
    have h' := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.countP_cons]
    split_ifs with e
    · obtain ⟨j, hj, b, -⟩ := h x List.mem_cons_self e
      have := events_le p l (D.erase j) (fun y hy e' => ?_) d₂
      · rw [card_erase_of_mem hj] at this
        have := card_pos.2 ⟨j, hj⟩
        omega
      · obtain ⟨i, hi, b', o⟩ := h' y hy e'
        exact ⟨i, mem_erase.2 ⟨fun q => disjoint_left.1 (d₁ y hy) b (q ▸ o), hi⟩, b', o⟩
    · exact events_le p l D h' d₂
/-- Fair reports under the rule that strikes each blamed party have at most `f` events. -/
theorem struck_le {Γ : Profile} {G : Engine Γ} {ρ : Rule} {H a s given} {h : Held ρ} {l : List G.Report} (fits : G.Fits)
    (o : ∀ i (p : i < l.length), l[i].req.O = strike (l.take i)) (fair : ∀ x ∈ l, x.Fair H a s given h) : l.countP Report.Event ≤ Γ.f := by
  have few : #G.corrupt ≤ Γ.f := (card_le_card fits.corrupt).trans G.plus.2.le
  refine (events_le _ l G.corrupt (fun x hx e => ?_) (List.pairwise_iff_getElem.2 fun i i' p p' lt => ?_)).trans few
  · obtain ⟨sub, f⟩ := fair x hx
    have event (n : ¬ Disjoint (x.blame.named ∪ x.blame.late) x.req.O) : ∃ j ∈ G.corrupt, j ∈ x.blame.named ∪ x.blame.late ∧ j ∈ x.req.O :=
      let ⟨j, b, o⟩ := not_disjoint_iff.1 n; ⟨j, sub b, b, o⟩
    unfold Report.Event at e
    rcases q : x.fate with _ | _ | _ | _ | _ <;> rw [q] at e f
    exacts [absurd e (by simp), event f.2, absurd e (by simp), event f, f.elim]
  · rw [o i' p', strike, if_pos]
    · exact disjoint_left.2 fun j b m => (mem_filter.1 m).2 _ (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩) b
    · refine le_trans ?_ (card_le_card (s := G.corruptᶜ) fun j m => mem_filter.2 ⟨mem_univ _, fun y hy b => ?_⟩)
      · have := fits.profile.holders
        rw [card_compl, Fintype.card_fin]
        omega
      · exact mem_compl.1 m ((fair y (List.mem_of_mem_take hy)).1 b)
theorem struck_of (h : Progress) : Struck := fun H E Γ G ρ cap a s known key next runs A n k k' able counted rule => by
  refine le_trans (ENNReal.toReal_mono ?_ (MeasureTheory.measure_mono fun y e => ?_)) (h H E Γ G ρ cap a s known key next runs A n k k' able counted)
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((MeasureTheory.measure_mono (Set.subset_univ _)).trans
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le)
  · rintro ⟨-, all⟩
    refine absurd (struck_le (H := H) (a := a) (s := s) (given := y.2.2.1) (h := y.2.2.2) able.fits
      (fun i p => (all i p).1.trans (rule _)) fun x hx => ?_) (not_le.2 e)
    obtain ⟨i, p, rfl⟩ := List.getElem_of_mem hx
    exact (all i p).2.2
set_option exponentiation.threshold 600 in
theorem slackSize : SlackSize := fun Γ G n Q valid h usual pos le => by
  have b := boundSize Γ G n valid h usual
  have two : (2 : ℝ) ^ 256 ≤ Fintype.card (G.K .two) := by exact_mod_cast h.two
  have sum : ∑ c, 29 / (Fintype.card (G.K c) : ℝ) ≤ 29 / 2 ^ 256 + (29 / 1021 ^ 26 + 29 / 8380417 ^ 11) := by
    rw [show (univ : Finset Rg) = {.two, .short, .long} from rfl, sum_insert (by decide), sum_pair (by decide), h.short, h.long, q]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  have nonneg : 0 ≤ ∑ c, 29 / (Fintype.card (G.K c) : ℝ) := by positivity
  have : G.slack n Q ≤ G.bound n + 2 ^ 128 * (29 / 2 ^ 256 + (29 / 1021 ^ 26 + 29 / 8380417 ^ 11)) + 5 * (2 ^ 128) ^ 2 / 2 ^ 512 := by
    unfold slack
    rw [h.dg]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  refine this.trans_lt (lt_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le b le_rfl) le_rfl) (by norm_num))
end ExactSeeds.Robust.Proof
