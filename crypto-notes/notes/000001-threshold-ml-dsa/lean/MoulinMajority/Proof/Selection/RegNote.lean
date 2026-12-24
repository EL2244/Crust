import MoulinMajority.Proof.Selection.MidNote
import MoulinMajority.Proof.Selection.MidPost
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem note_clean {L K : Finset (Party G)} {p : Selector G} {z : Search G} {W S : List (Party G)} {y : Finding G} (b : Bool)
    (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ) (hL : #L ≤ G.f ρ)
    (hK : #K + G.threshold ρ ≤ #(G.members ρ)) (hI : p.Inv ρ L) (hH : p.Held ρ K) (hs0 : p.suspects = [])
    (hD : FailOn ρ z p W S) (hy : y.TrueOn ρ L K W S) :
    ∃ l r, (clean (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)).blamed = p.blamed ++ l ∧
      (clean (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)).queue = p.queue ++ y.silent ∧
      (clean (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)).suspects = [] ∧
      (clean (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)).disputes = p.disputes ++ r ∧
      (∀ i ∈ l, i ∈ S) ∧ (∀ e ∈ r, e ∈ y.disputes) ∧ (∀ i ∈ y.blamed, i ∈ l) ∧
      ∀ e ∈ y.disputes, e ∈ p.disputes ∨ e ∈ r := by
  have hnt : ¬ (p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count) := fun h => h.1 hs0
  have hprep := prep_eq (ρ := ρ) hnt
  obtain ⟨f1, f2, f3, f4⟩ := pick_fields (ρ := ρ) p z
  obtain ⟨g1, g2, g3, g4⟩ := pickInv G ρ L p z hI
  have hPk := (hD.picked hI)
  set p1 : Selector G := { (p.pick ρ z).1 with failed := b } with hp1
  have e_named : p1.blamed = p.blamed := g3
  have e_pairs : p1.disputes = p.disputes := g4
  have e_queue : p1.queue = p.queue := by show (p.pick ρ z).1.queue = p.queue; rw [f1, hprep]; rfl
  have e_susp : p1.suspects = [] := by show (p.pick ρ z).1.suspects = []; rw [f4, hprep]; exact hs0
  obtain ⟨-, -, hqS⟩ := pickSome G ρ L K p hG hne hLK hKon hL hK hI hH z
  have hWS : ∀ i ∈ W, i ∈ S := fun i hi => hD.2.1.subset hi
  have hSn : ∀ i ∈ S, i ∉ p.blamed := fun i hi => by have := (hPk.2.1 i hi).2; rwa [g3] at this
  obtain ⟨l, hl, hlS, hlnames, -⟩ := noteJ_named (ρ := ρ) p1 W S y hWS (fun i hi => (hy.1 i hi).1) (pick_few z hH.few)
    fun e he => (hy.2.1 e he).2.1
  obtain ⟨r, hr, hry⟩ := foldl_addNew_append y.disputes p1.disputes
  have hQ : p1.queue.filter (· ∉ y.silent) ++ y.silent = p.queue ++ y.silent := by
    rw [e_queue]; congr 1
    exact List.filter_eq_self.2 fun i hi => by
      have : i ∉ y.silent := fun hs' => hqS i hi (hD.2.2.subset (hy.2.2.1.2 i hs').1)
      simpa using this
  have hqueue : (Selector.note ρ p1 W y).queue = p.queue ++ y.silent := by
    cases hw : p1.wide with
    | false => rw [(note_shape2 (ρ := ρ) p1 W y hw).1, hQ]
    | true =>
      have hwp : (p.prep ρ).wide = true := by rw [← f3]; exact hw
      have hname : ∀ v, (noteJ ρ p1 W y).2 = some v → p1.blamed.length < (noteJ ρ p1 W y).1.length := by
        intro v hv
        obtain ⟨x, k, hx, -, -⟩ := noteJ_value p1 W y hv
        have hJ : noteJ ρ p1 W y = blameByDecoding ρ p1 W x (W.length + 1) (noteNamed ρ p1 y) := by simp [noteJ, hx]
        rcases wide_key b hG hne hLK hKon hL hK hI hH hD.1 hy hwp hx (noteNamed ρ p1 y)
            ⟨((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < (y.disputes.foldl
              (fun l e => if e ∈ l then l else l ++ [e]) p1.disputes).countP (i ∈ ·)).toFinset \ p1.blamed.toFinset).sort (· ≤ ·),
              by rw [← e_named]; rfl⟩ with h | h
        · rw [← hJ] at h; rw [h] at hv; simp at hv
        · rw [← hJ] at h; rw [e_named]; exact h
      rw [(note_when_names p1 W y hname).1, hQ]
  refine ⟨l, r, ?_, hqueue, rfl, ?_, hlS, hry, fun i hi => hlnames i hi (by rw [e_named]; exact hSn i (hy.1 i hi).1),
    fun e he => ?_⟩
  · show (Selector.note ρ p1 W y).blamed = p.blamed ++ l
    rw [(note_fields ρ p1 W y).1]; rw [← e_named]; exact hl
  · show (Selector.note ρ p1 W y).disputes = p.disputes ++ r
    rw [(note_fields ρ p1 W y).2.1]; rw [← e_pairs]; exact hr
  · have := ((foldl_addNew y.disputes p1.disputes).2 e).2 (Or.inr he)
    rw [hr, e_pairs] at this
    exact List.mem_append.1 this
end MoulinMajority.Bound
