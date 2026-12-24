import MoulinHelped.Fallback.Proof.Rule
import MoulinHelped.Fallback.Proof.Steps
import MoulinHelped.Fallback.Statement
/-! The coordinator's log follows the rule. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Common Correct Find
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (t : Task G) (b : BatchSeen G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) {L : ℕ}

def Kept (L : ℕ) (M : Memory G) : Prop := M.limit = L ∧ Bounded L M.log ∧ M.ended.map (·.2) = (sixEnded M.log).map (·.signatures)
theorem Kept.spent {M : Memory G} (h : Kept L M) (a : CorruptReply G) {ts : List ℕ} (ne : ts ≠ []) (m : Bytes) (found : Bool) {s : ℕ}
    (hs : s ≤ (taking (kind t M a ts m) ts).length) : Bounded L (spent t M a m (kind t M a ts m) (taking (kind t M a ts m) ts).length found s) := by
  obtain ⟨rfl, h, -⟩ := h
  refine h.cons _ ts.length (List.length_pos_iff.2 ne) hs (fun e => decide_eq_true (by rw [card_eq_zero.1 e]; exact disjoint_empty_right _)) decide_eq_true_iff fun k => ?_
  dsimp only
  rw [taking, if_neg (of_decide_eq_true k)]
  exact List.length_take_le ..
theorem phases_kept (n : ℕ) : ∀ p signed M, Kept L M → HAlways (fun y => Kept L y.2) (phases t b i S c n p signed M) := by
  induction n with
  | zero => exact fun _ _ _ h => hAlways_pure h
  | succ n ih =>
    intro p signed M h
    rw [phases_succ]
    refine hAlways_bind _ _ (hAlways_any _) fun a _ => ?_
    split
    · rename_i ts m e
      have ne : ts ≠ [] := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).1
      refine hAlways_bind _ _ (onePhase_good t b i S c _ _ _ _ _) fun y hy => ?_
      split_ifs with e k
      · exact hAlways_pure ⟨h.1, h.spent t a ne m _ (Nat.zero_le _), by simpa [spent, sixEnded, e] using h.2.2⟩
      all_goals
        exact hAlways_bind _ _ (hAlways_oracles (valid_le _)) fun s hs => ih _ _ _
          ⟨h.1, h.spent t a ne m _ (hy.2 ▸ hs), by simpa [spent, sixEnded, e, k] using h.2.2⟩
    · exact hAlways_pure h
theorem batch_kept (S : List (Party G)) (key K n M) (h : Kept L M) : HAlways (fun y => Kept L y.2) (batch S i key K n M) := by
  rw [batch_eq]
  refine hAlways_bind _ _ (hAlways_any _) fun y _ => ?_
  rcases y with y | ⟨κ, h', c⟩
  · exact hAlways_pure h
  refine hAlways_bind _ _ (hAlways_any _) fun y' _ => ?_
  split
  · exact phases_kept _ _ i _ _ n _ _ _ h
  · exact hAlways_pure h
theorem life_kept (key : KeyInfo) (K n : ℕ) : ∀ (p : Selector G) M, Kept L M → HAlways (fun y => Kept L y.2) (lifetime key K n p M) := by
  induction n with
  | zero => exact fun _ _ h => hAlways_pure h
  | succ n ih =>
    intro p M h
    rw [lifetime]
    refine hAlways_bind _ _ (hAlways_any _) fun a _ => ?_
    split
    · exact hAlways_bind _ _ (batch_kept _ _ key _ n M h) fun ⟨⟨y, s⟩, M'⟩ h' => hAlways_bind _ _ (ih _ _ h') fun _ h => hAlways_pure h
    · exact hAlways_pure h
theorem attemptsBounded : AttemptsBounded := fun G B n L => by
  refine le_antisymm ((chance_le_of_fixed _ _ 0 (by simp) fun g => (fixed_never g _ ?_).le).trans_eq rfl) ?_
  · have h : Find.Always (fun y => Kept L y.2) (beside B n L ()) := always_bind _ _ (always_serve _ _ B.first
      (hAlways_bind (P := fun y : KeyInfo × _ × Memory G => Kept L y.2.2) _ _ (hAlways_any _) (fun a _ => hAlways_bind _ _
        (life_kept a.key _ n {} { limit := L } ⟨rfl, fun _ _ s => by simp at s, rfl⟩) fun _ h => hAlways_pure h) {})) fun _ h => h
    rw [game, Hop.play_on]
    exact always_bind _ _ (always_true _) fun _ _ => always_bind _ _ (always_serve _ _ _ h) fun r hr =>
      decide_eq_false (not_not.2 ⟨(show Kept L _ from hr).2.1, (show Kept L _ from hr).2.1.linked, (show Kept L _ from hr).2.2⟩)
  · rw [Hop.chance_eq]; exact ENNReal.toReal_nonneg
end MoulinHelped.Fallback
