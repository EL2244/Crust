import Graupel.Moves.Proof.SumFit
/-! # Across resharing under adaptive corruption: the simulator of sums reads honest shares through their gap alone -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Falls.Sums (mean_le_mean)
open scoped ENNReal
attribute [local irreducible] each
variable {L : Line} {Q Q' σ τ α : Type} {R : Q → Type} {R' : Q' → Type} (E : Evaluator) (key : RQ)

theorem avg_under (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (x s t F) :
    avg (under g k x (s, t)) F = val g (fun r t => F (r.1, r.2, t)) (k x s) t := avg_map ..
theorem val_leaves {h : (x : Q) → σ → PMF (R x × σ)} {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) {F F' : α → σ → ℝ≥0∞}
    (le : ∀ a s, P a → F a s ≤ F' a s) (s) : val h F p s ≤ val h F' p s := avg_le_avg fun r hr => le _ _ (lawWith_leaves l s r hr)
/-- The shares that were named for a chain are held. -/
def Named (r : Deal.Record L) (s : Deal.Stock L) (a : Chain L × (Party → RQ)) : Prop :=
  ∀ j ∈ a.1.H, r.held (a.1.y.c, j) ∧ a.2 j = s.share (a.1.y.c, j)
theorem linked_le {r s} (m : Seat L) : ∀ (l : List (Chain L × (Party → RQ))) (W F F'), (∀ a ∈ l, Named r s a) →
    (∀ l W, (∀ a ∈ l, Named r s a) → F (l, W) ≤ F' (l.map (·.1), W)) →
    mean (linked E m l W) F ≤ mean (links E m (s.share m) (l.map (·.1)) W) F'
  | [], W, F, F', _, go => by simpa only [linked, links, List.map_nil, mean_pure] using go [] W nofun
  | a :: l, W, F, F', h, go => by
    obtain ⟨h, h'⟩ := List.forall_mem_cons.1 h
    simp only [linked, links, List.map_cons]
    split_ifs with c
    · rw [(h _ c.2.1).2, c.1]
      simp only [Chain.link, mean_bind, mean_map]
      exact mean_le_mean fun _ => mean_le_mean fun _ => linked_le m l _ _ _ h' fun l W e =>
        go (_ :: l) W (List.forall_mem_cons.2 ⟨fun j hj => h j (mem_of_mem_erase hj), e⟩)
    · simp only [mean_map]
      exact linked_le m l _ _ _ h' fun l W e => go (a :: l) W (List.forall_mem_cons.2 ⟨h, e⟩)
theorem gap_le (fin : α → ℝ≥0∞) (p : Prog (Joint L) Joint.Reply α) : ∀ o (r : Deal.Record L) s D l W, (∀ c, #(r.fallen c) < L.t c) →
    (o = none → ∀ m, ¬ r.held m) → (∀ a ∈ l, Named r s a) →
    val (veilHost key (simBox E)) (fun a _ => fin a) p ((o, r, s), D, l, W) ≤
      val (boxHost E key key none) (fun a _ => fin a) p ((r.fallen, l.map (·.1), W), (o, r, s), D) := by
  induction p with
  | ret a => intros; rw [val_ret, val_ret]
  | draw q k ih => intro o r s D l W a b c; rw [val_draw, val_draw]; exact avg_le_avg fun _ _ => ih _ _ _ _ _ _ _ a b c
  | ask x k ih =>
    intro o r s D l W few early named
    have same (v D) := ih v o r s D l W few early named
    rw [val_ask, val_ask, avg_under, avg_under]
    rcases x with ⟨κ, y, t⟩ | m | y | ⟨T, v⟩ <;> simp only [toVeil, toBox]
    · refine le_of_le_of_eq ?_ ((val_bind ..).trans ((Up.val_call ..).trans ((avg_under ..).trans (val_pure ..)))).symm
      by_cases a : L.t y.c ≤ #y.S ∧ ∀ j ∈ y.S \ r.fallen y.c, r.held (y.c, j)
      swap; · rw [dif_neg fun c => a c.1, if_neg a]; exact (val_pure ..).trans_le ((same ..).trans_eq (Eq.symm (val_pure ..)))
      rw [if_pos a, Option.elim]
      by_cases b : ∃ ℓ, Fits key y t ℓ
      swap; · rw [dif_neg fun c => b c.2, dif_neg b]; exact (val_pure ..).trans_le ((same ..).trans_eq (Eq.symm (val_pure ..)))
      have ne : (y.S \ r.fallen y.c).Nonempty := sdiff_nonempty.2 fun e => absurd ((few _).trans_le a.1) (not_lt.2 (card_le_card e))
      rw [dif_pos ⟨a, b⟩, dif_pos b, val_sample]
      refine ((val_map ..).trans (val_left ..)).trans_le ?_
      rw [simBox, if_pos (good_of b.choose_spec sdiff_subset ne _)]
      simp only [near, Common.avg_eq_mean, mean_bind, mean_map, add_assoc, add_comm (∑ j ∈ _, _ / _ : ℝ)]
      exact mean_le_mean fun e => mean_le_mean fun c => mean_le_mean fun _ => ih _ _ _ _ _ (_ :: l) _ few early
        (List.forall_mem_cons.2 ⟨fun j hj => ⟨a.2 j hj, rfl⟩, named⟩)
    · refine le_of_le_of_eq ?_ ((val_bind ..).trans ((Up.val_call ..).trans (avg_under ..))).symm
      simp only [Box.host]
      split_ifs with a
      swap; · exact (val_pure ..).trans_le ((same ..).trans_eq (Eq.symm ((val_pure ..).trans (val_pure ..))))
      refine ((val_map ..).trans ((val_left ..).trans (avg_map ..))).trans_le (le_of_le_of_eq ?_
        (Eq.symm ((val_map ..).trans ((val_pure ..).trans ((val_map ..).trans (val_sample ..))))))
      exact linked_le E m l W _ _ named fun l W e => ih _ o (r.fall m) s D l W (few_fall few a) early e
    · refine (val_table ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((Up.val_call ..).trans (avg_under ..))).symm)
      cases o
      · exact (val_pure ..).trans_le ((same ..).trans_eq (Eq.symm (val_pure ..)))
      refine (val_map ..).trans_le (le_of_le_of_eq (val_leaves (Deal.serve_onward _ _ _ y r s) ?_ D) (val_map ..).symm)
      rintro ⟨v, _, s'⟩ D ⟨rfl, e⟩
      refine (ih v (some _) _ s' D l W (Deal.onward_fallen y r ▸ few) nofun fun a h j hj => ?_).trans_eq (by rw [Deal.onward_fallen])
      exact ⟨Deal.onward_held y (named a h j hj).1, (named a h j hj).2.trans (e _ (named a h j hj).1).symm⟩
    · refine (val_table ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((Up.val_call ..).trans (avg_under ..))).symm)
      cases o
      · exact (val_pure ..).trans_le (le_of_le_of_eq (ih _ (some T) r.dealt (s.changed v) D l W few nofun
          fun a h j hj => (early rfl _ (named a h j hj).1).elim) (Eq.symm (val_pure ..)))
      · exact (val_pure ..).trans_le ((same ..).trans_eq (Eq.symm (val_pure ..)))
end Graupel.Reshare.Moves.Sums
