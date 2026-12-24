import Rime.Estimates.Repair.Proof.CoverTop
import Rime.Estimates.Repair.Proof.KeyGeneration.CountSecret
import Shared.Games.Base.MeanRime
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α ι Q : Type} {R : Q → Type}
theorem count_parts_nodup (G : Setting) : (pieceSets G).Nodup := by
  refine List.Pairwise.filterMap _ (fun _ _ r => r) (List.nodup_range.pairwise_of_forall_ne fun a ha b hb e x hx y hy h => e ?_)
  subst h
  dsimp only at hx hy
  split_ifs at hx hy <;> cases hx <;> try cases hy
  have h := congrArg Subtype.val (Option.some.inj hy)
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases l : k < G.n
  · have := congrArg ((⟨k, l⟩ : Fin G.n) ∈ ·) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this.symm
  · have u (x : ℕ) (hx : x ∈ List.range (2 ^ G.n)) : x.testBit k = false :=
      Nat.testBit_lt_two_pow ((List.mem_range.1 hx).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 l)))
    rw [u a ha, u b hb]
theorem costO_mapM_sum {l : List ι} {f : ι → OptionT (Prog Q R) α} {c : ι → ℕ} (h : ∀ i, CostO (f i) (c i)) :
    CostO (l.mapM f) (l.map c).sum := by
  induction l with
  | nil => exact costO_pure _
  | cons i l ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    refine CostO.le (costO_bind (h i) fun _ => costO_bind (m := 0) ih fun _ => costO_pure _) ?_
    simp
theorem cost_noise {P : Type} {A : P → Type} (x : P) (label : A x → Dig) (i : Party G) :
    Cost (noise (G := G) x label i) (G.n + 1) := by
  unfold noise; apply Cost.le
  repeat' first | exact cost_call _ | exact cost_pure _ | apply cost_bind | apply cost_each | apply cost_ite | intro _
  simp; omega
variable (C' : PieceSet G) (lv : ℕ) (s : Box' T)
theorem cost_seedsOf_cover (l : List (PieceSet G)) (hl : l.Nodup) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    CostO (seedsOf C' lv s l m rest) (3 * #(cover C')) := by
  unfold seedsOf
  refine (costO_mapM_sum (c := fun C => if C ∈ cover C' then 3 else 0) fun C => ?_).le ?_
  · split_ifs
    · exact cost_dealOf ..
    · exact costO_pure _
  · rw [← List.sum_toFinset _ hl, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have := Finset.card_le_card (s := l.toFinset.filter (· ∈ cover C')) (t := cover C') fun C hC => (Finset.mem_filter.1 hC).2
    omega
theorem cost_hidAt_cover (st : Stem G) (hst : st.places.Nodup) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    CostO (hidAt C' lv s st m rest) (3 * #(cover C') + 1) := by
  unfold hidAt; split_ifs
  · exact (costO_bind (cost_must _) fun _ => cost_up (cost_cell _)).le (by omega)
  · exact costO_bind (cost_seedsOf_cover C' lv s _ hst m rest) fun _ => cost_up (plain_cost (plain_stem ..))
theorem cost_keyOf_cover (a j : Party G) : CostO (keyOf C' lv s a j) (3 * #(cover C') + 1) := by
  unfold keyOf; apply CostO.le
  repeat' first
    | apply cost_hidAt_cover | exact (count_parts_nodup G).filter _ | exact cost_got _ | apply costO_bind | intro _
  omega
theorem cost_ownF_cover (a : Party G) (u : Use) : CostO (ownF C' lv s a u) (3 * #(cover C') + 1) := by
  unfold ownF; split_ifs
  · exact (costO_bind (costO_discard (cost_starOf ..)) fun _ => cost_up (cost_cell _)).le (by omega)
  · exact costO_map _ (cost_keyOf_cover ..)
theorem cost_bothF_cover (a j : Party G) (u : Use) : CostO (bothF C' lv s a j u) (3 * #(cover C') + 1) := by
  unfold bothF
  refine (costO_bind (m := 3 * #(cover C') + 1) (cost_must _) fun _ => ?_).le (by omega)
  split_ifs
  · exact (costO_bind (costO_discard (cost_starOf ..)) fun _ => cost_up (cost_cell _)).le (by omega)
  · exact costO_map _ (cost_keyOf_cover ..)
theorem cost_serves_cover (i : Party G) (k : Party G → Key) (x : Ask G T.P) :
    Cost (serves C' lv s i k x) (3 * #(cover C') + 1) := by
  cases x
  · exact (cost_base _).le (by omega)
  · exact (cost_base _).le (by omega)
  · exact cost_map _ (cost_ownF_cover ..)
  · exact (cost_ite (cost_map _ (cost_bothF_cover ..)) (cost_pure _)).le (by omega)
theorem serves_le (wide : G.t < G.n) (sub : G.W.C ⊆ C'.1) : 3 * #(cover C') + 1 ≤ 2 * (G.n * (G.n + 1)) + 8 := by
  have := (covered G C' wide sub).2.2.1
  generalize G.n * (G.n + 1) = x at this ⊢
  omega
end Rime.Estimates.Repair.Still.Keygen
