import MoulinMajority.Proof.Findings.Deal
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset
open Moulin.Engine (nth)
open MoulinMajority.Find (Nodes through_is_curve through_node)
variable {G : Setup}

def outputsP (P : Plan) (t : Task G) (b : Bool) (s : List (Party G)) : (Party G → Vals) →ₗ[Twin] Vals where
  toFun := P.outputs t b s
  map_add' x y := by
    funext n
    simp only [Plan.outputs, cut, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    refine Prod.ext ?_ ?_ <;> split_ifs <;> simp
  map_smul' a x := by
    funext n
    simp only [Plan.outputs, cut, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    refine Prod.ext ?_ ?_ <;> split_ifs <;>
      simp only [mul_left_comm _ a, ← Finset.mul_sum, Prod.fst_mul, Prod.snd_mul, mul_zero]

theorem outputsP_congr (P : Plan) (t : Task G) (b : Bool) (s : List (Party G)) (hw : 0 < t.width) {g g' : Party G → Vals}
    (h : ∀ i ∈ s, ∀ k, (k < ceilDiv (P.count t b).1 t.width → (g i k).1 = (g' i k).1) ∧
      (k < ceilDiv (P.count t b).2 t.width → (g i k).2 = (g' i k).2)) :
    P.outputs t b s g = P.outputs t b s g' := by
  have lt : ∀ c n, n < c → n / t.width < ceilDiv c t.width := by
    intro c n hn
    unfold ceilDiv
    have h1 : n / t.width * t.width ≤ n := Nat.div_mul_le_self n t.width
    have h2 : (n / t.width + 1) * t.width ≤ c + t.width - 1 := by rw [add_mul, one_mul]; omega
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hw).2 h2)
  funext n
  simp only [Plan.outputs]
  refine Prod.ext ?_ ?_
  · by_cases hn : n < (P.count t b).1
    · simp only [cut, hn, if_true, Prod.fst_sum, Prod.fst_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(h i (List.mem_toFinset.1 hi) _).1 (lt _ _ hn)]
    · simp [cut, hn]
  · by_cases hn : n < (P.count t b).2
    · simp only [cut, hn, if_true, Prod.snd_sum, Prod.snd_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(h i (List.mem_toFinset.1 hi) _).2 (lt _ _ hn)]
    · simp [cut, hn]

theorem pointsP_curve (P : Plan) {t : Task G} {o : Party G → PartyState G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅)
    (hkeys : ∀ i ∈ t.parties, ∀ j, t.SharesKeys i j → (o i).streams j = ((o j).streams i).swap)
    (hhanded : ∀ b, ∀ i ∈ t.parties, ∀ j ∈ t.parties, (o j).received b i = P.entry t i (o i) b j) (b : Bool) :
    ∃ c : ℕ → Vals, ∀ j ∈ t.holders b, P.points t j (o j) b = curve t.f c (G.point j) := by
  have nodes : ∀ s ⊆ G.members t.committee, Nodes s := fun s hs =>
    ⟨((hG.2 t.committee).1.injOn).mono (by exact_mod_cast hs), fun i _ => hG.1 i⟩
  have dealers_old : ∀ i ∈ t.dealers, i ∈ t.parties := by
    intro i hi
    unfold Task.dealers at hi
    split at hi
    · exact (Finset.mem_sort _).1 hi
    · exact (Finset.mem_sort _).1 (List.mem_of_mem_take hi)
  have seats_old : ∀ j ∈ t.holders b, j ∈ t.parties := by
    intro j hj
    unfold Task.holders at hj
    split_ifs at hj with hb
    · exact (Finset.mem_sort _).1 hj
    · exact dealers_old j hj
  have hdeg : t.degree b = t.f := by
    cases t with
    | reshare S k ρ => exact absurd hn (ht.2.2.2.2.2).ne_empty
    | _ => cases b <;> rfl
  have hw : 0 < t.width := by
    have h2 : G.threshold t.committee ≤ #t.parties := ht.2.2.1
    have h3 : 0 < #t.parties := ht.2.1.card_pos
    have hl : t.dealers.length = min (2 * t.f + 1) (#t.parties) := by
      cases t with
      | reshare S k ρ => exact absurd hn (ht.2.2.2.2.2).ne_empty
      | _ => simp [Task.dealers, List.length_take, Finset.length_sort]
    have hf : t.f = (G.threshold t.committee - 1) / 2 := rfl
    unfold Task.width; omega
  have seeded_home : ∀ i, (t.seeded b i).toFinset ⊆ G.members t.committee := by
    intro i x hx
    have hx := List.mem_of_mem_take (List.mem_toFinset.1 hx)
    rw [List.mem_rotate] at hx
    split_ifs at hx
    · exact ht.1 (dealers_old x hx)
    · exact ht.1 (seats_old x hx)
  have cc : ∀ i, ∃ c : ℕ → Vals, ∀ e, (o i).curve t i b e = curve t.f c e := fun i =>
    through_is_curve _ _ (((List.toFinset_card_le _).trans (List.length_take_le _ _)).trans_eq (by rw [hdeg]))
  choose c hc using cc
  refine ⟨fun k => outputsP P t b t.dealers (fun i => c i k), fun j hj => ?_⟩
  have step : P.points t j (o j) b = outputsP P t b t.dealers (fun i => (o i).curve t i b (G.point j)) := by
    rw [Plan.points, if_pos hj]
    refine outputsP_congr P t b t.dealers hw fun i hi k => ?_
    have hio : i ∈ t.parties := dealers_old i hi
    have hjo : j ∈ t.parties := seats_old j hj
    by_cases hij : i = j
    · subst hij; simp
    have key : (o j).streams i = ((o i).streams j).swap := hkeys j hjo i ⟨Finset.mem_erase.2 ⟨hij, hio⟩, Or.inr (Or.inl hi)⟩
    by_cases hu : t.Unseeded b i j
    · have hh := hhanded b i hio j hjo
      simp only [hij, if_false, hu, if_true, hh, Plan.entry, key, Prod.snd_swap]
      constructor <;> intro hk <;> simp [cut, hk]
    · have hs : j ∈ t.seeded b i := by
        by_contra hs
        exact hu ⟨hi, hj, Ne.symm hij, hs⟩
      have node := through_node (nodes _ (seeded_home i)) (fun x => nth (((o i).streams x).1 (.point b)))
        (List.mem_toFinset.2 hs)
      simp only [hij, if_false, hu, key, Prod.snd_swap, PartyState.curve, node]
      simp
  rw [step]
  have e : (fun i => (o i).curve t i b (G.point j)) = curve t.f (fun k i => c i k) (G.point j) := by
    funext i; rw [hc]; simp [curve, Finset.sum_apply]
  rw [e]
  simp [curve, map_sum, map_smul]

end MoulinMajority.Ablation.Game.Fit
