import Refine.MoulinMajorityFull.Proof.Laws
import Refine.MoulinMajorityFull.Proof.QuorumLoops
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} {c : Quorum} {t : MoulinMajority.Task G}

def pointAt (t : MoulinMajority.Task G) (o : ℕ) : ℕ := ((allParties t).map G.point).getD o 0
def othersOf (t : MoulinMajority.Task G) (s : Side) (p : ℕ) : List ℕ :=
  (List.range' (placesOf t s).1 ((placesOf t s).2 - (placesOf t s).1)).filter (· ≠ p)
def weightOf (m : ℕ) (t : MoulinMajority.Task G) (s : Side) (p : ℕ) : ZMod m :=
  (if inSide t s p then 1 else 0) * ((othersOf t s p).map fun o => (pointAt t o : ZMod m)).prod *
    (((othersOf t s p).map fun o => (pointAt t o : ZMod m) - pointAt t p).prod)⁻¹

theorem pointAt_eq {o : ℕ} (ho : o < (allParties t).length) : pointAt t o = G.point (allParties t)[o] := by
  simp [pointAt, List.getD_eq_getElem?_getD, ho]

theorem quorum_weight_loop_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (ok : G.Ok) (hn : NewPoints t)
    (h : QuorumIs c t) (place e : Usize) (at' above below : F) (other : Usize)
    (he : other.val ≤ e.val) (hel : e.val ≤ (allParties t).length) (gat : L.good at') (gab : L.good above)
    (gbe : L.good below) :
    Quorum.weight_loop I c place e at' above below other ⦃ r => L.good r.1 ∧ L.good r.2 ∧
      L.val r.1 = L.val above * ((((List.range' other.val (e.val - other.val)).filter (· ≠ place.val)).map
        fun o => (pointAt t o : ZMod m)).prod) ∧
      L.val r.2 = L.val below * ((((List.range' other.val (e.val - other.val)).filter (· ≠ place.val)).map
        fun o => (pointAt t o : ZMod m) - L.val at').prod) ⦄ := by
  unfold Quorum.weight_loop
  refine loop.spec_decr_nat (fun x => e.val - x.2.2.val) (fun x => other.val ≤ x.2.2.val ∧ x.2.2.val ≤ e.val ∧
    L.good x.1 ∧ L.good x.2.1 ∧
    L.val x.1 = L.val above * ((((List.range' other.val (x.2.2.val - other.val)).filter (· ≠ place.val)).map
        fun o => (pointAt t o : ZMod m)).prod) ∧
    L.val x.2.1 = L.val below * ((((List.range' other.val (x.2.2.val - other.val)).filter (· ≠ place.val)).map
        fun o => (pointAt t o : ZMod m) - L.val at').prod)) _ _ _ ?_ ⟨le_rfl, he, gab, gbe, by simp, by simp⟩
  rintro ⟨ab, be, o⟩ ⟨a1, a2, g1, g2, a3, a4⟩
  unfold Quorum.weight_loop.body
  dsimp only at *
  split
  · rename_i lt
    have lt' : o.val < (allParties t).length := by scalar_tac
    have ek : o.val + 1 - other.val = o.val - other.val + 1 := by omega
    have er : List.range' other.val (o.val + 1 - other.val) = List.range' other.val (o.val - other.val) ++ [o.val] := by
      rw [ek, List.range'_concat]; simp; omega
    split
    · rename_i ne
      have ne' : o.val ≠ place.val := by intro x; simp only [bne_iff_ne, ne_eq] at ne; exact ne (by scalar_tac)
      step with quorum_point_spec ok hn h o lt' as ⟨q, hq⟩
      step as ⟨q64, hq64⟩
      step with L.small q64 as ⟨pt, gpt, hpt⟩
      step with L.mul ab pt g1 gpt as ⟨ab', gab', hab'⟩
      step with L.sub pt at' gpt gat as ⟨d, gd, hd⟩
      step with L.mul be d g2 gd as ⟨be', gbe', hbe'⟩
      step as ⟨o', ho'⟩
      have ev : (q64.val : ZMod m) = (pointAt t o.val : ZMod m) := by
        rw [pointAt_eq lt', ← hq]
        have : q64.val = (q.val : ℤ) := by
          rw [hq64, UScalar.hcast_val_eq, Int.bmod_def, Int.emod_eq_of_lt (by omega) (by scalar_tac), if_pos (by scalar_tac)]
        rw [this]; simp
      refine ⟨by scalar_tac, by scalar_tac, gab', gbe', ?_, ?_, by scalar_tac⟩
      · rw [hab', a3, hpt, ev, ho', er, List.filter_append]
        simp [ne', mul_assoc]
      · rw [hbe', a4, hd, hpt, ev, ho', er, List.filter_append]
        simp [ne', mul_assoc]
    · rename_i eq
      have eq' : o.val = place.val := by simp only [bne_iff_ne, ne_eq, not_not] at eq; rw [eq]
      step as ⟨o', ho'⟩
      refine ⟨by scalar_tac, by scalar_tac, g1, g2, ?_, ?_, by scalar_tac⟩
      · rw [a3, ho', er, List.filter_append]; simp [eq']
      · rw [a4, ho', er, List.filter_append]; simp [eq']
  · have : o.val = e.val := by scalar_tac
    simp only [spec_ok]
    exact ⟨g1, g2, by rw [a3, this], by rw [a4, this]⟩

@[step] theorem quorum_weight_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (ok : G.Ok) (hn : NewPoints t)
    (h : QuorumIs c t) (hs : Small t) (s : Side) (p : Usize) (hp : p.val < (allParties t).length) :
    c.weight I s p ⦃ r => L.good r ∧ L.val r = weightOf m t s p.val ⦄ := by
  unfold Quorum.weight
  have hle := placesOf_le t s
  have hlen := placesOf_le_length t s
  step with quorum_places_spec h hs s as ⟨r, h1, h2⟩
  step with quorum_point_spec ok hn h p hp as ⟨q, hq⟩
  step as ⟨q64, hq64⟩
  refine spec_bind (L.small q64) fun at' ⟨gat, hat⟩ => ?_
  have ev : L.val at' = (pointAt t p.val : ZMod m) := by
    have : q64.val = (q.val : ℤ) := by
      rw [hq64, UScalar.hcast_val_eq, Int.bmod_def, Int.emod_eq_of_lt (by omega) (by scalar_tac), if_pos (by scalar_tac)]
    rw [hat, this, pointAt_eq hp, ← hq]; simp
  step with quorum_has_spec h hs s p as ⟨b, hb⟩
  have top : ∀ above, L.good above → L.val above = (if inSide t s p.val then 1 else 0) →
      (do let below ← I.ONE
          let (above1, below1) ← Quorum.weight_loop I c p r.end at' above below r.start
          let t ← I.inv below1
          I.coreopsarithMulInst.mul above1 t) ⦃ r => L.good r ∧ L.val r = weightOf m t s p.val ⦄ := by
    intro above ga va
    refine spec_bind L.one fun one ⟨gone, hone⟩ => ?_
    refine spec_bind (quorum_weight_loop_spec L ok hn h p r.end at' above one r.start (by omega) (by omega) gat ga gone)
      fun x ⟨g1, g2, v1, v2⟩ => ?_
    obtain ⟨ab, be⟩ := x
    refine spec_bind (L.inv be g2) fun iv ⟨giv, hiv⟩ => ?_
    refine spec_mono (L.mul ab iv g1 giv) fun w ⟨gw, hw⟩ => ⟨gw, ?_⟩
    rw [hw, hiv, v1, v2, va, hone, one_mul, ev, h1, h2]
    rfl
  cases b
  · simp only [Bool.false_eq_true, if_false]
    exact spec_bind L.zero fun a ⟨ga, va⟩ => top a ga (by rw [va]; simp_all)
  · simp only [if_true]
    exact spec_bind L.one fun a ⟨ga, va⟩ => top a ga (by rw [va]; simp_all)

theorem othersOf_eq (t : MoulinMajority.Task G) (s : Side) (p : ℕ) :
    othersOf t s p = (List.range' (placesOf t s).1 ((placesOf t s).2 - (placesOf t s).1)).erase p := by
  rw [othersOf, (List.nodup_range' ..).erase_eq_filter]
  congr 1; funext x; by_cases hx : x = p <;> simp [hx]

theorem othersOf_points (ht : t.Ok) (s : Side) {p : ℕ} (hp : p < (allParties t).length) :
    (othersOf t s p).map (pointAt t) = ((sideParties t s).erase (allParties t)[p]).map G.point := by
  have e : (othersOf t s p).map ((allParties t)[·]?) = ((sideParties t s).erase (allParties t)[p]).map some := by
    rw [othersOf_eq, map_getElem_erase (allParties_nodup ht) _ hp, sideParties_map, List.map_erase (Option.some_injective _)]
    · convert rfl
    intro x hx; rw [List.mem_range'_1] at hx; have := placesOf_le_length t s; omega
  have : (othersOf t s p).map (pointAt t) = ((othersOf t s p).map ((allParties t)[·]?)).map
      (fun x => (x.map G.point).getD 0) := by
    rw [List.map_map]; congr 1; funext o; simp [pointAt, List.getD_eq_getElem?_getD]
  rw [this, e, List.map_map]; rfl

theorem toFinset_erase_of_nodup {α} [DecidableEq α] {l : List α} (hl : l.Nodup) (a : α) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [hl.mem_erase_iff]

theorem weightOf_game {m : ℕ} [Fact m.Prime] (ht : t.Ok) (s : Side) {p : ℕ} (hp : p < (allParties t).length) :
    weightOf m t s p = if (allParties t)[p] ∈ sideParties t s then
      ∏ b ∈ (sideParties t s).toFinset.erase (allParties t)[p],
        ((0 : ZMod m) - (G.point b : ZMod m)) * ((G.point (allParties t)[p] : ZMod m) - (G.point b : ZMod m))⁻¹
      else 0 := by
  rw [weightOf]
  by_cases m' : inSide t s p
  · rw [if_pos m', if_pos ((inSide_iff ht s hp).1 m')]
    have ns : (sideParties t s).Nodup := by
      rw [← placesOf_parties]
      exact ((allParties_nodup ht).sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
    have e := othersOf_points ht s hp
    have a : ((othersOf t s p).map fun o => (pointAt t o : ZMod m)) =
        ((sideParties t s).erase (allParties t)[p]).map fun b => (G.point b : ZMod m) := by
      rw [show (fun o => (pointAt t o : ZMod m)) = (fun x : ℕ => (x : ZMod m)) ∘ pointAt t from rfl, ← List.map_map, e,
        List.map_map]; rfl
    have b : ((othersOf t s p).map fun o => (pointAt t o : ZMod m) - pointAt t p) =
        ((sideParties t s).erase (allParties t)[p]).map fun b => (G.point b : ZMod m) - G.point (allParties t)[p] := by
      rw [show (fun o => (pointAt t o : ZMod m) - pointAt t p) = (fun x : ℕ => (x : ZMod m) - pointAt t p) ∘ pointAt t
        from rfl, ← List.map_map, e, List.map_map, pointAt_eq hp]; rfl
    rw [a, b, ← List.prod_toFinset _ (ns.erase _), ← List.prod_toFinset _ (ns.erase _), toFinset_erase_of_nodup ns,
      one_mul, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [zero_sub, ← neg_sub, inv_neg, mul_neg, neg_mul]
  · rw [if_neg m', if_neg (fun x => m' ((inSide_iff ht s hp).2 x))]; simp

end Refine.MoulinMajorityFull
