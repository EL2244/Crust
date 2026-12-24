-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawSums`.
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawVeil
open MoulinMajority MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}
namespace Packed.Redraw
variable {t : Task G} {γ : ℕ → Broadcast G} {v v' : Dealt}
theorem ahead_of_eq {b : Bool} (h : v' b = v b) : Ahead t b v v' ∧ Mid t b v v' :=
  ⟨fun e _ => congrFun h e, fun e _ _ => congrFun h e⟩
theorem term_congr (hS : Sized t) (hL : Lists t (course t γ)) {i : Party G} (hp : v' false = v false)
    (hk : i ∈ t.dealers.toFinset → v' true = v true) (m k : ℕ) : term t γ m i v' k = term t γ m i v k := by
  have a := ahead_of_eq (t := t) hp
  by_cases hD : i ∈ t.dealers.toFinset
  · rw [show v' = v from funext fun b => by cases b; exacts [hp, hk hD]]
  have w : weightIn t.dealers.toFinset i = 0 := if_neg hD
  have e2 : field2 t (course t γ) v' i = field2 t (course t γ) v i := by
    funext e; simp only [field2, w, Prod.fst_zero, zero_smul, c₁_congr hS hL a.1]
  have e4 : field4 t (course t γ) v' i = field4 t (course t γ) v i := by
    funext e; simp only [field4, w, Prod.fst_zero, zero_smul, c₃_congr hS hL a.1 a.2]
  simp only [term, w, Prod.fst_zero, zero_mul, e2, e4]
theorem kept_claim {X : ℕ → Dealt} {V : Dealt} (hX : Curves t X V) {n : ℕ} {c : List (Affine × Affine) × Affine}
    (hc : KeptOnly t n c.2 ∧ ∀ p ∈ c.1, KeptOnly t n p.1 ∧ KeptOnly t n p.2) :
    Deg (2 * t.f) (fun e => ((onPoints (read (X e)) c, 0) : Twin)) ∧ onPoints (read (X 0)) c = onPoints (read V) c := by
  refine ⟨?_, onPoints_congr (fun p hp => ⟨(kept_along hX (hc.2 p hp).1).2, (kept_along hX (hc.2 p hp).2).2⟩) (kept_along hX hc.1).2⟩
  have l := Deg.list (F := 2 * t.f) (c.1.map fun p => (fun e => ((p.1 (X e), 0) : Twin), fun e => ((p.2 (X e), 0) : Twin))) fun p hp => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    rw [two_mul]; exact (kept_along hX (hc.2 z hz).1).1.mul (kept_along hX (hc.2 z hz).2).1
  refine (l.add ((kept_along hX hc.1).1.mono (by omega))).of_eq fun e => ?_
  simp only [Pi.add_apply, List.map_map, onPoints, read]
  generalize c.1 = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp, add_assoc, Prod.mk_mul_mk, mul_zero] at ih ⊢
    rw [ih, Prod.mk_add_mk, add_zero]
def span (t : Task G) (m : ℕ) : ℕ := if m = 7 then 256 * t.attempts else if m = 13 then 16 * (plan t).k1 - 16 else 16 * (plan t).k2
def summed (t : Task G) (γ : ℕ → Broadcast G) (m : ℕ) (V : Dealt) (k : ℕ) : Moulin.Fp :=
  if m = 7 then (crossRelations t (γ 3))[k]?.elim 0 (onPoints (read V))
  else if m = 13 then flatten (sum2 t (course t γ) V) k else if m = 15 then flatten (sum4 t (course t γ) V) k else 0
theorem term_sum (hsum : Summed) (ht : Ok t) (sh : Shaped t γ) (hL : Lists t (course t γ)) {X : ℕ → Dealt} {V : Dealt}
    (hX : Curves t X V) (m k : ℕ) : ∑ i ∈ padded t m, term t γ m i (X (G.point i)) k = summed t γ m V k := by
  have q (g : Party G → ℕ → Kp) (g₀ : ℕ → Kp) (h : ∑ i ∈ t.parties, g i (k / 8) = g₀ (k / 8)) : ∑ i ∈ t.parties, flatten (g i) k = flatten g₀ k := by
    simp only [flatten, ← h, map_sum, Finset.sum_apply]
  simp only [term, summed, padded]
  split_ifs
  · rcases e : (crossRelations t (γ 3))[k]? with _ | z
    · simp
    have c := kept_claim hX (sh.spent z (List.mem_of_getElem? e))
    have sub := dealers_subset t
    have d := through_deg ((point_injOn_old ht).mono (coe_subset.2 sub)) (fun j _ => (point_le ht.setup j).2)
      (by rw [List.toFinset_card_of_nodup (dealers_nodup _)]; exact dealers_ge ht.setup ht.task (Task.new_packed ht.packed)) c.1 0
    simp only [Option.elim, ← c.2]
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (Prod.fst_sum.symm.trans (congrArg Prod.fst d))
    rw [weightIn, if_pos hi]; rfl
  · exact q _ _ (hsum G t ht _ X V hL hX _).1
  · exact q _ _ (hsum G t ht _ X V hL hX _).2
  · simp
theorem summed_eq {V V' : Dealt} (h : Shows t (course t γ) V V') (m₁ : MoulinHelped.Adaptive.Met V (spent t γ)) (m₂ : MoulinHelped.Adaptive.Met V' (spent t γ))
    {m k : ℕ} (hk : k < span t m) : summed t γ m V' k = summed t γ m V k := by
  simp only [summed, span, flatten] at hk ⊢
  split_ifs at hk ⊢
  · rcases e : (crossRelations t (γ 3))[k]? with _ | z
    · rfl
    have mem : (z, ((γ 7).sum k).1) ∈ spent t γ :=
      List.mem_map.2 ⟨(z, k), List.mem_zipIdx_iff_getElem?.2 e, rfl⟩
    exact (m₂ _ mem).trans (m₁ _ mem).symm
  · rw [h.1 _ (by omega)]
  · rw [h.2.1 _ (by omega)]
  · rfl
end Packed.Redraw
namespace Scene
variable {X : Scene G} {ω ω' : Draw G} {δ : Bool → Vals} {π : Table G} {ε : Party G → Vals} {j : Party G}
variable (hsum : Summed) (hX : X.Packed) (hK : X.Known) (hM : X.Turned δ π ε ω.1 ω'.1) (hs : X.Sound ω) (hF : X.FairK ω ω' δ ε)
theorem valsK_eq (hj : j ∈ X.d.task.honest) : vals X.d.task j (X.holds ω j) = vals X.d.task j (X.crew.holds ω.1 j) := by
  funext b n; simp only [vals, pointsK_eq hj]
include hX hK in
theorem span_le (m : ℕ) : Redraw.span X.d.task m ≤ 2 ^ 21 := by
  have := hK.sized.check.2.2.2; have := tries_le hX.ok.task
  unfold Redraw.span; split_ifs <;> omega
include hsum hX hK hM hs hF
theorem term_honestK {m k : ℕ} (hk : k < Redraw.span X.d.task m) :
    ∑ i ∈ Redraw.padded X.d.task m \ G.corrupt, Redraw.term X.d.task X.d.reply m i (vals X.d.task i (X.crew.holds ω'.1 i)) k =
      ∑ i ∈ Redraw.padded X.d.task m \ G.corrupt, Redraw.term X.d.task X.d.reply m i (vals X.d.task i (X.crew.holds ω.1 i)) k := by
  have sub : Redraw.padded X.d.task m ⊆ X.d.task.parties := by unfold Redraw.padded; split_ifs; exacts [dealers_subset _, subset_rfl]
  have all (ω : Draw G) (hs : X.Sound ω) :
      ∑ i ∈ Redraw.padded X.d.task m ∩ G.corrupt, Redraw.term X.d.task X.d.reply m i (X.along ω (G.point i)) k +
      ∑ i ∈ Redraw.padded X.d.task m \ G.corrupt, Redraw.term X.d.task X.d.reply m i (vals X.d.task i (X.crew.holds ω.1 i)) k =
        Redraw.summed X.d.task X.d.reply m (X.values ω) k := by
    rw [← Redraw.term_sum hsum hX.ok hK.shaped hK.lists (curvesK hX ω) m k, ← sum_inter_add_sum_sdiff (Redraw.padded X.d.task m) G.corrupt]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    have ho := sdiff_subset_sdiff sub subset_rfl hi
    rw [← valsK_eq (honestK hX ▸ ho)]
    exact Redraw.term_congr hK.sized hK.lists (vals_along hX hs ho (Redraw.mem_seats.2 (mem_sdiff.1 ho).1))
      (fun hD => vals_along hX hs ho (Redraw.mem_seats.2 (hK.sized.sizes.2.2.2.2.2.2.2.1 hD))) m k
  have e := (all ω' (sound_moveK hX hM hs hF)).trans ((Redraw.summed_eq hF.shows (met_values hX hs).2 hF.met.2 hk).trans (all ω hs).symm)
  rwa [sum_congr rfl fun i hi => by
    rw [along_corrupt hX hM (mem_inter.2 ⟨sub (mem_inter.1 hi).1, (mem_inter.1 hi).2⟩)], add_right_inj] at e
theorem padded_move (m : Fin 32) (hj : j ∈ Redraw.padded X.d.task m \ G.corrupt) {k : ℕ} (hk : k < Redraw.span X.d.task m) :
    Redraw.term X.d.task X.d.reply m j (vals X.d.task j (X.holds ω j)) k + (padOver j (Redraw.padded X.d.task m) (X.holds ω j).streams (.opening m) k).1 =
    Redraw.term X.d.task X.d.reply m j (vals X.d.task j (X.holds ω' j)) k + (padOver j (Redraw.padded X.d.task m) (X.holds ω' j).streams (.opening m) k).1 := by
  have sub : Redraw.padded X.d.task m ⊆ X.d.task.parties := by unfold Redraw.padded; split_ifs; exacts [dealers_subset _, subset_rfl]
  have hh : j ∈ X.d.task.honest := honestK hX ▸ sdiff_subset_sdiff sub subset_rfl hj
  have s := term_honestK hsum hX hK hM hs hF hk
  simp only [keys_eq hh, valsK_eq hh, hM.shows m j hj, Pi.add_apply, against_apply _ _ _ _ (hk.trans_le (span_le hX hK m))]
  by_cases e : j = X.h
  · subst e
    rw [← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj] at s
    simp only [if_true, padMove, ofP, Pi.neg_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_neg, Prod.fst_sum, sum_sub_distrib]
    linear_combination -s
  · simp only [e, if_false, padMove, ofP, Prod.fst_add]
    ring
theorem u_move (hj : j ∈ X.d.task.parties \ G.corrupt) : (X.holds ω j).padded X.d.task j 7 (256 * X.d.task.attempts)
      (fun e => (crossRelations X.d.task (X.d.reply 3))[e]?.elim 0 (onPoints (eval X.d.task j (X.holds ω j)))) =
    (X.holds ω' j).padded X.d.task j 7 (256 * X.d.task.attempts)
      (fun e => (crossRelations X.d.task (X.d.reply 3))[e]?.elim 0 (onPoints (eval X.d.task j (X.holds ω' j)))) := by
  simp only [PartyState.padded]
  by_cases hD : j ∈ X.d.task.dealers.toFinset
  swap
  · simp only [weightIn, padOver, if_neg hD, zero_smul]
  funext k
  simp only [cut, Nat.not_lt_zero, if_false]
  split_ifs with lt
  swap
  · rfl
  exact congrArg (·, 0) (padded_move hsum hX hK hM hs hF 7 (mem_sdiff.2 ⟨hD, (mem_sdiff.1 hj).2⟩) lt)
theorem c2_move (hj : j ∈ X.d.task.parties \ G.corrupt) : let y := course X.d.task X.d.reply
    (sumSent X.d.task j 13 (16 * (plan X.d.task).second.len - 16) fun o => field2 X.d.task y (vals X.d.task j o) j).body (X.holds ω j) =
    (sumSent X.d.task j 13 (16 * (plan X.d.task).second.len - 16) fun o => field2 X.d.task y (vals X.d.task j o) j).body (X.holds ω' j) := by
  simp only [sumSent, Message.mk.injEq, and_true]
  funext k
  simp only [cut, Nat.not_lt_zero, if_false]
  split_ifs with lt
  swap
  · rfl
  exact congrArg (·, 0) (padded_move hsum hX hK hM hs hF 13 hj lt)
theorem c4_move (hj : j ∈ X.d.task.parties \ G.corrupt) : let y := course X.d.task X.d.reply
    (sumSent X.d.task j 15 (16 * (plan X.d.task).fourth.len - 16) fun o => field4 X.d.task y (vals X.d.task j o) j).body (X.holds ω j) =
    (sumSent X.d.task j 15 (16 * (plan X.d.task).fourth.len - 16) fun o => field4 X.d.task y (vals X.d.task j o) j).body (X.holds ω' j) := by
  simp only [sumSent, Message.mk.injEq, and_true]
  funext k
  simp only [cut, Nat.not_lt_zero, if_false]
  split_ifs with lt
  swap
  · rfl
  have k' : k < Redraw.span X.d.task (15 : Fin 32) := by
    change k < 16 * ((plan X.d.task).k2 + 1) - 16 at lt
    change k < 16 * (plan X.d.task).k2; omega
  exact congrArg (·, 0) (padded_move hsum hX hK hM hs hF 15 hj k')
end Scene
end MoulinHelped.Adaptive
