import RobustTools.Proof.BatchToFacts
import RobustTools.Proof.TalliesUse
/-! The parts that honest preparers add to their entries sum to the tested values and to the known offset. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting Points)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {P : G.Program} {v : G.View}

/-- What a sender adds, in the world `W`. -/
def ownWith (X : G.Profile) (k : E.Marks) (check : Bool) (P : G.Program) (v : G.View) (W : G.World) (i : G.H) : E.tallies.Own :=
  ⟨entryOf X check P v W k i, fun c a => if check then ∑ b, weights (G.ring c).pts (G.ring c).slot P.preparers (some i) b *
    ((G.ring c).pts.phi ((G.ring c).slot b) G.plus.1 ((G.ring c).pts.x i) * P.tested c (some i) W v.seen a b) else 0⟩

theorem ownOf_some {s : E.Sim} {real : G.Real} {i n check} {u : Course G} {L : G.Live}
    (e : (s.runs i n <|> living (real.runs i n)) = some L) :
    ownOf X s real i n check u = ownWith X s.bare check u.req.prog u.view (L.world (real.table u.req.prog)) i := by
  simp only [ownOf, e, Option.map_some, Option.getD_some, ownWith]

theorem words_sum (k : E.Marks) (κ : E.tallies.Key) (c : G.Rg) (S : Finset G.H) :
    ∑ l ∈ S, (G.ring c).pts.weight ((G.ring c).slot G.base) S l * word (E.tallies.slots c) S {()} (k.1 κ c) l = 0 :=
  (wordForm _ _ _ _ (E.tallies.slots c) _ S {()} (k.1 κ c) 0).2.1.1 () (mem_singleton_self _)

theorem split_sum {A : Type} [AddCommGroup A] (S : Finset G.H) (φ : G.H → A) :
    ∑ l ∈ S \ G.corrupt, φ l = -∑ l ∈ S ∩ G.corrupt, φ l + ∑ l ∈ S, φ l := by
  rw [← sum_split S G.corrupt]; abel

/-- At Join the honest parts sum to minus the words of the corrupt preparers. -/
theorem join_sum (k : E.Marks) (W W' : G.H → G.World) (c : G.Rg) :
    ∑ l ∈ P.preparers \ G.corrupt, entryOf X false P v (W l) k l c = -∑ l ∈ P.preparers ∩ G.corrupt, entryOf X false P v (W' l) k l c := by
  have e (l) : entryOf X false P v (W l) k l c = entryOf X false P v (W' l) k l c := by
    simp only [entryOf, Bool.false_eq_true, if_false]
  simp only [e]
  rw [split_sum]
  suffices ∑ l ∈ P.preparers, entryOf X false P v (W' l) k l c = 0 by rw [this, add_zero]
  by_cases h : c ∈ (frame (E := E) X false P v).rings
  · simp only [entryOf, if_pos h, Bool.false_eq_true, if_false, zero_add]; exact words_sum k _ c _
  · simp only [entryOf, if_neg h, sum_const_zero]

section
variable (ok : G.Ok) (hP : P.Shape X) (hl : ∀ s l, ¬ P.needs s l) {W : G.World} {D : G.H → G.World} (h : Spread P W D P.preparers)
include ok hP hl h

theorem terms_sum (k : E.Marks) {c : G.Rg} (hc : c ∈ X.rings P) :
    ∑ l ∈ P.preparers \ G.corrupt, (ownWith X k true P v (D l) l).t c = -∑ l ∈ P.preparers ∩ G.corrupt, entryOf X true P v (D l) k l c +
      ∑ a, (∑ U, k.2 v.rid U c a) * ∑ b, P.tested c none W v.seen a b := by
  rw [← sum_blinded ok hP h (fun s l n => absurd n (hl s l)) subset_rfl c v.seen (fun _ U => k.2 v.rid U c) (fun U => k.2 v.rid U c)
    fun _ _ _ _ => rfl]
  refine (split_sum _ _).trans (congrArg _ ?_)
  have hc' : c ∈ (frame (E := E) X true P v).rings := hc
  simp only [ownWith, entryOf, if_pos hc', if_true, sum_add_distrib, words_sum, add_zero]

theorem factors_sum (k : E.Marks) (c : G.Rg) (a : G.Tested) :
    ∑ l ∈ P.preparers \ G.corrupt, (ownWith X k true P v (D l) l).e c a = ∑ b, P.tested c none W v.seen a b := by
  let δ : G.Sets → G.Tested → (G.ring c).Λ := fun U i => if U = G.plus ∧ i = a then 1 else 0
  have tot := sum_blinded ok hP h (fun s l n => absurd n (hl s l)) subset_rfl c v.seen (fun _ => δ) δ fun _ _ _ _ => rfl
  have one : ∑ i, (∑ U, δ U i) * ∑ s, P.tested c none W v.seen i s = ∑ b, P.tested c none W v.seen a b := by
    rw [sum_eq_single a (fun i _ hi => by simp [δ, hi]) (by simp)]
    simp [δ]
  have each (l) : P.blinded c (some l) (D l) v.seen δ = (ownWith X k true P v (D l) l).e c a := by
    simp only [Program.blinded, ownWith, if_true]
    refine sum_congr rfl fun b _ => congrArg _ ?_
    rw [sum_eq_single a (fun i _ hi => by simp [δ, hi, Points.at, Points.point]) (by simp)]
    congr 1
    by_cases hl : l ∈ G.plus.1
    · simp only [Points.at, Points.point, δ, and_true]
      rw [sum_eq_zero fun U hU => by rw [if_neg (by rintro rfl; simp [hl] at hU), zero_mul]]
      exact (prod_eq_zero hl (by simp)).symm
    · simp only [Points.at, Points.point, δ, and_true]
      rw [sum_eq_single G.plus (fun U _ e => by rw [if_neg e, zero_mul]) (fun n => absurd (by simpa using hl) n)]
      simp
  rw [← one, ← tot, ← sum_split P.preparers G.corrupt]
  simp only [each]
  rw [sum_eq_zero (s := P.preparers ∩ G.corrupt) fun l hl' => ?_, zero_add]
  simp only [ownWith, if_true]
  exact sum_eq_zero fun b _ => by
    rw [show (G.ring c).pts.phi ((G.ring c).slot b) G.plus.1 ((G.ring c).pts.x l) = 0 from
      prod_eq_zero (ok.within (mem_inter.1 hl').2) (by simp), zero_mul, mul_zero]
end

/-- A shift inside the subgroup of a goal keeps the distribution of the last entry. -/
theorem entry_shift {S : Committing G.H} (y y' : S.Goal) (rings : Finset S.Rg) (m : S.Entry)
    (h : ∀ c ∈ rings, ∃ t δ I, δ ∈ I ∧ y c = some (t + δ, I) ∧ y' c = some (t, I)) :
    (unif S.Entry).map (y.entry rings True m) = (unif S.Entry).map (y'.entry rings True m) := by
  choose! t δ I h using h
  refine ext_mean fun g => ?_
  rw [mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight fun c => if c ∈ rings then δ c else 0) fun u => g (y'.entry rings True m u)]
  refine mean_congr _ fun u _ => congrArg g (funext fun c => ?_)
  unfold Committing.Goal.entry
  by_cases hc : c ∈ rings
  · obtain ⟨a, b, d⟩ := h c hc
    have : (QuotientAddGroup.mk (u c + δ c) : S.V c ⧸ I c) = QuotientAddGroup.mk (u c) := QuotientAddGroup.mk_add_of_mem _ a
    simp only [if_pos hc, if_true, b, d, Option.elim, Equiv.coe_addRight, Pi.add_apply, RobustTools.pick, this]
    abel
  · simp only [if_neg hc]

end RobustTools.Proof.Batch
