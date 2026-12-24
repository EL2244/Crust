import Refine.MoulinMajorityFull.Proof.ClaimCoordinatorPlay
import Refine.MoulinMajorityFull.Proof.LevelSpec
import MoulinMajority.Proof.Combined.WatchHit
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} {α : Type} (k : Kit G) (level : ℕ) (X : Tables)

theorem whole_pass (x : ByteMove G) (h : x.isOra) (t : (whole k level).σ) :
    (whole k level).host (.inr x) t = (fun r => (r.1, t.1, r.2)) <$> right ((gameOn k level).host x t.2) := by
  refine OnBytes.comp_passes (approvalLayerOn k) (gameOn k level) (x := .inr x) (s := t.1) (y := x) (f := id) ?_ t.2
  cases x
  case ora | fn => rfl
  all_goals cases h
theorem tabW_ans : tabAns (tabW k level X) = ans1 (both (fun e : Empty => e.elim) (tabOn k (lostOn level) X)) := by
  funext z; rcases z with e | (e | z)
  · exact e.elim
  · exact e.elim
  · rfl
theorem hostAt_pass (x : ByteMove G) (h : x.isOra) (t : (whole k level).σ) :
    hostAt k level X (.inr x) t = (fixed (ans1 (tabOn k (lostOn level) X)) ((gameOn k level).host x t.2)).map
      fun r => (r.1, t.1, r.2) := by
  unfold hostAt
  rw [whole_pass k level x h t]
  erw [fixed_fmap, tabW_ans, fixed_right]
  rfl
theorem map_map_pure {δ ε η : Type} (f : δ → ε) (g : ε → η) (a : δ) : PMF.map g (PMF.map f (PMF.pure a)) = PMF.pure (g (f a)) := by
  rw [PMF.pure_map, PMF.pure_map]
theorem hostAt_ora (z : Box.Ora) (t : (whole k level).σ) : hostAt k level X (.inr (.ora z)) t = PMF.pure (X.ora z, t) := by
  rw [hostAt_pass k level X _ rfl t]
  obtain ⟨t1, t2⟩ := t
  show (fixed _ ((onBytes k (lostOn level)).host (.ora z) t2)).map _ = _
  erw [ByteMove.host_ora, fixed_fmap]
  show PMF.map _ (PMF.map _ (PMF.pure (X.ora z))) = _
  exact (map_map_pure _ _ _).trans rfl
theorem hostAt_fn (f : Fun) (t : (whole k level).σ) : hostAt k level X (.inr (.fn f)) t = PMF.pure (X.call f, t) := by
  rw [hostAt_pass k level X _ rfl t]
  obtain ⟨t1, t2⟩ := t
  show (fixed _ ((onBytes k (lostOn level)).host (.fn f) t2)).map _ = _
  cases f with
  | hash y =>
    erw [ByteMove.host_fun k _ (.hash y) (by simp), fixed_fmap]
    show PMF.map _ (PMF.map _ (PMF.pure _)) = _
    exact (map_map_pure _ _ _).trans rfl
  | prf a b y =>
    erw [ByteMove.host_fun k _ (.prf a b y) (by simp), fixed_fmap]
    show PMF.map _ (PMF.map _ (PMF.pure _)) = _
    exact (map_map_pure _ _ _).trans rfl
  | g a y =>
    erw [ByteMove.host_g, fixed_fmap]
    by_cases hh : ByteMove.Tie a y
    · have hh' := hh
      unfold ByteMove.Tie at hh'
      simp only [Tables.call, dif_pos hh']
      unfold ByteMove.gProg
      simp only [dif_pos hh]
      exact (map_map_pure _ _ _).trans rfl
    · have hh' := hh
      unfold ByteMove.Tie at hh'
      simp only [Tables.call, dif_neg hh']
      unfold ByteMove.gProg
      simp only [dif_neg hh]
      show PMF.map _ (PMF.map _ (PMF.pure _)) = _
      exact (map_map_pure _ _ _).trans rfl
theorem fixed_whole (p : Prog (Call G) Reply α) (t : (whole k level).σ) :
    fixed (tabAns (tabW k level X)) (p.serve (whole k level).host t) = distOn (hostAt k level X) p t := by
  rw [Common.fixed_serve, distOn_eq_distWith]; rfl
end Refine.MoulinMajorityFull.Level
