import Refine.MoulinMajorityFull.Proof.LevelStopBound
import Refine.MoulinMajorityFull.Proof.LevelStopGain
import Refine.MoulinMajorityFull.Proof.LevelStopLayer
import Refine.MoulinMajorityFull.Proof.LevelStopSpread
open Common.Hop Moulin MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Game Layer Nothing onBelow onSide)
open Common.Hop (Seen tools)
variable {G : Setup} (k : Kit G)

def badE : ℝ := spentChance Moulin.P + spentChance q + ballChance + auditChance + 2 / 2 ^ 255

theorem calls_lower_reads {Z : Type} {V : Z → Type} :
    ∀ l : List Z, Law.Calls OnBytes.sides (lower (reads l : Prog Z V _)) l.length
  | [] => trivial
  | z :: l => by
    refine ⟨by simp [OnBytes.sides], fun y => ?_⟩
    show Law.Calls OnBytes.sides (lower ((⟨z, y⟩ :: ·) <$> reads l)) _
    unfold lower
    rw [Hop.via_map]
    simpa [OnBytes.sides, lower] using Law.calls_map.2 (calls_lower_reads (V := V) l)
theorem ending_steps (ok : k.Ok) (K : ℕ) (fin : Bool → Seen (gameE k).V → Prop) :
    ∃ Inv, (Game.ending (gameE k) (fun _ => true) (ptsE k K) fin).Steps isOra OnBytes.sides Inv (2 ^ 41 + 2 ^ 6 + K) := by
  obtain ⟨Inv, s⟩ := gameE_steps k ok
  refine ⟨Inv, fun i => spends_widen (s.first i) (Nat.le_add_right _ _),
    fun x t hx v => spends_widen (s.host x t hx v) (Nat.le_add_right _ _), fun a t v => ?_⟩
  have hl : ((ptsE k K a t).filter fun _ => true).length ≤ K := by
    rw [List.filter_true]; unfold ptsE; rw [List.length_map]; exact List.length_take_le _ _
  exact OnBytes.calls_add (s.last a t v) fun b => Law.calls_map.2 (Law.calls_mono (calls_lower_reads _) hl)

theorem bad_nonneg : 0 ≤ badE := by
  unfold badE
  have := spentChance_nonneg Moulin.P; have := spentChance_nonneg q; have := ballChance_nonneg; have := auditChance_nonneg
  have : (0 : ℝ) ≤ 2 / 2 ^ 255 := div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  linarith
theorem rare_le (z : (gameE k).Z) : ((gameE k).ν z).toOuterMeasure (rareE k z) ≤ ENNReal.ofReal badE := by
  have n1 := spentChance_nonneg Moulin.P; have n2 := spentChance_nonneg q; have n3 := ballChance_nonneg
  have n4 := auditChance_nonneg
  rcases z with e | ((e | e | a) | f | e)
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · refine ((okH (G := G) (fun _ _ => 0) (.inl a)).2).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold badE; linarith
  · refine ((okGP (G := G) (fun _ _ => 0) (.inr f)).2).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold badE; linarith
  · exact e.elim
theorem spreadE : Spread (gameE k) (fun _ => true) (markE k) (1 / 2 ^ 512) := by
  intro z z' y' _ _ ne
  rcases z with e | ((e | e | a) | f | e)
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · rcases z' with e' | ((e' | e' | a') | f' | e')
    · exact e'.elim
    · exact e'.elim
    · exact e'.elim
    · have ne' : (Sum.inl a : Point) ≠ Sum.inl a' := fun h => ne (by rw [Sum.inl.inj h])
      exact le_of_eq_of_le (congrArg _ (Set.ext fun y => Sum.inl.inj_iff)) (spreadP _ _ ne' y')
    · exact le_of_eq_of_le (congrArg _ (Set.ext fun y => Sum.inl.inj_iff)) (spreadP (.inl a) (.inr f') (fun h => by cases h) y')
    · exact e'.elim
  · rcases z' with e' | ((e' | e' | a') | f' | e')
    · exact e'.elim
    · exact e'.elim
    · exact e'.elim
    · exact le_of_eq_of_le (congrArg _ (Set.ext fun y => Sum.inl.inj_iff)) (spreadP (.inr f) (.inl a') (fun h => by cases h) y')
    · have ne' : (Sum.inr f : Point) ≠ Sum.inr f' := fun h => ne (by rw [Sum.inr.inj h])
      exact le_of_eq_of_le (congrArg _ (Set.ext fun y => Sum.inl.inj_iff)) (spreadP _ _ ne' y')
    · exact e'.elim
  · exact e.elim

theorem endChance_le (ok : k.Ok) (K m : ℕ) (P : (Party G → Bytes) → Prog (Call G) Reply (EndE G))
    (v : Gains) (hv : v.Bounds isOra P) (hm : Common.Sends isOra P m) :
    (endGame k K).chance P ≤ max 0 (v.search 2 ((2 ^ 41 + 2 ^ 6 + K) * (m + 2)) badE) +
      v.collide 2 ((2 ^ 41 + 2 ^ 6 + K) * (m + 2)) (1 / 2 ^ 512) := by
  refine (endGame_split k K P).trans (add_le_add ?_ ?_)
  · obtain ⟨Inv, st⟩ := ending_steps k ok K (F1 k)
    have own := (tools.owns _ _ _ _ _ _ _ _ (Game.ending (gameE k) (fun _ => true) (ptsE k K) (F1 k)) isOra
      (onSide fun _ => true) P m hm).1 Inv _ st
    have C := tools.collides _ _ _ _ (Game.ending (gameE k) (fun _ => true) (ptsE k K) (F1 k)) isOra (fun _ => true) P
    exact (ending_le_rare k K P).trans ((C.2 v 2 _ (gameE_profile k) hv).2 (rareE k) badE bad_nonneg (fun z _ => rare_le k z) own)
  · obtain ⟨Inv, st⟩ := ending_steps k ok K (F2 k)
    have own := (tools.owns _ _ _ _ _ _ _ _ (Game.ending (gameE k) (fun _ => true) (ptsE k K) (F2 k)) isOra
      (onSide fun _ => true) P m hm).1 Inv _ st
    have C := tools.collides _ _ _ _ (gameE k) isOra (fun _ => true) P
    exact (((C.2 v 2 _ (gameE_profile k) hv).1 _ (markE k) (1 / 2 ^ 512) (by positivity) (spreadE k)).2 (ptsE k K) own).1
end Refine.MoulinMajorityFull.Level
