import MoulinMajority.WithoutKeyFile.Proof.Combined.MetParts
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame
variable {G : Setup} {o : ℕ} {l : Link G}

theorem tri_ending (g : Sized l) (h : ByteBlame.RoundLog G) (c : Party G → ℕ) :
    Tri (2 ^ 22) (h.discloseAndReplay l c) o 128 1024 128 fun _ => True := by
  have done {a : Finding G} {n : ℕ} (e : 1024 ≤ n := by omega) : Tri (2 ^ 22) (pure a : ByteBlame.Coordinator G _) n 128 1024 128 fun _ => True :=
    tri_pure e le_rfl trivial
  have few (i : Party G) (x : List Bytes) : (x.take (if i ∈ l.task.rounders then l.task.candidates else 0)).length ≤ 64 :=
    (List.length_take_le ..).trans (by
      have := g.tries; have := audits_le g.tries
      split_ifs
      exacts [show l.task.attempts + l.task.audits ≤ 64 by omega, by omega])
  unfold ByteBlame.RoundLog.discloseAndReplay
  refine (tri_gather g _ _ _).bind fun ⟨w, _⟩ _ => tri_ite done ?_
  refine (costs_filterM (c := 128 * 1 + 64) (fun i => ?_) _ g.olds).after (o' := 1024 + 128 * 19968) (by omega) fun _ _ =>
    tri_ite done (Costs.after (c := 128 * 19968) (o' := 1024) ((costs_each (a := fun i => if i ∈ l.task.parties then 19968 else 0) (b := fun _ => 0)
      fun i => ?_).mono ?_ (by simp)) le_rfl fun _ _ => done)
  · exact (costs_mapM (fun _ => (costs_gAt _ _).map _) _ (g.partners i)).next (c' := 64) fun _ =>
      (costs_fails h i _ (by simpa only [List.length_map, List.length_zipIdx] using few i _)).next (c' := 0) fun _ => costs_pure trivial
  · by_cases e : i ∈ l.task.parties
    · rw [if_pos e, if_pos e]; exact costs_own g h i _ (few i _) _
    · rw [if_neg e, if_neg e]; exact costs_pure trivial
  · rw [sum_in]; exact Nat.mul_le_mul_right _ g.old
theorem tri_early (key : KeyInfo) (task : Bytes) (p : PreCommit G (PrepResult G)) (h : ByteBlame.RoundLog G) (v : ByteBlame.View G) (r : Broadcast G)
    (c : Party G → ℕ) (g : Sized l) :
    Tri (2 ^ 22) (ByteBlame.coordBeforeCommit key task p l h v r c) 1024 128 1024 128 fun e => ∀ y, e = .inr y → Sized y.2.1 := by
  induction p generalizing l h v r c with
  | done κ => exact tri_pure le_rfl le_rfl (by rintro _ ⟨⟩; exact g)
  | fail => exact Tri.map _ ((tri_ending g h c).mono le_rfl le_rfl le_rfl le_rfl fun _ _ => nofun)
  | ask x => exact x.elim
  | send s k ih =>
    have done {a : Finding G} {n : ℕ} (e : 1024 ≤ n := by omega) : Tri (2 ^ 22) (pure (.inl a) : ByteBlame.Coordinator G _) n 128 1024 128
        fun e : Finding G ⊕ PrepResult G × Link G × ByteBlame.RoundLog G × (Party G → ℕ) => ∀ y, e = .inr y → Sized y.2.1 := tri_pure e le_rfl nofun
    have few (x : List Bytes) : ((l.audited.sort (· ≤ ·)).zip x).length ≤ 32 := by
      rw [List.length_zip, length_sort]; exact (min_le_left ..).trans g.audited
    rw [ByteBlame.coordBeforeCommit]
    refine (tri_gather g _ _ _).bind fun ⟨w, at'⟩ _ => tri_ite done ?_
    extract_lets -underBinder m typed b jp
    have e (word) : Tri (2 ^ 22) (jp word) (2 ^ 21) 128 1024 128 fun e => ∀ y, e = .inr y → Sized y.2.1 := by
      refine (costs_taking g _).after (o' := 2 ^ 20) (by omega) fun ⟨l', r', _⟩ g' => tri_ite ((tri_ending g _ _).bind fun _ _ => done)
        (tri_ite ?_ ((ih _ _ _ _ _ _ g').mono (by omega) le_rfl le_rfl le_rfl fun _ => id))
      refine (costs_filterM (c := 32) (fun i => costs_fails h i _ (few _)) _ g.rounders).after (o' := 2 ^ 19) (by omega) fun _ _ =>
        tri_ite done ?_
      refine (costs_mapM (c := 32 * 8) (fun i => (costs_mapM (fun _ => (costs_dithers _ _ _).map _) _ (few _)).map _) _ g.rounders).after
        (o' := 1024) (by omega) fun _ _ => tri_ite ((tri_ending g _ _).bind fun _ _ => done) (ih _ _ _ _ _ _ g')
    exact tri_ite ((costs_drawn _).after (by omega) fun _ _ => e _) (tri_ite
      (((costs_oracles (Hop.calls_one _)).map _).after (by omega) fun _ _ => e _)
      ((costs_pure (c := 0) (Q := fun _ => True) trivial).after (by omega) fun _ _ => e _))
end MoulinMajority.WithoutKeyFile.OnBytes
