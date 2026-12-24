import SeedEngine.Keyed.Proof.KeepsCount
import SeedEngine.Keyed.Proof.Veiled
/-! The calls of the veiled run. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type}

theorem openedV_asks (F : K.Fn) (g : K.Streams) {c : G.Call} (hc : ¬ IsFix c) (s : G.Real × Option K.Named) :
    openedV X S F g (.run c) s =
      (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (routeV S F g (s.2.getD (Classical.arbitrary _))) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

theorem inv_openedV (F : K.Fn) (g : K.Streams) (c : KCall K) (s : G.Real × Option K.Named) (hs : Inv X s.1) :
    Common.Leaves (fun r => Inv X r.2.1) (openedV X S F g c s) := by
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; exact hs
    · rw [openedV_asks F g hc]
      exact Ends.map' (Ends.via (inv_asks hs c) _) fun _ h => h
  | fix k => exact hs.dressed s.1.hid fun _ => rfl
  | read a x => exact hs

theorem veiled_reads (F : K.Fn) (g : K.Streams) {A : K.Holder α} {m : ℕ} (hm : A.Calls (KCall.mark Call.reads) m) :
    (veiled X S F g A).Calls Sum.isRight (G.perStep * m) := by
  refine (Prog.Calls.serve (fun c s => ?_) hm _).map
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [openedV_asks F g hc]
    have all := calls_union (fun a => Sum.elim (fun _ => false) fun y : G.H × G.Program × G.Use => y.2.2.key = a) _
      (hiddenKeys {G.plus}) fun a _ => stepReads G X c s.1 a
    refine (calls_via_one (fun x => ?_) all).map.mono ?_
    · rcases x with z | ⟨j, P, u⟩
      · exact .call_zero rfl _
      · simp only [routeV]
        split_ifs with e
        · exact (Prog.Calls.call_one _).mono (by simp [e])
        all_goals trivial
    · simp only [KCall.mark, perStep]
      cases c.reads
      · simp
      · simp only [if_true, Bool.toNat_true, mul_one, le_refl]
  | fix k => trivial
  | read a x => trivial

theorem veiled_hashes (hX : X.Shaped) (F : K.Fn) (g : K.Streams) {A : K.Holder α} {N : Counts} (hN : N.Keeps A) :
    (veiled X S F g A).Calls Sum.isLeft (N.calls G) := by
  refine (calls_serve_two (I := fun s => Inv X s.1) (fun c s hs => ?_) (inv_openedV F g) hN.1 hN.2.1 (Inv.first _)).map
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [openedV_asks F g hc]
    refine (calls_via_one (fun x => ?_) (asks_hashes' hX hs c)).map
    rcases x with z | ⟨j, P, u⟩
    · exact .call_one _
    · simp only [routeV]
      split_ifs
      · exact .call_zero rfl _
      all_goals trivial
  | fix k => trivial
  | read a x => trivial

end SeedEngine.Keyed.Proof
