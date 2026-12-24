import MoulinBinary.OutEnd
import Coordinator.PairEnd
/-! Pairs on machine code. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
/-- As Pairs, with all calls on the binaries. -/
def PairsOn {ι ι' ε : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (D : ι' → Binary ε) (phaseEntry : ε → Lang.Proc) (R : Coordinator) (ask : Lang.Proc) (red) :=
  BoundedOn B code D phaseEntry red Docket.strings fun m x W c w P => (c.stage m R W w P x).bind (mispaired ask W c w · x)
variable {W : Num → Com} {O : Oracle} {ask : Lang.Proc} {x : Runner} {w : World Store} {c : Docket} {r : List Nat × Stage PartySlots}
theorem mispaired_one (f : r.2.flag = true) : 1 ≤ (Orc.under O (mispaired ask W c w r)).E ind := by
  obtain ⟨y, z, f', g, -⟩ := run_apes O Lang.Proc.events r.2 ask [r.1.getD 0 0 % 128, r.1.getD 1 0 % 128, r.1.getD 2 0 % 6] [] [] []
  rw [mispaired, gives_under (g.map _), decide_eq_true (.inl (by simp only [f, Bool.true_or])), ind_true]
theorem mispaired_le (hx : Mimic O x ask) (h : Upto (2 ^ 31) r.2.phaseCoord.1 ∧ Upto (2 ^ 31) r.2.phaseCoord.2) :
    (Orc.under O (mispaired ask W c w r x)).E ind ≤ (Orc.under O (mispaired ask W c w r)).E ind := by
  obtain ⟨y, z, f', g, t⟩ := run_apes O x r.2 ask [r.1.getD 0 0 % 128, r.1.getD 1 0 % 128, r.1.getD 2 0 % 6] [] [] []
  rcases t hx h ((Upto.cons (by omega) (Upto.cons (by omega) (Upto.cons (by omega) (Upto.nil (n := 0))))).mono (by decide)) .nil .nil .nil with f | f
  · refine Rat.le_trans (le_one _) ?_
    rw [mispaired, gives_under (g.map _), decide_eq_true (.inl f), ind_true]
  · rw [mispaired, mispaired, gives_under (g.map _), gives_under (f.1.map _)]
end Threshold.Moulin.Out
namespace Threshold.Moulin.On
open Lang Processor Out JCode
/-- **No pair of two honest holders, with parties and coordinator on machine code.** -/
theorem pairs : PairsOn (moulin JCode.entry) JCode.entry (phaseCoord phaseEntry) phaseEntry coordinator JCode.claims reductionF := by
  have hB := fun i => (carried i).1
  have k : ∀ {O x}, (∀ e, Mimic O x (phaseEntry e)) → ∀ p ∈ [coordinator.open, coordinator.take, coordinator.next, coordinator.call, JCode.claims],
      Mimic O x p := fun h p m => (phaseEntry_all p (List.mem_append_left [_, _, _, _] m)).elim fun e q => q ▸ h e
  refine bounded_on hB tidy (fun i => (coordinator_carried i).1) phaseEntry_tidy _
    (pairs_of (refines_opened (room_eq ▸ JPf.refines)) (laid_opened laid) RPf.serves_keep F.firsts F.found)
    (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => plain_one (fun _ => mispaired_one) f
  have k := k hx
  simp only [List.forall_mem_cons] at k
  exact plain_le ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩ hw hs (fun y j a => let ⟨r, u, v⟩ := serve_apes hB tidy hX _ (hs _ (.tail _ (.head _))) y j a
    ⟨r, u, fun j l => (v j.2 l).imp_right fun e => ⟨e.1, ⟨trivial, e.2.1⟩, e.2.2⟩⟩) (fun _ => mispaired_le k.2.2.2.2.1) (fun _ => mispaired_one) hP
end Threshold.Moulin.On
