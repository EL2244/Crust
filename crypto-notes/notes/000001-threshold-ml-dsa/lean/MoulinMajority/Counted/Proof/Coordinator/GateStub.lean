import MoulinMajority.Counted.Proof.Coordinator.GateTop
open Cost
noncomputable section
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8000
namespace MoulinMajority.Counted.Cheaters
open MoulinMajority MoulinMajority.Counted.Programs Shared.Games Shared.GamesMoulin Cost.Val MoulinMajority.Counted.Cheaters.Gate
variable {G : Setup} (k : Kit G)
def gatePrices : Prices4 where
  move := ⟨9 * 2 ^ 40 + 2 ^ 10, 39456, 1, 0, 0, 14⟩
  «show» := ⟨0, 0, 0, 0, 0, 0⟩
  sec := ⟨2 ^ 15, 0, 0, 0, 1, 0⟩
  ora := ⟨2 ^ 28 + 2 ^ 7, 8, 0, 0, 0, 1⟩
theorem gate_cert : GateCert k (kept k) (2 ^ 22) gatePrices ⟨55 * 2 ^ 31 + 2 ^ 17, 2752, 0, 0, 0, 13⟩ := by
  refine ⟨⟨.pair .id emptyCode, .comp .ask .fst, hostCode k, lastCode k⟩, ?_, fun E β π L δ _ φ N' u hN b N e =>
    ⟨fun j _ => kept k β j, fun i w h => ?_, fun j _ x v s t _ o h _ => ?_, fun j hj x v s t _ o h hS => ?_, fun j hj a w s t _ h hS => ?_⟩⟩
  · simp only [Reduction.size, hostCode, wordCodes, moveCodes]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · exact .ret ⟨h, 0, kept_empty i, by simp⟩
  · have l := L.large
    obtain ⟨_, ⟨⟩, h, m⟩ := h
    rcases x with x | x
    · cases o
    have c : (atop E (wiredPort β φ)).call (.inl x) (.inl v) := ⟨_, rfl, h, m⟩
    obtain ⟨rfl, h⟩ := h
    rcases x with (y | y | _) | (y | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact h.elim | (cases o; done) | skip
    all_goals
      refine .ask c fun r w p => .ret ⟨p, rfl, ?_⟩
      simp only [big] at h
      simp only [ontoPort, wiredPort, dutyPort, port, realFee, Prices4.at, Price.at, gatePrices, Val.fst, Val.size, ByteMove.isOra, if_true,
        Nat.size_zero]
      omega
  · refine (host_sim (hj.trans hN) x o h hS).mono fun y z g p => ⟨p.1, 0, p.2.1, p.2.2.trans ?_⟩
    have l := L.large
    have f : (dutyPort β (gatePrices.at π φ)).fee x = (gatePrices.at π φ).move := by
      rcases x with x | x; · rfl
      cases x <;> first | rfl | exact absurd rfl o
    rw [f]; simp only [Poly.at, Poly.pure, Prices4.at, Price.at, gatePrices]; omega
  · refine (last_sim (by omega) hj h hS).mono fun y z g p => ⟨p.1, ?_⟩
    have l := L.large; have := p.2
    simp only [Poly.at, Poly.pure, Price.at] at *; omega
end MoulinMajority.Counted.Cheaters
