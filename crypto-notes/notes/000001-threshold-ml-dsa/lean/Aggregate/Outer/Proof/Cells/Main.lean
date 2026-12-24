import Aggregate.Outer.Proof.Cells.Accept
import Aggregate.Outer.Proof.Chains.Law
import Aggregate.Outer.Proof.Chains.Zero

open Classical

namespace Aggregate.Iop.Compile

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Chains

variable {T : Sorts}

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val}

theorem st_mono_acc (hw : D.Within D') (h : G.system.sys.ST D) : G.system.sys.ST D' := by
  obtain ⟨c, c', u, u', hne, hu, hu', hl, hk⟩ := h
  exact ⟨c, c', u, u', hne, hw _ _ hu, hw _ _ hu', hl, hk⟩

end Game

namespace Game

variable {G : Game T} {D : DB (Cell T) T.Val}

theorem put_of_ne_acc {c j : Cell T} (h : c ≠ j) (u : T.Val) : D.put j u c = D c := by
  simp [DB.put, h]

theorem Linked.of_put_acc {c : Cls} {i : RoundNumber} {k : T.CV} {m : T.Msg} {u : T.Val} {ch : Chain T}
    (h : G.Linked (D.put (.round c i k m) u) ch) (hi : ch.num.val ≤ i.val) : G.Linked D ch := by
  induction ch with
  | first c' m' => trivial
  | next ch n k' m' ih =>
    obtain ⟨hl, hn, v, hv, hk⟩ := h
    have hi' : n.val ≤ i.val := hi
    refine ⟨ih hl (by omega), hn, v, ?_, hk⟩
    rw [← hv]
    refine (put_of_ne_acc (fun he => ?_) u).symm
    obtain ⟨k₀, m₀, hkm⟩ := ch.last_round_acc
    rw [hkm] at he
    have := congrArg Fin.val (Cell.round.inj he).2.1
    omega

theorem Reads.of_put_acc {c : Cls} {i : RoundNumber} {k : T.CV} {m : T.Msg} {u : T.Val} {ch : Chain T}
    {x : Cell T} (h : G.Reads (D.put (.round c i k m) u) ch x) : G.Reads D ch x := by
  induction h with
  | own hc => exact Reads.own hc
  | down _ hf hu hfield ih =>
    refine Reads.down ih hf ((put_of_ne_acc (fun he => ?_) u).symm.trans hu) hfield
    rw [he] at hf
    exact hf

theorem lastChance_le_luck_acc (hS : StepStmt) [Fintype T.Val] [Fintype T.Y] {N : NumsFR}
    {luck : DB (Cell T) T.Val → Cell T → ℚ} (hR : Rules G N) (hOk : N.Ok) (hCh : G.Charges luck)
    (D D' : DB (Cell T) T.Val) (j : Cell T) (hw : D.Within D') (hj : D' j = none) :
    G.system.sys.lastChance D' j ≤ luck D j := by
  by_cases hex : ∃ u ch, G.system.sys.Edge D' j u ch ∧ G.system.sys.last ch = j
  · obtain ⟨u, ch, ⟨hst, ⟨l, hready, -⟩, -⟩, hlast⟩ := hex
    obtain rfl : Chain.last ch = j := hlast
    have hr : G.Ready D' ch l := by
      obtain ⟨k, m, hkm⟩ := Chain.last_round_acc ch
      rw [hkm] at hready
      exact ⟨hready.1.of_put_acc le_rfl, hready.2.1, hready.2.2.of_put_acc⟩
    have hput : D'.Within (D'.put (Chain.last ch) u) := fun c v hc =>
      (put_of_ne_acc (fun he => by simp [he, hj] at hc) u).trans hc
    refine ((hS T G N hR hOk).2 D' ch l hj hr).trans ?_
    split_ifs with hf
    · exact hCh.1 _ _
    · exact hCh.2 D D' ch l hw (fun h => hst (st_mono_acc hput h)) hj hr hf
  · have he : {u | ∃ ch, G.system.sys.Edge D' j u ch ∧ G.system.sys.last ch = j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => hex ⟨u, hu⟩
    have h0 : G.system.sys.lastChance D' j = 0 := by
      rw [Oracle.System.lastChance, he]
      simp [Compressed.chance]
    exact h0 ▸ hCh.1 D j

end Game

section Measured

variable {C V W : Type} {K : ℕ} [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

theorem measuredFrom_le_add_acc {E E₁ E₂ : DB C V → DB C V → Prop}
    (h : ∀ R D, E R D → E₁ R D ∨ E₂ R D) (P : Prog C V W K)
    (Ψ : (C → V) → Reg C V W K → ℂ) (R : DB C V) :
    measuredFrom E P Ψ R ≤ measuredFrom E₁ P Ψ R + measuredFrom E₂ P Ψ R := by
  induction P generalizing Ψ R with
  | stop =>
    simp only [measuredFrom, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D _ => ?_
    have hm : 0 ≤ mass fun z => ∑ f, toDB R D f * Ψ f z :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := h R D
    split_ifs <;> first | linarith | tauto
  | call c next ih =>
    simp only [measuredFrom, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => ih v _ _
  | layer slots next ih => exact ih _ _
  | act m op next ih =>
    simp only [measuredFrom, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun o _ => ih o _ _

theorem measured_le_of_null {E E₁ E₂ : DB C V → DB C V → Prop} (P : Prog C V W K)
    (ψ : Reg C V W K → ℂ) (h : ∀ R D, E R D → E₁ R D ∨ E₂ R D) (h0 : measured P ψ E₂ = 0) :
    measured P ψ E ≤ measured P ψ E₁ := by
  have := measuredFrom_le_add_acc h P (fun _ z => ψ z / (√(Fintype.card (C → V)) : ℝ)) fun _ => none
  unfold measured at h0 ⊢
  linarith

end Measured

theorem ob_of_steps (hS : StepStmt) (hA : AcceptStmt) (hLaw : ObLawStmt) (hSound : ObSoundStmt)
    (hZ : ObZeroStmt) : RootObStmt := by
  intro T W _ _ _ _ _ K G N luck P ψ q d h hR hOk hCh hCaps hmass
  have hM := (hS T G N hR hOk).1
  have hluck := Game.lastChance_le_luck_acc hS hR hOk hCh
  obtain ⟨-, hrec, hin, hzero⟩ := hLaw _ _ W K P ψ
  refine ⟨fun hLift a e ha he => ⟨?_, ?_⟩, fun hq => ?_⟩
  · refine (measured_le_of_null P ψ (fun R D hE => ?_) hin).trans
      (hLift _ _ W K G.system N luck P ψ q d h a e hM hOk hluck hCaps hmass ha he)
    by_cases hw : R.Within D
    · exact Or.inl ((hA T G N R D hR hw).1 hE)
    · exact Or.inr hw
  · exact (P.prob_mono ψ fun D hE D' hw => (hA T G N D D' hR hw).2 hE).trans
      (hSound hLift _ _ W K G.system N luck P ψ q d h a e hM hOk hluck hCaps hmass ha he)
  · subst hq
    refine (measured_le_of_null (E₁ := fun R _ => G.system.sys.PP R) P ψ (fun R D hE => ?_)
      (hzero d h hCaps)).trans ?_
    · by_cases hw : R = D
      · subst hw
        exact Or.inl ((hA T G N R R hR fun _ _ hc => hc).1 hE)
      · exact Or.inr hw
    · rw [hrec]
      exact (hZ _ _ W K G.system N luck P ψ d h hM hOk
        (fun D j => hluck D D j fun _ _ hc => hc) hCaps hmass).1

theorem ob_of_step (hS : StepStmt) : RootObStmt :=
  ob_of_steps hS root_accept ob_law ob_sound ob_zero

end Aggregate.Iop.Compile
