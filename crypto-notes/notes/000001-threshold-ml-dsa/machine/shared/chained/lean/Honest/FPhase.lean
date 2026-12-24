import Honest.FPh2
/-! An honest phase. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

theorem phase_ok : Phase := by
  intro o U hd k x d a rs wh un used t P I M h ht hS hun hM hb R s ψ A next rest
  have q : Asked un t I M := ⟨ht, hS, hun, hM, hb⟩
  have m1 : ∀ i ∈ R.S, s.m1 i = outOf (ans1 o U R rs I M (P i)) := fun i hi => by
    show outOf (call o U (P i) .begin (codeBytes I) M).1 = _; rw [ph_begin h q hi]
  have f1 := ph_first h q m1
  have r2 : ∀ i ∈ R.S, call o U (call o U (P i) .begin (codeBytes I) M).2.1 .phase (reply1 o R rs t I M s.m1 i) [] =
      call o U (st1 o R k rs I M (P i)) .phase (reply1 o R rs t I M s.m1 i) [] := fun i hi => by rw [ph_begin h q hi]
  have em2 : ∀ i, s.m2 i = outOf (call o U (call o U (P i) .begin (codeBytes I) M).2.1 .phase (reply1 o R rs t I M s.m1 i) []).1 := fun _ => rfl
  have em3 : ∀ i, s.m3 i = outOf (call o U (call o U (call o U (P i) .begin (codeBytes I) M).2.1 .phase (reply1 o R rs t I M s.m1 i) []).2.1 .phase
      (reply2 R t I s.m2 i) []).1 := fun _ => rfl
  have eP : ∀ i, s.P i = (call o U (call o U (call o U (call o U (P i) .begin (codeBytes I) M).2.1 .phase (reply1 o R rs t I M s.m1 i) []).2.1 .phase
      (reply2 R t I s.m2 i) []).2.1 .free (freeIn o R t I s.m3 i) []).2.1 := fun _ => rfl
  have eta : ∀ i ∈ R.S, ∀ φ, stAt o R k rs I M (P i) φ = { stAt o R k rs I M (P i) φ with unused := rest } := fun i hi φ => by
    have e : (stAt o R k rs I M (P i) φ).unused = rest := by
      show (P i).unused.filter _ = _; rw [(h.partySlot i hi).2.2.2.2.2.2.2.2.2.2.1]
    rw [← e]
  refine ⟨psi_val h q m1, ?_⟩
  have eψ : psiOf o (U.par hd) rs I M s.m1 = ψ := rfl
  simp only [eψ] at f1
  revert f1
  cases e : evalH o.H (picksOf o.E A R rs.cs wh (evalH o.H (muProg k M)) ψ I) with
  | none =>
    intro f1
    refine ⟨fun i hi => by rw [em2, r2 i hi, f1 i hi]; rfl, h.next q (fun i hi => ⟨{ ph0 o k rs I M with over := true }, rfl, ?_⟩) (.inl rfl)⟩
    obtain ⟨b, hb'⟩ : ∃ b, freeIn o R t I s.m3 i = t :: b := by unfold freeIn; split <;> exact ⟨_, rfl⟩
    obtain ⟨b2, hb2⟩ : ∃ b, reply2 R t I s.m2 i = t :: b := ⟨_, rfl⟩
    rw [eP, r2 i hi, f1 i hi, hb', hb2, ph_over h hi rfl (.inl rfl)]
    show (call o U (stAt o R k rs I M (P i) _) .free _ []).2.1 = _
    rw [ph_over h hi rfl (.inr rfl)]
    exact eta i hi _
  | some L =>
    intro ⟨th, f1⟩ hs
    obtain ⟨hL, pk⟩ := picks_facts o k M R rs wh ψ I e
    have m2 : ∀ i ∈ R.S, s.m2 i = outOf (ans2 o U R rs I L th (P i)) := fun i hi => by rw [em2, r2 i hi, f1 i hi]
    have m3 : ∀ i ∈ R.S, s.m3 i = outOf (ans3 o R x d rs I L (P i)) := fun i hi => by rw [em3, r2 i hi, f1 i hi, ph_second h q hL m2 hi]
    have eQ : ∀ i ∈ R.S, s.P i = (call o U (stAt o R k rs I M (P i) (ph3 o k rs I M L th)) .free (freeIn o R t I s.m3 i) []).2.1 := fun i hi => by
      rw [eP, r2 i hi, f1 i hi, ph_second h q hL m2 hi]
    have gs := chalIx_sel h q hL m3 hs
    refine ⟨gs, ?_⟩
    have er : withKits I (R.kits rs.cs I) L = rows R rs I L := rfl
    rw [er]
    cases es : selected x d (rows R rs I L) with
    | none =>
      refine h.next q (fun i hi => ⟨{ ph3 o k rs I M L th with over := true }, rfl, ?_⟩) (.inl rfl)
      have fi : freeIn o R t I s.m3 i = t :: 6 :: encP (List.replicate 10 0) := by unfold freeIn; rw [gs.trans es]
      rw [eQ i hi, fi]
      exact (ph_free h q hi).1.trans (eta i hi _)
    | some g =>
      obtain ⟨r0, r2', r6, -, -, rz⟩ := rows_facts h q hL
      have n1 := (nu_sel (by rw [r0]; exact ⟨r2', r6⟩) es).1
      rw [r0] at n1
      have rv := fun n hn => resp_val h q hL m3 es ψ (n := n) hn
      have e32 : (nonces I).getD (g / 2) 0 < 32 := PB.Alg.getD_lt (fun y hy => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; exact Nat.mod_lt _ (by omega)) (by omega) _
      refine ⟨h.next q (fun i hi => ⟨{ ph3 o k rs I M L th with over := true }, rfl, ?_⟩) (.inr ⟨g, rfl⟩), (pk g n1).1, (pk g n1).2, rv, fun i hi => ?_⟩
      · have fi : freeIn o R t I s.m3 i = t :: g :: encP (keyOf (P i).out (phNo I) g) := by
          unfold freeIn; rw [gs.trans es]; show t :: g :: encP (keyFrom R s.m3 i g) = _; rw [key_sel h q hL m3 es hi]
        rw [eQ i hi, fi]
        exact (ph_free h q hi).2 g (by omega)
      · rw [h.key.2.2.1]
        exact resp_eq A x _ _ _ _ _ rv (fun m hm => h.commit _ m e32 hm) hi
end
end Threshold.Moulin.Hon
