import Honest.Links
import Honest.BEnd
import Honest.FPhase
/-! No other challenge opens. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq} {un used : List Nat}
  {t : Nat} {P : Place → SP} {I : List Nat} {M : Bytes} {L : List (Sig.NP Int)}

theorem chalIx_no (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans3 o (U.par hd) x d rs I L (P i)))
    (hs : ¬ Stray o (U.par hd) I d P m (selected x d (rows (U.par hd) rs I L))) {g : Nat} (h1 : g < 2 * (nonces I).length)
    (h2 : selected x d (rows (U.par hd) rs I L) ≠ some g) :
    ¬ ∀ i, EncResps (U.par hd) I g i → (unlock o (U.par hd) I m i g).take 32 = List.replicate 32 0 := fun c => by
  obtain ⟨r0, r2, r6, -⟩ := rows_facts h q hL
  refine hs ⟨g, h1, h2, fun i hi => ?_⟩
  have n1 : g < L.length := by omega
  by_cases e : keyFrom (U.par hd) m i g = keyOf (P i).out (phNo I) g
  · refine .inl fun u hu => ?_
    have nz := nu_ne (x := x) (d := d) (L := rows (U.par hd) rs I L) (by rw [r0]; exact ⟨r2, r6⟩) (by rw [r0]; exact n1) h2
    have ix := List.idxOf_lt_length_of_mem hi.1
    have w := congrArg (fun l => l.getD u 0) ((p2_key_gen h q hL hm n1 hi.1).symm.trans e)
    have ev := p2_ex_val h q (u := 10 + (60 * (U.par hd).S.idxOf i + 10 * g + u)) (by omega)
    simp only [PB.Alg.tab_getD, if_pos hu] at w
    rw [show xb + 8192 * phNo I + 10 + (60 * (U.par hd).S.idxOf i + 10 * g + u) =
      xb + 8192 * phNo I + (10 + (60 * (U.par hd).S.idxOf i + 10 * g + u)) by omega, ev] at w
    rw [show 8192 * phNo I + 10 + 60 * (U.par hd).S.idxOf i + 10 * g + u = 8192 * phNo I + (10 + (60 * (U.par hd).S.idxOf i + 10 * g + u)) by omega]
    generalize ((d.ex _ : Nat) : FP) = A at w ⊢
    generalize nuOf _ g = N at w nz
    generalize List.getD _ u (0 : FP) = B at w
    grind
  · refine .inr ⟨e, encResp_stray o.H _ _ (p2_z_len (P i).out (P i).share.sec ((nonces I).getD (g / 2) 0) (L.getD g 0)) ?_⟩
    have := c i hi
    rw [unlock_eq h hL hm n1 hi] at this
    exact this
theorem third_msg (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M)
    (e : evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par hd) rs.cs wh (evalH o.H (muProg k M))
      (psiOf o (U.par hd) rs I M (phase o U (U.par hd) rs t I M P).m1) I) = some L) :
    L.length = 2 * (nonces I).length ∧ ∀ i ∈ (U.par hd).S, (phase o U (U.par hd) rs t I M P).m3 i = outOf (ans3 o (U.par hd) x d rs I L (P i)) := by
  generalize es : phase o U (U.par hd) rs t I M P = s at e ⊢
  have em1 : ∀ i, s.m1 i = outOf (call o U (P i) .begin (codeBytes I) M).1 := fun _ => by rw [← es]; rfl
  have m1 : ∀ i ∈ (U.par hd).S, s.m1 i = outOf (ans1 o U (U.par hd) rs I M (P i)) := fun i hi => by rw [em1, ph_begin h q hi]
  have f1 := ph_first h q m1
  have em2 : ∀ i, s.m2 i = outOf (call o U (call o U (P i) .begin (codeBytes I) M).2.1 .phase (reply1 o (U.par hd) rs t I M s.m1 i) []).1 :=
    fun _ => by rw [← es]; rfl
  have em3 : ∀ i, s.m3 i = outOf (call o U (call o U (call o U (P i) .begin (codeBytes I) M).2.1 .phase (reply1 o (U.par hd) rs t I M s.m1 i) []).2.1 .phase
      (reply2 (U.par hd) t I s.m2 i) []).1 := fun _ => by rw [← es]; rfl
  dsimp only at f1
  rw [e] at f1
  obtain ⟨th, f1⟩ := f1
  obtain ⟨hL, -⟩ := picks_facts o k M (U.par hd) rs wh _ I e
  have m2 : ∀ i ∈ (U.par hd).S, s.m2 i = outOf (ans2 o U (U.par hd) rs I L th (P i)) := fun i hi => by rw [em2, ph_begin h q hi, f1 i hi]
  exact ⟨hL, fun i hi => by rw [em3, ph_begin h q hi, f1 i hi, ph_second h q hL m2 hi]⟩
attribute [local irreducible] session Job.run phase phaseC Job.after Crew.after
/-- **No other challenge opens, on the program text.** -/
theorem only_chalIx : OnlyC := by
  intro O W h o J k x d a wh un used l I M L S
  dsimp only
  intro hl hr ht hI hu hM hb e hs g h1 h2
  have T := tie_phase (J := J) S.1 (J.run O W o (setup W h) 20).2 (t := l.length) (by omega) hI hb (tie_after S l (by omega) hl)
  dsimp only at T
  have q : Asked un l.length I M := ⟨ht, hI, hu, hM, hb⟩
  rw [(phase_congr (t := 0) (I := I) o _ _ M fun i hi => (T i hi).1).2.1] at e
  obtain ⟨hL, m3⟩ := third_msg (x := x) (d := d) hr q e
  have := chalIx_no hr q hL (fun i hi => (T i hi).2.2.1.trans (m3 i hi)) hs h1 h2
  exact Classical.byContradiction fun c => this fun i hi => Classical.byContradiction fun n => c ⟨i, hi, n⟩
end Threshold.Moulin.Hon
