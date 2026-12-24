import Faest.QProof.GuessHyb
import Faest.QProof.QAtMost
import Faest.Spec.QGuess
/-! The weight of the queries is at most the sum of the success probabilities of `stopAt` over the stopping points. -/
namespace Faest
open Prog
namespace GS
variable {m d : Nat} {γ : Query → Rat} {α : Type}

theorem run_mb (H : Fn m) (f : Fin d → Nat → Bool) (G : Bits → Rat) : ∀ n acc (ψ : QState d),
    (QProg.measureBits (S := RO m) (m := m) f n acc).runK H ψ (fun z χ => G z * qnorm χ) =
      lsum (List.finRange d) fun w => G ((List.range n).map (f w) ++ acc) * (ψ w * ψ w)
  | 0, acc, ψ => by simp [QProg.measureBits, qnorm_eq, lsum_mul_left]
  | n + 1, acc, ψ => by
    simp only [QProg.measureBits, QProg.runK, run_mb H f G n, ← lsum_add]
    refine lsum_congr fun w _ => ?_
    rw [List.range_succ, List.map_append, List.append_assoc]
    unfold cut; cases h : f w n <;> simp [h]

theorem range_succ' (j : Nat) (f : Nat → Rat) :
    lsum (List.range (j + 1)) f = f 0 + lsum (List.range j) fun i => f (i + 1) := by
  rw [List.range_succ_eq_map, lsum_cons, lsum_map]

theorem mass_stop (H : Fn m) (t : Tag) (n : Nat) (G : Bits → Rat) (hG : ∀ z, 0 ≤ G z)
    (g0 : ∀ q, q.tag ≠ t → γ q = 0) (g1 : ∀ q, γ q ≤ G q.inp)
    (g2 : ∀ q, γ q ≤ G ((List.range n).map (q.inp.getD · false)))
    (p : QProg (RO m) m d α) (N : Nat) (hp : p.AtMost (fun x : Query => x.tag = t) (·.tag = t) N) (ψ) :
    Mass γ H p ψ ≤ lsum (List.range N) fun i => (p.stopAt t n i).runK H ψ fun z χ => G z * qnorm χ := by
  induction p generalizing N ψ with
  | pure a => exact lsum_nonneg fun _ _ => Rat.mul_nonneg (hG _) (qnorm_nonneg _)
  | unif j k ih =>
    simp only [Mass, QProg.stopAt, QProg.runK]; rw [← avg_lsum]; exact avg_mono fun i => ih i N (hp i) ψ
  | gate U h k ih => exact ih N hp _
  | measure b k ih =>
    simp only [Mass, QProg.stopAt, QProg.runK, lsum_add]
    have := ih true N (hp true) (cut b true ψ); have := ih false N (hp false) (cut b false ψ); grind
  | query q k ih =>
    unfold QProg.AtMost at hp
    by_cases e : q.tag = t
    · simp only [e, decide_true, ite_true] at hp
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [range_succ']
      simp only [Mass, QProg.stopAt, e, ite_true, Nat.add_one_ne_zero, ite_false, QProg.runK, Nat.add_sub_cancel]
      have := ih (H q) N (hp.2 _) ψ
      have := Rat.mul_le_mul_of_nonneg_right (g1 q) (qnorm_nonneg ψ)
      grind
    · simp only [e, decide_false, Bool.false_eq_true, ite_false] at hp
      simp only [Mass, QProg.stopAt, e, ite_false, QProg.runK, g0 q e, Rat.zero_mul, Rat.zero_add]
      exact ih (H q) N (hp _) ψ
  | qquery x put h k ih =>
    unfold QProg.AtMost at hp
    split at hp
    · next e =>
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [range_succ']
      simp only [Mass, QProg.stopAt, e, ite_true, Nat.add_one_ne_zero, ite_false, QProg.runK, Nat.add_sub_cancel,
        run_mb, List.append_nil]
      have := ih N hp.2 fun w => ψ (put (H (x w)) w)
      have : qm γ x ψ ≤ _ := lsum_mono fun w _ => Rat.mul_le_mul_of_nonneg_right (g2 (x w)) (sq_pos (ψ w))
      grind
    · next e =>
      have z : qm γ x ψ = 0 := by
        unfold qm
        rw [lsum_congr (g := fun _ => 0) fun w hw => by
          rw [g0 _ fun k => e (List.any_eq_true.2 ⟨w, hw, by simpa using k⟩), Rat.zero_mul], lsum_zero]
      simp only [Mass, QProg.stopAt, e, ite_false, QProg.runK, z, Rat.zero_add, Bool.false_eq_true]
      exact ih N hp _

theorem range_avg (N : Nat) (f : Nat → Rat) :
    lsum (List.range N) f = N * avg fun i : Fin (N - 1 + 1) => f i := by
  cases N with
  | zero => simp
  | succ N =>
    show _ = _ * avg fun i : Fin (N + 1) => f i
    have : lsum (List.range (N + 1)) f = lsum (Enum.elems : List (Fin (N + 1))) fun i => f i := by
      show _ = lsum (List.finRange _) _
      rw [← lsum_map (List.finRange (N + 1)) Fin.val f]; congr 1
      exact List.ext_getElem (by simp) (by simp)
    rw [this, avg, card_fin]
    have : ((N + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (Nat.succ_pos N))
    grind

theorem stop_atMost {t n} {p0 p' : Query → Bool} (p : QProg (RO m) m d α) : ∀ i N,
    p.AtMost p0 p' N → (p.stopAt t n i).AtMost p0 p' N := by
  have mb : ∀ (f : Fin d → Nat → Bool) n acc N,
      (QProg.measureBits (S := RO m) (m := m) f n acc).AtMost p0 p' N := fun f n => by
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih => exact fun _ _ _ => ih _ _
  induction p with
  | pure a => exact fun _ _ _ => trivial
  | unif j k ih => exact fun i N h a => ih a i N (h a)
  | gate U h k ih => exact fun i N h => ih i N h
  | measure b k ih => exact fun i N h a => ih a i N (h a)
  | query q k ih =>
    intro i N h
    have key : ∀ i, (QProg.query (S := RO m) q fun r => (k r).stopAt t n i).AtMost p0 p' N := fun i => by
      unfold QProg.AtMost at h ⊢
      split at h
      · next e => rw [ite_eq_left e]; exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
      · next e => rw [ite_eq_right e]; exact fun r => ih r _ _ (h r)
    unfold QProg.stopAt
    split
    · split
      · trivial
      · exact key _
    · exact key _
  | qquery x put hk k ih =>
    intro i N h
    have key : ∀ i, (QProg.qquery x put hk (k.stopAt t n i)).AtMost p0 p' N := fun i => by
      unfold QProg.AtMost at h ⊢
      split at h
      · next e => rw [ite_eq_left e]; exact ⟨h.1, ih _ _ h.2⟩
      · next e => rw [ite_eq_right e]; exact ih _ _ h
    unfold QProg.stopAt
    split
    · split
      · exact mb _ _ _ _
      · exact key _
    · exact key _

end GS
end Faest
