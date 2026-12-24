import Aggregate.Proof.Relaxed
import Common.LowBits.Proof.AttemptLaw
import Common.Hops.Main
import Common.Ladder.Main
/-! Controls for relaxed forgery: a valid signature passes the relaxed verifier, the holder of a key passes it at each
hash, a long `z` is refused, an unbounded forger wins, and the bound by rules has content at real counts. -/
noncomputable section
namespace Aggregate.Relaxed.Witness
open Classical Common Common.Ladder Aggregate.Relaxed

/-- Under each fixed hash, a signature that the standard verifier accepts passes the relaxed verifier with the `w₁` that
the standard verifier recomputes. -/
theorem relaxes (H : Bytes → Out) (k : PK) (m : Bytes) (s : Sig)
    (h : Leaves id (Common.verify (M := Prog Empty fun _ => Unit) (fun x => pure (H x)) k m s)) :
    Leaves id (accepts (M := Prog Empty fun _ => Unit) (fun x => pure (H x)) k m (w1At k s (H s.ct), s.z)) := by
  have h' : size (centred s.z) < 524288 - 196 ∧
      s.ct = take 48 (H (take 64 (H (take 64 (H k.encode) ++ m)) ++ w1Encode (w1At k s (H s.ct)))) := h
  show Short k (w1At k s (H s.ct), s.z) (H (take 48 (H (take 64 (H (take 64 (H k.encode) ++ m)) ++ w1Encode (w1At k s (H s.ct))))))
  rw [← h'.2]
  exact ⟨h'.1, near_w1At k s _⟩

/-- The holder of a key with coefficients in `[-4, 4]` passes with `w₁ = 0` and `z = c s₁`, at each answer of the hash. -/
theorem holder (a : Rho × Mat) (s : Pair) (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (o : Out) :
    Short (.of a (image a.2 s)) (0, scale (sampleInBall o) (modq s.1)) o := by
  have h1 := size_scale_modq o s.1
  have h2 := size_scale_modq o s.2
  have h3 := (size_scale_modq o (low (image a.2 s))).trans (Nat.mul_le_mul_left 49 (size_low _))
  refine ⟨by simp only; omega, ?_⟩
  have e : ((fun i => (523776 * ((0 : Vec 6 (ZMod 16)) i).val : Fq)) - (a.2.app (scale (sampleInBall o) (modq s.1)) -
      scale (sampleInBall o) (scaleUp (high (image a.2 s))))) =
      scale (sampleInBall o) (modq s.2) - scale (sampleInBall o) (modq (low (image a.2 s))) := by
    have z : (fun i => (523776 * ((0 : Vec 6 (ZMod 16)) i).val : Fq)) = 0 := by funext i; simp
    rw [z, scaleUp_eq, LowBits.app_scale, Ladder.scale_sub]
    conv_lhs => rw [show scale (sampleInBall o) (image a.2 s) = _ from Ladder.scale_add _ _ _]
    abel
  show size (centred ((fun i => (523776 * ((0 : Vec 6 (ZMod 16)) i).val : Fq)) - (a.2.app (scale (sampleInBall o) (modq s.1)) -
      scale (sampleInBall o) (scaleUp (high (image a.2 s)))))) ≤ 523777
  rw [e]
  exact (Ladder.size_sub _ _).trans (by omega)

/-- The relaxed verifier refuses a long `z`. -/
theorem refuses (k : PK) (w o) : ¬ Short k (w, fun _ => 524092) o := fun h => by
  have := le_size (centred (n := 5) fun _ => (524092 : Fq)) 0
  have e : (centred (n := 5) (fun _ => (524092 : Fq)) 0).natAbs = 524092 := by decide +kernel
  have := h.1
  simp only at this
  omega

/-- A short key for a public vector, found by search. -/
def found (k : (Rho × Mat) × Vec 6 Fq) : Pair :=
  if h : ∃ s : Pair, (size s.1 ≤ 4 ∧ size s.2 ≤ 4) ∧ image k.1.2 s = k.2 then h.choose else 0
/-- A forger that finds a short key wins with certainty, on fixed functions. -/
theorem won (H : Bytes → Out) (X : Rho → Mat) (L : ℕ) : chance (World.plain H X) L (fun k =>
    let mu := take 64 (H (take 64 (H (PK.of k.1 k.2).encode) ++ []))
    pure ([], 0, scale (sampleInBall (H (take 48 (H (mu ++ w1Encode 0))))) (modq (found k).1))) = 1 := by
  have : win (World.plain H X).env.answer (do
      let a ← (World.plain H X).matrix; let s ← sample Stock.key
      let k := (a, image a.2 s)
      let mu := take 64 (H (take 64 (H (PK.of k.1 k.2).encode) ++ []))
      let o := H (take 48 (H (mu ++ w1Encode 0)))
      pure (Short (.of a (image a.2 s)) (0, scale (sampleInBall o) (modq (found k).1)) o ∧ ([] : Bytes) ∉ ([] : List Bytes))) () = 1 := by
    refine le_antisymm (win_le_one _ _ _) ?_
    refine le_trans (win_bind_pure (h := (World.plain H X).env.answer) (s := ()) (p := (World.plain H X).matrix) (P := fun _ => True) fun _ _ => trivial).ge ?_
    refine win_bind_mono _ _ _ fun a _ => ?_
    rw [win_pure, if_pos trivial, win_sample_bind, ← PMF.tsum_coe Stock.key]
    refine ENNReal.tsum_le_tsum fun s => ?_
    by_cases hs : s ∈ Stock.key.support
    · rw [win_pure, if_pos, mul_one]
      have e : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image a.1.2 s' = image a.1.2 s := ⟨s, key_short s hs, rfl⟩
      have f : found (a.1, image a.1.2 s) = e.choose := dif_pos e
      refine ⟨?_, List.not_mem_nil⟩
      have := holder a.1 e.choose e.choose_spec.1
      rw [e.choose_spec.2, ← f] at this
      exact this _
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  refine (pr_eq _ _).trans ?_
  show (∑' s : Unit, (PMF.pure ()) s * win _ _ s).toReal = 1
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, PMF.pure_apply, if_pos rfl, one_mul]
  exact (congrArg ENNReal.toReal this).trans ENNReal.toReal_one

/-- At a uniform matrix, 2^100 calls in superposition, 2^64 classical calls and 2^64 requests, the loss by rules is small. -/
theorem quantumSize {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) [∀ z, Countable (V z)] (A : Quantum.Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes)
    (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Forgery)) (c : A.Caps Sum.isLeft 1 (2 ^ 100) (2 ^ 100) (2 ^ 64))
    (hs : Sends Sum.isLeft A.shadow (2 ^ 64)) :
    let W := World.romWith ν
    let F k : W.Prog _ := Prod.fst <$> (A.shadow k).serve (simHost ν 1000 k) []
    chance W 1000 A.shadow ≤ (1 + 1 / 2 ^ 100) * (W.mlwe65 (toMlwe W F) +
      W.stmsis65 (toStmsis W F)) + 1 / 2 ^ 208 + 1 / 2 ^ 395 := by
  intro W F
  have a := byRules Z V ν (unif _) 1000 _ _ _ ((Hop.meets _ _ _ _ _).2 A _ _ _ c) hs
  have b := irregular_le
  rw [mean_ind] at b
  have p0 := le_trans ENNReal.toReal_nonneg (key_only W F)
  exact a.trans (add_le_add (Main.stockRulesSize _ p0).2 b)
end Aggregate.Relaxed.Witness
