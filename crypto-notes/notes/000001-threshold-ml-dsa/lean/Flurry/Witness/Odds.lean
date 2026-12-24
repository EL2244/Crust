import Flurry.Witness.Step
import Common.Basic
import Common.MLDSA
import Common.Prog
import Common.Oracle
import Common.OracleGames.Proof.Law
import Common.Laws
/-! # From plays at fixed oracles to probabilities, and the counts of a script -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function
variable {G : Setting} {N : ℕ} {α β : Type}

theorem at_reading (g : (z : Bytes ⊕ GIn G) → Low G z) (A : Mat) (W : Forgery G → Prop → Read → Mem G → Secrets G → α)
    (rho : Rho) (f : Forgery G) (s : Secrets G) : ∃ y x, ∀ P, P (W f ((size (centred f.sig.z) < 524288 - 196 ∧
      f.sig.ct = take 48 (fv g y)) ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) x, s) →
    At g P (reading (real A) A W rho f s) := ⟨_, _, fun _ h => h⟩
/-- The game at g, when E holds at the end for each input y of the verifier's last call. -/
theorem at_odds (c : Mat → Code G (Secrets G) (Low G)) (g : (z : Bytes ⊕ GIn G) → Low G z) (𝒜 : Player G (Forgery G)) (E : Forgery G → Prop → Mem G → Prop)
    (h : ∀ A p rho, At g (fun r => ∀ y, E r.1 ((size (centred r.1.sig.z) < 524288 - 196 ∧ r.1.sig.ct = take 48 (fv g y)) ∧
      r.1.r.pk = r.1.pk.encode ∧ (r.1.pk.rho = rho → r.1.pk.A = A)) r.2.1)
      ((𝒜 rho A).serve (fun x => (step (c A) rho A x).run) (.empty, ⟨(pairKey · p), 0, 0, 0⟩))) :
    At g (fun a => a) (do
      let A ← sample (unif Mat); let p ← sample (unif _)
      play (c A) A ⟨(pairKey · p), 0, 0, 0⟩ 𝒜 (reading (real A) A fun f ok _ m _ => E f ok m)) := by
  intro A p rho
  refine (at_bind _ _).2 ((at_bind _ _).2 ((h A p rho).mono fun r hr => (at_bind _ _).2 ?_))
  obtain ⟨y, x, e⟩ := at_reading g A (fun f ok _ m _ => E f ok m) rho r.1 r.2.2
  exact e _ (hr y)
theorem breaks_one {c : Mat → Code G (Secrets G) (Low G)} {𝒜 : Player G (Forgery G)} (hp : ∀ g A p rho,
    At g (fun r => Broken r.2.1) ((𝒜 rho A).serve (fun x => (step (c A) rho A x).run) (.empty, ⟨(pairKey · p), 0, 0, 0⟩))) :
    breaks c 𝒜 = 1 :=
  pr_one fun g => at_odds c g 𝒜 (fun _ _ m => Broken m) fun A p rho => (hp g A p rho).mono fun _ h _ => h
theorem same : Same := fun _ _ => rfl

/-! ## Counts -/
theorem calls_send {p : Call (small N) → Bool} (x : Call (small N)) {f : x.Value → Script N α} {n : ℕ}
    (h : (p x).toNat ≤ n) (hf : ∀ a, (f a).run.Calls p (n - (p x).toNat)) : (send x >>= f).run.Calls p n :=
  ⟨h, fun | none => trivial | some a => hf a⟩
theorem calls_player {p : Call (small N) → Bool} {s : Script N (Forgery (small N))} {n : ℕ} (h : s.run.Calls p n) :
    ((·.getD nothing) <$> s.run).Calls p n := by
  generalize s.run = q at h
  induction q generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem counts : ∀ 𝒜 ∈ [unagreed, entered, gifted], (∀ rho A, (𝒜 rho A).Calls Call.isHash 3) ∧ Sends 𝒜 12 4 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> refine ⟨fun rho A => ?_, fun rho A => ⟨?_, ?_, ?_⟩⟩ <;> refine calls_player ?_ <;>
    simp only [birth, spend, finishedLast, corruptTag, LawfulMonad.bind_assoc, LawfulMonad.pure_bind] <;>
    repeat (first | exact trivial | refine calls_send _ (by simp [Call.isHash, Call.isDraw, Call.isReveal]) fun _ => ?_)
theorem bound_small : guarded (small 640) 12 4 (.of (.counted 3) (mine (small 640) 12) 3 4 2) 0 0 < 1 / 2 ^ 200 := by
  have c (x : ℝ) (h : 0 ≤ x) : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x h
  simp only [guarded, Losses.of, Rules.counted, Gains.counted, mine, Real.toNNReal_zero, NNReal.coe_zero]
  push_cast
  rw [c _ (by norm_num), c _ (by positivity), add_zero, add_zero, Real.sq_sqrt (by positivity),
    show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 by rw [← pow_add], show (2 : ℝ) ^ 384 = 2 ^ 256 * 2 ^ 128 by rw [← pow_add]]
  norm_num
end Flurry.Wit
