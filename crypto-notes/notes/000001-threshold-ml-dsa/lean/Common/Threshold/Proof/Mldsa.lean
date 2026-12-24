import Common.Threshold.Statement.Mldsa
import Common.Threshold.Proof.Gather
import Common.Tools.Verify
/-! # ML-DSA-65 is correct, and never signs for certain -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Common
open scoped ENNReal

/-- At a fixed oracle, a hash that calls the oracle is the hash that the oracle computes. -/
theorem attempt_call (g : Bytes → Out) (ω : ℕ) (A : Mat) (s : Pair) (mu : Bytes) :
    fixed g (Stock.attempt (call (R := fun _ : Bytes => Out)) ω A s mu) =
      fixed g (Stock.attempt (fun x => (pure (g x) : Prog Bytes (fun _ => Out) Out)) ω A s mu) := rfl
theorem verify_call (g : Bytes → Out) (k : PK) (msg : Bytes) (σ : Sig) :
    fixed g (verify (call (R := fun _ : Bytes => Out)) k msg σ) =
      fixed g (verify (fun x => (pure (g x) : Prog Bytes (fun _ => Out) Out)) k msg σ) := rfl
theorem digest_call (g : Bytes → Out) (k : PK) (msg : Bytes) :
    fixed g (digest (call (R := fun _ : Bytes => Out)) k msg) = PMF.pure (take 64 (g (take 64 (g k.encode) ++ msg))) := rfl

/-- A value of the bounded loop is a value of one of its passes. -/
theorem firstSome_some {Q : Type} {R : Q → Type} {α : Type} (g : (x : Q) → R x) (p : Prog Q R (Option α)) (a : α) :
    ∀ L, some a ∈ (fixed g (firstSome p L)).support → some a ∈ (fixed g p).support
  | 0, h => by simp [firstSome] at h
  | L + 1, h => by
    rw [firstSome, mem_support_fixed_bind] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => exact firstSome_some g p a L h
    | some b =>
      simp only [Option.elim, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
      rwa [h]

theorem pk_of_shown (full : Bool) (a : Rho × Mat) (t : Vec 6 Fq) : PK.of a (shown full t) = PK.of a t := by
  cases full
  · simp only [PK.of, shown, Bool.false_eq_true, if_false, high_scaleUp]
  · simp only [PK.of, shown, if_true]

/-- **ML-DSA-65 is correct.** At each fixed oracle, each signature that the signer gives under a generated key passes the
verifier. -/
theorem mldsa_correct (full : Bool) (L : ℕ) (g : Bytes → Out) (m : Bytes) (a : Rho × Mat) (s : Pair)
    (hs : s ∈ Stock.key.support) (σ : Sig)
    (hσ : some σ ∈ (fixed g (Stock.sign (call (R := fun _ : Bytes => Out)) 55 L a s m)).support) :
    fixed g (accepts (call (R := fun _ : Bytes => Out)) 55 (PK.of a (shown full (image a.2 s))) m σ) = PMF.pure True := by
  change some σ ∈ (fixed g (digest (call (R := fun _ : Bytes => Out)) (.of a (image a.2 s)) m >>= fun mu =>
    firstSome (Stock.attempt (call (R := fun _ : Bytes => Out)) 55 a.2 s mu) L)).support at hσ
  rw [mem_support_fixed_bind, digest_call, PMF.support_pure] at hσ
  obtain ⟨mu, hmu, hσ⟩ := hσ
  rw [Set.mem_singleton_iff] at hmu
  subst hmu
  have h1 := firstSome_some g _ σ L hσ
  rw [attempt_call] at h1
  obtain ⟨c1, c4, c5⟩ := Stock.attempt_passes g g 55 a (Stock.key_short hs).2 _ h1
  rw [pk_of_shown]
  unfold accepts
  rw [fixed_bind, verify_call, verify_fixed]
  simp only [Pg.pure_eq, fixed_ret, PMF.pure_bind]
  congr 1
  simp only [eq_iff_iff, iff_true]
  exact ⟨⟨c1, c5⟩, c4⟩

theorem map_not_true_false (μ : PMF Prop) : (μ.map Not) True = μ False := by
  rw [PMF.map, PMF.bind_apply]
  change mean _ (fun a => PMF.pure (¬ a) True) = _
  rw [← mean_not]
  exact mean_congr _ fun a _ => pure_prop_true _

section NeverSigns
variable {Q : Type} {R : Q → Type} (g : (x : Q) → R x)

theorem none_firstSome' {α : Type} (p : Prog Q R (Option α)) (h : none ∈ (fixed g p).support) :
    ∀ n, none ∈ (fixed g (firstSome p n)).support
  | 0 => by simp [firstSome, pure]
  | n + 1 => by
    rw [firstSome, mem_support_fixed_bind]
    exact ⟨none, h, none_firstSome' p h n⟩

theorem scale_zero' (c : Fin 256 → ℤ) : scale c (modq (0 : Vec 5 ℤ)) = 0 := by
  funext i; simp [scale, ringMul, modq]

theorem attempt_none (hash : Bytes → Prog Q R Out) (ω : ℕ) (A : Mat) (s2 : Vec 6 ℤ) (mu : Bytes) :
    none ∈ (fixed g (Stock.attempt hash ω A (0, s2) mu)).support := by
  unfold Stock.attempt
  rw [mem_support_fixed_bind]
  refine ⟨fun _ => 524288, ?_, ?_⟩
  · simp only [sample, fixed, boxInt, PMF.bind_pure]
    show _ ∈ (PMF.map _ _).support
    rw [PMF.support_map]
    refine ⟨fun _ => ⟨1048575, by norm_num⟩, by simp, ?_⟩
    funext i; norm_num
  · simp only []
    rw [mem_support_fixed_bind]
    obtain ⟨⟨ct, c⟩, h⟩ := (fixed g (challengeOf hash mu (highBits (A.app (modq fun _ => (524288 : ℤ)))))).support_nonempty
    refine ⟨(ct, c), h, ?_⟩
    have hz : ¬ size (centred ((modq fun _ => (524288 : ℤ)) + scale c (modq (0 : Vec 5 ℤ)))) < 524288 - 196 := by
      rw [scale_zero', add_zero, not_lt]
      refine le_trans ?_ (Finset.le_sup (f := fun i => ((centred (modq (n := 5) fun _ => (524288 : ℤ))) i).natAbs) (mem_univ ⟨0, by norm_num⟩))
      have : ((524288 : ℤ) : Fq).valMinAbs = 524288 := by
        rw [ZMod.valMinAbs_spec]; constructor <;> norm_num
      simp only [centred, modq, this]; norm_num
    simp only [pure, fixed, PMF.support_pure, Set.mem_singleton_iff]
    rw [if_neg fun h => hz h.1]

theorem mldsa_zero_key : ∃ s2, ((0 : Vec 5 ℤ), s2) ∈ Stock.key.support := by
  obtain ⟨s2, h2⟩ := (boxInt 6 (-4) 8).support_nonempty
  refine ⟨s2, ?_⟩
  unfold Stock.key
  simp only [bind, pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
  refine ⟨0, ?_, s2, h2, rfl⟩
  show _ ∈ (PMF.map _ _).support
  rw [PMF.support_map]
  refine ⟨fun _ => ⟨4, by norm_num⟩, by simp, ?_⟩
  funext i; norm_num

/-- **A control.** ML-DSA-65 never meets the premise `Signs`, since its signer gives up with positive chance: in each world, at each fixed oracle, for each bound L on the loop. -/
theorem mldsa_never_signs (W : World) (g : (x : W.Q) → W.R x) (full : Bool) (L ω : ℕ) :
    ¬ Signs (W.mldsa full Stock.key L ω) g := by
  intro h
  have h := (PMF.apply_eq_one_iff _ _).1 (h [])
  have : False ∈ (fixed g ((W.mldsa full Stock.key L ω).keygen >>= fun k => (W.mldsa full Stock.key L ω).sign k.2 [] >>=
      verifyOpt (W.mldsa full Stock.key L ω) k [])).support := by
    obtain ⟨a, ha⟩ := (fixed g W.matrix).support_nonempty
    obtain ⟨s2, hs⟩ := mldsa_zero_key
    rw [mem_support_fixed_bind]
    refine ⟨((a, shown full (image a.2 (0, s2))), a, (0, s2)), ?_, ?_⟩
    · refine (mem_support_fixed_bind g (p := W.matrix)).2 ⟨a, ha, ?_⟩
      refine (mem_support_fixed_bind g (p := sample Stock.key)).2 ⟨(0, s2), by simpa [sample, fixed] using hs, ?_⟩
      exact (PMF.mem_support_pure_iff _ _).2 rfl
    · rw [mem_support_fixed_bind]
      refine ⟨none, ?_, by simp [verifyOpt, pure]⟩
      obtain ⟨mu, hmu⟩ := (fixed g (digest W.hash (.of a (image a.2 (0, s2))) [])).support_nonempty
      exact (mem_support_fixed_bind g (p := digest W.hash (.of a (image a.2 (0, s2))) [])).2
        ⟨mu, hmu, none_firstSome' g _ (attempt_none g _ _ _ _ _) L⟩
  rw [h] at this
  simp at this

end NeverSigns

theorem mldsa_never_signs_all : MldsaNeverSigns := fun W g full L ω => mldsa_never_signs W g full L ω
end Common.Threshold.Witness
