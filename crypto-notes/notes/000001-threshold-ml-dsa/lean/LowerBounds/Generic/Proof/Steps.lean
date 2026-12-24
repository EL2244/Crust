import LowerBounds.Generic.Proof.Hybrids
import LowerBounds.Generic.Proof.Shamir
/-! # The exact steps: Shamir's secrecy, and the reordering that makes the CPA and PRF games appear -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
open scoped BigOperators

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

omit [Fintype K] [Nonempty K] in
theorem simPartial_restrict (C : Finset (Fin ρ.N)) (sh : Fin ρ.N → Fin E.n → ZMod E.P) (pk : S.Γ.PK) (pub : E.Pub)
    (ct : E.Ct) (mu : Bytes) (b : Fin ρ.m → Bool) (i : Fin ρ.N) :
    simPartial ρ E C (restrictC ρ C sh) pk pub ct mu b i = simPartial ρ E C sh pk pub ct mu b i := by
  unfold simPartial
  refine congrArg _ (funext fun ev => congrArg _ (funext fun ν => ?_))
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [restrictC, if_pos hj]

omit [Fintype K] [Nonempty K] in
/-- The simulated run reads the shares of the corrupt parties alone. -/
theorem coreRun_restrict (B : Forger ρ E) (k : S.Γ.PK × S.Γ.SK) (key : K) (pub : E.Pub)
    (ct : E.Ct) (sh : Fin ρ.N → Fin E.n → ZMod E.P) :
    coreRun ρ E B k key pub ct (restrictC ρ B.corrupt sh) = coreRun ρ E B k key pub ct sh := by
  have h1 : (fun j => if j ∈ B.corrupt then some (restrictC ρ B.corrupt sh j) else none) =
      fun j => if j ∈ B.corrupt then some (sh j) else none := by
    funext j; split_ifs with h <;> simp [restrictC, h]
  have h2 : simAnswer ρ E B.corrupt k.1 pub ct (restrictC ρ B.corrupt sh) =
      simAnswer ρ E B.corrupt k.1 pub ct sh := by
    funext x st
    obtain ⟨i, msg⟩ := x
    simp only [simAnswer, simPartial_restrict]
  simp only [coreRun, simulationWith, h1, h2]

/-- The common shape of the middle games: the plaintext that is encrypted, and the distribution of the shares. -/
def shape (B : Forger ρ E) (x : S.Γ.SK → K → S.Γ.SK × K)
    (shares : (Fin E.n → ZMod E.P) → PMF (Fin ρ.N → Fin E.n → ZMod E.P)) :
    PMF Prop :=
  (law S.Γ.keygen).bind fun k => (PMF.uniformOfFintype K).bind fun key => E.keygen.bind fun pd =>
    (E.enc pd.1 (x k.2 key)).bind fun ct => (shares pd.2).bind fun sh => law (coreRun ρ E B k key pd.1 ct sh)

theorem law_hyb1 (B : Forger ρ E) : law (hyb1 ρ E B) = shape ρ E B (fun sk key => (sk, key)) (deal ρ E.n E.P) := by
  simp only [hyb1, shape, law_bind, law_sample]

theorem shape_deal (B : Forger ρ E) (x : S.Γ.SK → K → S.Γ.SK × K) (hP : E.P.Prime)
    (hC : B.corrupt.card + 1 = ρ.T) (hN : ρ.N < E.P) :
    shape ρ E B x (deal ρ E.n E.P) = shape ρ E B x fun _ => PMF.uniformOfFintype _ := by
  have : Fact E.P.Prime := ⟨hP⟩
  unfold shape
  refine congrArg _ (funext fun k => congrArg _ (funext fun key => congrArg _ (funext fun pd =>
    congrArg _ (funext fun ct => ?_))))
  have h : ∀ sh, law (coreRun ρ E B k key pd.1 ct sh) = law (coreRun ρ E B k key pd.1 ct (restrictC ρ B.corrupt sh)) :=
    fun sh => congrArg LowerBounds.Exact.law (coreRun_restrict ρ E B k key pd.1 ct sh).symm
  calc (deal ρ E.n E.P pd.2).bind (fun sh => law (coreRun ρ E B k key pd.1 ct sh))
      = (deal ρ E.n E.P pd.2).bind ((fun sh => law (coreRun ρ E B k key pd.1 ct sh)) ∘ restrictC ρ B.corrupt) :=
        congrArg _ (funext h)
    _ = ((deal ρ E.n E.P pd.2).map (restrictC ρ B.corrupt)).bind fun sh => law (coreRun ρ E B k key pd.1 ct sh) :=
        (PMF.bind_map _ _ _).symm
    _ = ((PMF.uniformOfFintype _).map (restrictC ρ B.corrupt)).bind fun sh => law (coreRun ρ E B k key pd.1 ct sh) := by
        rw [deal_restrict ρ B.corrupt hC hN pd.2]
    _ = (PMF.uniformOfFintype _).bind ((fun sh => law (coreRun ρ E B k key pd.1 ct sh)) ∘ restrictC ρ B.corrupt) :=
        PMF.bind_map _ _ _
    _ = (PMF.uniformOfFintype _).bind (fun sh => law (coreRun ρ E B k key pd.1 ct sh)) := congrArg _ (funext h).symm

theorem law_cpa (B : Forger ρ E) (b : Bool) : law (E.cpaGame (toCpaA ρ E) (toCpaD ρ E B) b) =
    shape ρ E B (fun sk key => if b then (sk, key) else ρ.blank) fun _ => PMF.uniformOfFintype _ := by
  simp only [FHE.cpaGame, toCpaA, toCpaD, shape, coreRun, law_bind, law_sample, law_pure, prog_bind_assoc,
    prog_pure_bind]
  rw [PMF.bind_comm E.keygen]
  refine congrArg _ (funext fun k => ?_)
  rw [PMF.bind_comm E.keygen]

theorem via_empty' {α : Type} (p : Game α) (g : (x : Empty) → Game Unit) : p.via g = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k _ => exact x.elim

/-- The real world of the PRF game has the shape of the CPA game on the blank. -/
theorem prf_split (B : Forger ρ E) : prf Env.closed (fun k x => pure (ρ.prf k x)) (toPrf ρ E B) =
    (shape ρ E B (fun _ _ => ρ.blank) (fun _ => PMF.uniformOfFintype _) True).toReal -
      Env.closed.Pr (aside (fun _ => unif S.Coins) (toPrf ρ E B)) := by
  unfold prf
  congr 1
  show (LowerBounds.Exact.law _ True).toReal = _
  congr 2
  simp only [toPrf, simulation, Common.via_bind, Common.via_pure, Common.via_sample, Common.via_call,
    Common.via_via, via_empty', prog_pure_bind, prog_bind_assoc]
  simp only [shape, coreRun, law_bind, law_sample, law_pure]
  rw [PMF.bind_comm (unif K)]

end LowerBounds.Generic
