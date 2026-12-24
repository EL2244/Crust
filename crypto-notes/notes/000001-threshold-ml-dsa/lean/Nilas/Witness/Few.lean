import Nilas.Main
import Nilas.Witness.Ranked
/-! # Theorem B for lists with few repeats: the whole verifier, the quantum form, a witness and a control -/
noncomputable section
namespace Nilas.U.Few
open Common ShortLived Nilas Nilas.U Nilas.U.Dropped Classical
section General
variable {Q α β : Type} {R : Q → Type}
theorem leaves_bind (X : α → Prop) (Y : β → Prop) (p : Prog Q R α) (f : α → Prog Q R β) (h : Leaves X p)
    (e : ∀ a, X a → Leaves Y (f a)) : Leaves Y (p.bind f) := by
  induction p with
  | ret a => exact e a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lazy_zero (ν : (z : Q) → PMF (R z)) (p : Prog Q R Prop) (h : Leaves (fun x => ¬ x) p) (T) : lazy ν p T True = 0 := by
  induction p generalizing T with
  | ret a =>
    show (PMF.pure a) True = 0
    rw [PMF.pure_apply, if_neg]
    intro e; exact h (e ▸ trivial)
  | draw p k ih => simp only [lazy, PMF.bind_apply]; simp [fun b => ih b (h b) T]
  | ask x k ih =>
    simp only [lazy]
    cases T x with
    | some v => exact ih v (h v) T
    | none => simp only [PMF.bind_apply]; simp [fun b T => ih b (h b) T]
end General
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (R : ℕ)
/-- A list that is not well formed never wins. -/
theorem wins_not (a) (o : Output I) (g) (h : ¬ o.L.Ok) : Leaves (fun x => ¬ x) (wins P I a o g) :=
  leaves_bind (fun x => ¬ x) _ _ _ (leaves_bind _ _ _ _ (leaves_all _) fun _ _ hx => h hx.1.1) fun _ hok =>
    leaves_bind _ _ _ _ (leaves_all _) fun _ _ => leaves_bind _ _ _ _ (leaves_all _) fun _ _ hx => hok hx.1
/-- The drop loses and adds nothing: `gameFew` is the game of `Nilas.Bound` on the dropped adversary. -/
theorem few_exact (n) (𝒜 : Adversary P I) : chanceFew P I R n 𝒜 = chance P I n (few R 𝒜) := by
  refine le_antisymm (le_few P I R n 𝒜) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  refine lazy_mono _ _ _ _ (fun a T => lazy_mono _ _ _ _ (fun ks T => ?_) T) _
  show lazy _ (Prog.bind _ _) T True ≤ lazy _ (Prog.bind _ _) T True
  simp only [few_eq, Dropped.serve_map, Dropped.via_bind, assoc]
  refine lazy_mono _ _ _ _ (fun r T => ?_) T
  by_cases c : Few R r.1
  · simp only [Prog.via, Prog.bind, drop, if_pos c]; exact le_rfl
  · simp only [Prog.via, Prog.bind, drop, if_neg c]
    refine (lazy_zero _ _ (wins_not P I _ _ _ fun ok => ?_) T).trans_le zero_le
    have := ok.1; have := ok.2.1; simp only at *; omega
/-- At `R = 128` the two games agree. -/
theorem few128 (n) (𝒜 : Adversary P I) : chanceFew P I 128 n 𝒜 = chance P I n 𝒜 := by
  refine congrArg ENNReal.toReal (le_antisymm ?_ ?_) <;>
  refine lazy_mono _ _ _ _ (fun a T => lazy_mono _ _ _ _ (fun ks T => lazy_mono _ _ _ _ (fun r T => ?_) T) T) _ <;>
  by_cases c : Few 128 r.1
  · simp only [if_pos c]; exact le_rfl
  · simp only [if_neg c]
    show (PMF.pure False) True ≤ _
    simp [PMF.pure_apply]
  · simp only [if_pos c]; exact le_rfl
  · refine (lazy_zero _ _ (wins_not P I _ _ _ fun ok => c fun k => ?_) T).trans_le zero_le
    have := ok.2.2.1; have := ok.2.2.2.2
    have := List.count_le_length (a := k) (l := r.1.L.keys)
    omega
/-- The whole verifier, on lists with no key over R times. -/
def verifiedFew (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (Nilas.host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  if Few R r.1 then Verified.wins P I a r.1 r.2 else pure False
/-- A bound on `chanceFew` is a bound for the whole verifier on such lists. -/
theorem coversFew (n) (𝒜 : Adversary P I) :
    (lazy Point.law (verifiedFew P I R n 𝒜) (fun _ => none) True).toReal ≤ chanceFew P I R n 𝒜 := by
  rw [few_exact]
  refine le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (Nilas.covers P I n (few R 𝒜))
  refine lazy_mono _ _ _ _ (fun a T => lazy_mono _ _ _ _ (fun ks T => ?_) T) _
  show lazy _ (Prog.bind _ _) T True ≤ lazy _ (Prog.bind _ _) T True
  simp only [few_eq, Dropped.serve_map, Dropped.via_bind, assoc]
  refine lazy_mono _ _ _ _ (fun r T => ?_) T
  by_cases c : Few R r.1
  · simp only [Prog.via, Prog.bind, drop, if_pos c]; exact le_rfl
  · simp only [if_neg c]
    show (PMF.pure False) True ≤ _
    simp [PMF.pure_apply]
theorem few_forger' : few 1 (Witness.forger' P) = Witness.forger' P := by
  funext i
  rw [few_eq]
  show Prog.bind (Prog.bind _ _) _ = Prog.bind _ _
  rw [assoc]
  congr 1; funext σ
  show Prog.ret (drop _ 1 _) = Prog.ret _
  rw [drop, if_pos]
  intro k
  convert List.nodup_iff_count_le_one.1 (List.nodup_range (n := P.T)) k
  rfl
theorem chance_le_one (n) (𝒜 : Adversary P I) : chance P I n 𝒜 ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
/-- Witness: if the identity scheme binds nothing, the game at `R = 1` is won for sure on distinct keys. -/
theorem fewWon (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) : chanceFew P Witness.loose 1 1 (Witness.forger' P) = 1 := by
  rw [few_exact, few_forger']
  exact le_antisymm (chance_le_one _ _ _ _) ((Witness.winsOnDistinctKeys P h2 h128).2 ▸ Nilas.covers P _ 1 _)
/-- Control: the forger whose list repeats one key wins the game of `Nilas.Bound` for sure and `gameFew` at `R = 1` never. -/
theorem fewLost (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) :
    chance P Witness.lax 1 (Witness.forger P) = 1 ∧ chanceFew P Witness.lax 1 1 (Witness.forger P) = 0 := by
  refine ⟨le_antisymm (chance_le_one _ _ _ _) ((Witness.vouchesAreNeeded P h2 h128).2 ▸ Nilas.covers P _ 1 _), ?_⟩
  have L : ∀ i, Leaves (fun o : Output Witness.lax => ¬ Few 1 o) (Witness.forger P i) := fun i =>
    leaves_bind _ _ _ _ (leaves_all _) fun σ _ f => by
      have := f ()
      simp [Witness.claim] at this
      omega
  unfold chanceFew
  rw [lazy_zero]; · rfl
  refine leaves_bind _ _ _ _ (leaves_all _) fun a _ => leaves_bind _ _ _ _ (leaves_all _) fun ks _ => ?_
  refine leaves_bind (fun r => ¬ Few 1 r.1) _ _ _ ?_ fun r hr => by rw [if_neg hr]; exact id
  exact fun _ _ _ => L (a, List.map (·.1) (List.ofFn ks)) _ _ _
/-- `Nilas.U.BoundQuantum` for such a verifier. -/
theorem boundQuantumFew [Inhabited I.Sig] (W σ0 eS μ n qS V w qI q d h)
    (A : Quantum.Attacker ((Rho × Mat) × List I.PK) (Move P I) Move.Reply (Output I)) (f : (signer P).Fit W eS μ)
    (s : Many.Splits (signer P) W σ0) (b : Bounded I qI) (mv : Nilas.Moves P I A.shadow qS V w) (c : A.Caps Move.isOracle 1 q d h) :
    chanceFew P I R n A.shadow ≤ U.rulesSide P I V W σ0 eS μ n R qS w qI (few R A.shadow) (Rules.quantum q d h) :=
  (le_few P I R n _).trans (fewQ_shadow P I R A ▸ U.boundQuantum P I W σ0 eS μ n R qS V w qI q d h (fewQ P I R A) f s b
    (fewQ_shadow P I R A ▸ moves P I R _ mv) (fewQ_shadow P I R A ▸ ranked P I R _) (fewQ_caps P I R A q d h c))
/-- The dropped shadow is the shadow of a quantum adversary, `fewQ`, which keeps the registers, the start, the counts, the usual model and the messages. -/
theorem fewQ_keeps (A : Quantum.Attacker ((Rho × Mat) × List I.PK) (Move P I) Move.Reply (Output I)) :
    (fewQ P I R A).S = A.S ∧ (fewQ P I R A).shadow = few R A.shadow ∧
    (∀ enc q d h, A.Usual Move.isOracle enc q d h → (fewQ P I R A).Usual Move.isOracle enc q d h) ∧
    ∀ N, Sends Move.isOracle A.shadow N → Sends Move.isOracle (fewQ P I R A).shadow N :=
  ⟨rfl, fewQ_shadow P I R A, fun _ _ _ _ c => ⟨c.1, fun i => tmap_caps _ _ _ _ _ _ _ (c.2 i)⟩, fun N s i => by
    rw [fewQ_shadow]; exact Law.calls_map.2 (s i)⟩
end Nilas.U.Few
