import Sylvanite.Spec.Final.Quantum
import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
import Sylvanite.Spec.Lemmas.Eqns.Spec.Quantum
/-!
Checks on the definition of quantum adversaries: classical adversaries are quantum adversaries,
unitaries and measurements are instruments, and the standard oracle on strings is a query.
-/
open ENNReal Matrix
namespace Sylvanite.Quantum
open Final Final.Model

section Instruments
variable {W : Type} [Fintype W] [DecidableEq W]

/-- A unitary. -/
def Instr.unitary (U : Matrix.unitaryGroup W ℂ) : Instr W where
  n := 1
  K _ := U
  sum := by simpa [star_eq_conjTranspose] using U.2.1

/-- A projective measurement. -/
def Instr.projective {n : ℕ} (P : Fin n → Matrix W W ℂ) (herm : ∀ i, (P i)ᴴ = P i)
    (idem : ∀ i, P i * P i = P i) (sum : ∑ i, P i = 1) : Instr W where
  n := n
  K := P
  sum := by simp only [herm, idem, sum]

/-- The measurement of the function `f` of the basis state. -/
def Instr.readOff {n : ℕ} (f : W → Fin n) : Instr W :=
  .projective (fun i => diagonal fun w => if f w = i then 1 else 0)
    (fun i => by rw [diagonal_conjTranspose]; congr 1; funext w; by_cases h : f w = i <;> simp [h])
    (fun i => by rw [diagonal_mul_diagonal]; congr 1; funext w; by_cases h : f w = i <;> simp [h])
    (by ext a b; by_cases h : a = b <;> simp [Matrix.sum_apply, one_apply, h])

theorem Instr.born_fst (I : Instr W) (ψ : Ket W) (i : Fin I.n) :
    (I.born ψ).map Prod.fst i = ENNReal.ofReal (∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2) := by
  rw [born, PMF.map_comp]
  exact congrFun (congrArg _ (PMF.map_id _)) i

/-- The outcomes of an instrument have total probability one. The content is `Instr.sum_sq`,
which `Instr.born` needs to be a `PMF`. -/
theorem Instr.born_sum (I : Instr W) (ψ : Ket W) : ∑ i, (I.born ψ).map Prod.fst i = 1 := by
  rw [← PMF.tsum_coe ((I.born ψ).map Prod.fst), tsum_fintype]

omit [DecidableEq W] in
theorem normalize_self (φ ψ : Ket W) : normalize φ.1 ψ = φ := by
  apply Subtype.ext
  simp [normalize, φ.2]

/-- An outcome whose operator keeps the length of the state is certain. -/
theorem Instr.born_of_unit (I : Instr W) (ψ φ : Ket W) (i : Fin I.n) (h : I.K i *ᵥ ψ.1 = φ.1) :
    I.born ψ = PMF.pure (i, φ) := by
  have key : ∀ p : PMF (Fin I.n), p i = 1 → p = PMF.pure i := fun p hp => by
    have := (p.apply_eq_one_iff i).1 hp
    ext j
    by_cases e : j = i
    · simp [e, hp]
    · rw [PMF.pure_apply_of_ne _ _ e, PMF.apply_eq_zero_iff, this]; exact e
  rw [born, key (PMF.ofFintype _ _) (by simp [h, φ.2]), PMF.pure_map, h, normalize_self]

/-- A unitary acts with certainty. -/
theorem Instr.born_unitary (U : Matrix.unitaryGroup W ℂ) (ψ : Ket W) :
    ∃ φ : Ket W, φ.1 = U.1 *ᵥ ψ.1 ∧ (unitary U).born ψ = PMF.pure ((0 : Fin 1), φ) := by
  have := (unitary U).sum_sq ψ.1
  rw [ψ.2] at this
  exact ⟨⟨U.1 *ᵥ ψ.1, (Fin.sum_univ_one _).symm.trans this⟩, rfl, born_of_unit _ _ _ _ rfl⟩

/-- The Born rule for a measurement in the basis. -/
theorem Instr.born_basis {n : ℕ} (f : W → Fin n) (ψ : Ket W) (i : Fin n) :
    ((readOff f).born ψ).map Prod.fst i =
      ENNReal.ofReal (∑ w with f w = i, ‖ψ.1 w‖ ^ 2) := by
  refine (born_fst (readOff f) ψ i).trans ?_
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : f w = i <;> simp [readOff, projective, mulVec_diagonal, h]

end Instruments

/-! ### The standard oracle on strings -/

/-- The strings of at most `n` bytes. -/
noncomputable def upTo (n : ℕ) : Finset Bytes := (List.finite_length_le Byte n).toFinset

theorem mem_upTo {n : ℕ} {x : Bytes} : x ∈ upTo n ↔ x.length ≤ n := by simp [upTo]

/-- Bitwise addition of a block. -/
def xorBlock (r : Block) : Equiv.Perm Block :=
  Function.Involutive.toPerm (fun y i => y i ^^^ r i) fun y => by
    funext i; simp

open Classical in
/-- An input register for strings of at most `n` bytes, a workspace and an output register. -/
noncomputable def stdReg (n : ℕ) (Z : Type) [Fintype Z] (ψ : Ket ((upTo n × Z) × Block)) :
    Reg Bytes := { W := (upTo n × Z) × Block, D := upTo n, init := ψ }

/-- The query of Boneh et al. -/
noncomputable def xorQuery (n : ℕ) (Z : Type) [Fintype Z] (ψ) :
    Query (fun _ : Bytes => Block) (stdReg n Z ψ) :=
  .std _ (Equiv.refl _) (fun x => some x.1) fun _ => xorBlock

/-- `|x, z, y⟩ ↦ |x, z, y ⊕ H x⟩`. -/
theorem xorQuery_apply (n : ℕ) (Z : Type) [Fintype Z] (ψ) (H : Bytes → Block) (x : upTo n) (z : Z)
    (y : Block) : (xorQuery n Z ψ).σ H ((x, z), y) = ((x, z), fun i => y i ^^^ H x i) := rfl

/-! ### Classical adversaries -/

variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  (M : Reg Q) {α G σ : Type} {RG : G → Type}

/-- Every game in the quantum model has total probability one, since it is a `PMF`. -/
theorem qrom_mass (c : (qrom R M).Prog α) : ∑' a, (qrom R M).run c a = 1 := PMF.tsum_coe _

/-- The model `qrom` runs the meaning of a quantum program on the random oracle. -/
theorem qrom_run_den (c : (qrom R M).Prog α) :
    (qrom R M).run c = out (unif R) (den (M := M) Comp.ask c) [] := by
  have : (qrom R M).step = Comp.compose (step (M := M) Comp.ask) (ro (unif R)) := by
    funext x s
    rcases x with e | q
    · rfl
    · simp [qrom, Model.extend, rom, Comp.compose, step, PMF.map_comp, Function.comp_def]
  have e : (qrom R M).init = PMF.pure (M.init, []) := PMF.pure_map _ _
  rw [Model.run, this, e]
  refine (PMF.pure_bind _ _).trans ((congrArg _ (Comp.run_compose _ _ _ _ _)).trans ?_)
  simp only [out, den, Comp.run_map, PMF.map_comp]
  exact PMF.map_comp _ _ _

/-- A classical game as a quantum one. -/
noncomputable def ofRom (c : (rom Q R).Prog α) : (qrom R M).Prog α :=
  c.subst fun
    | .inl e => e.elim
    | .inr q => Comp.ask (Q := (qrom R M).E ⊕ Q) (R := SumR (qrom R M).RE R) (.inr q)

/-- A classical adversary as a quantum one. -/
noncomputable def ofRomAdv (A : (rom Q R).Adv G RG α) : (qrom R M).Adv G RG α :=
  A.subst fun
    | .inl (.inl e) => e.elim
    | .inl (.inr q) => alone (hon (Comp.ask q))
    | .inr g => call g

theorem run_ofRom (c : (rom Q R).Prog α) : (qrom R M).run (ofRom M c) = (rom Q R).run c := by
  simp only [Model.run, ofRom, Comp.run_subst]
  have := Comp.run_map_state' (h := fun q t => Comp.run (qrom R M).step
      ((fun | .inl e => e.elim
            | .inr q => Comp.ask (Q := (qrom R M).E ⊕ Q) (R := SumR (qrom R M).RE R) (.inr q) :
        ∀ q : (rom Q R).E ⊕ Q, (qrom R M).Prog (SumR (rom Q R).RE R q)) q) t)
    (h' := (rom Q R).step) Prod.snd (fun q s => by
      rcases q with e | q
      · exact e.elim
      · refine (congrArg _ (Comp.run_ask _ _ _)).trans ((PMF.map_comp _ _ _).trans ?_)
        exact PMF.map_id _) c (M.init, [])
  have h2 := congrArg (PMF.map Prod.fst) this
  simp only [PMF.map_comp, Function.comp_def] at h2
  simpa [qrom, Model.extend, rom, PMF.pure_map] using h2

theorem serve_ofRomAdv (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : (rom Q R).Adv G RG α) (s : σ) :
    serve h (ofRomAdv M A) s = ofRom M (serve h A s) := by
  simp only [serve, ofRomAdv, ofRom, Comp.sim_subst, Comp.subst_sim]
  congr 1
  funext q s
  rcases q with (e | q) | g
  · exact e.elim
  · rfl
  · simp [call, hon, Comp.subst_subst]

/-- A classical adversary does as well in the quantum model, at the same cost. -/
theorem classical_embeds (A : (rom Q R).Adv G RG α) :
    (∀ (h : ∀ q, σ → Comp Q R (RG q × σ)) s,
      (qrom R M).run (serve h (ofRomAdv M A) s) = (rom Q R).run (serve h A s)) ∧
    (∀ n, Hashes A n → Hashes (ofRomAdv M A) n) ∧
    ∀ w n, Calls A w n → Calls (ofRomAdv M A) w n := by
  refine ⟨fun h s => by rw [serve_ofRomAdv, run_ofRom], fun n hA => ?_, fun w n hA => ?_⟩ <;>
  · refine Comp.Cost.subst (fun q => ?_) hA
    rcases q with (e | q) | g
    · exact e.elim
    · exact Comp.Cost.ask _
    · exact Comp.Cost.ask _

end Sylvanite.Quantum
