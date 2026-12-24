import LowerBounds.Trapdoor.Retrieval.Main
import LowerBounds.Trapdoor.Main
/-! # The plain list of ML-DSA-65 signatures meets the premises

Against all attackers, tests and decoders, with no error of extraction, no forgery by its two forgers, and the honest
run's own error of completeness. That error is not bounded here, and the type of its inner proofs is not finite, so the claim on sizes does not apply
to it. No witness with a short answer is built. -/
noncomputable section
namespace LowerBounds.Trapdoor.Retrieval.Witness
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {u : ℕ} (msg : Fin u → Bytes) (s0 : Γ.Sig)

def good (pks : Fin u → Γ.PK) (o : Option (Fin u → Γ.Sig)) : Prop := ∃ y, o = some y ∧ ∀ i, valid (pks i) (msg i) (y i) = 1
abbrev merge (Γ : Scheme) (msg : Fin u → Bytes) : Merge Γ u where
  msg := msg
  X := Empty
  A _ := Unit
  oracle := Env.closed
  PP := Unit
  setup _ := .ret ()
  Y := Fin u → Γ.Sig
  inner _ _ σ := PMF.pure σ
  Out := Fin u → Γ.Sig
  outer _ _ y := .ret y
  verify _ pks o := .ret (good msg pks o)
abbrev ext (j : Fin u) : Extractor (merge Γ msg) j where
  St := Unit
  start _ _ := .ret ((), ())
  answer x := x.elim
  finish _ o := .ret (o.elim s0 (· j))
def ok (pks : Fin u → Γ.PK) (p : Prog Empty (fun _ => Unit) (Option (Fin u → Γ.Sig))) : ℝ≥0∞ :=
  ex (distr p) fun o => if good msg pks o then 1 else 0
def everyone : Efficient (merge Γ msg) where
  test _ := True
  attacker _ := True
  extractor {j} E := E = ext msg s0 j
  forger B := ∃ j, B = (ext msg s0 j).quiet ∨ B = (ext msg s0 j).forger
  decoder _ _ := True

theorem accept_eq' (B : (merge Γ msg).Attacker) : (merge Γ msg).acceptE B = ex (keys Γ u) fun k => ok msg (pub k) (B (k, ())) := by
  rw [Merge.acceptE, Merge.begun, ex_bind]
  refine (ex_pure (show (merge Γ msg).oracle.σ from ()) _).trans ?_
  rw [ex_bind]
  congr 1; funext k
  rw [ex_map]
  refine (ex_pure (show Unit × (merge Γ msg).oracle.σ from ((), ())) _).trans ?_
  refine (congrFun (congrArg DFunLike.coe (distr_eq ((B (k, ())).bind _)).symm) True).trans ?_
  rw [distr_bind, bind_apply_ex, ok]
  congr 1; funext o
  change distr (.ret _) True = _
  rw [distr_ret, PMF.pure_apply]
  by_cases h : good msg (pub k) o <;> simp [h]
theorem runs_rest (j : Fin u) (sk : Γ.SK) (p : Prog Empty (fun _ => Unit) (Option (Fin u → Γ.Sig))) (l : Log Γ) :
    runs sk ((ext msg s0 j).rest p ()) l = (distr p).map fun o => (o.elim s0 (· j), l) := by
  induction p with
  | ret a => rw [distr_ret, PMF.pure_map]; exact runs_ret ..
  | draw q k ih => rw [distr_draw, PMF.map_bind]; exact (runs_draw ..).trans (congrArg _ (funext ih))
  | ask x _ _ => exact x.elim
theorem first_eq (j : Fin u) (k) : (ext msg s0 j).first k = PMF.pure (((), ()), []) := runs_ret ..
theorem le_extract (j : Fin u) (B : (merge Γ msg).Attacker) :
    (ex (keys Γ u) fun k => ok msg (pub k) (B (k, ()))) ≤ (ext msg s0 j).extractE B := by
  refine ex_mono _ fun k => ?_
  rw [first_eq, ex_pure, runs_rest, ex_map]
  refine ex_mono _ fun o => ?_
  split_ifs with h
  · obtain ⟨y, rfl, hy⟩ := h
    have := hy j
    simp only [pub] at this
    simp [Extractor.winE, this]
  · exact zero_le
variable (h0 : ∀ pk m, valid pk m s0 = 0)
include h0
theorem quiet_zero (j : Fin u) : sufE (ext msg s0 j).quiet = 0 := by
  refine le_antisymm ((ex_mono _ fun c => ?_).trans (ex_const _ 0).le) zero_le
  have : (ext msg s0 j).quiet c.1 = .draw (keys Γ u) fun _ => .ret (msg j, s0) := rfl
  rw [this, runs_draw, ex_bind]
  simp only [runs_ret, ex_pure, winF, h0]; simp [ex_const]
theorem tail_zero (j : Fin u) (sk : Γ.SK) (pk : Γ.PK) (pks) (σ : Fin u → Option Γ.Sig) (l : Log Γ)
    (h : ∀ s, allSome σ = some s → (msg j, σ j) ∈ l) :
    ex (runs sk ((ext msg s0 j).tail () pks () σ) l) (winF pk) = 0 := by
  rw [Extractor.tail, runs_draw, ex_bind, Merge.step]
  rcases e : allSome σ with _ | s
  · simp only [ex_pure]
    change ex (runs sk (.ret (msg j, s0)) l) _ = 0
    rw [runs_ret, ex_pure]; simp [winF, h0]
  · simp only [ex_map, ex_pure]
    change ex (runs sk (.ret (msg j, s j)) l) _ = 0
    have := h s e
    rw [Merge.allSome_get e j] at this
    rw [runs_ret, ex_pure]; simp [winF, this]
theorem forger_zero (j : Fin u) : sufE (ext msg s0 j).forger = 0 := by
  refine le_antisymm ((ex_mono _ fun c => ?_).trans (ex_const _ 0).le) zero_le
  rw [Extractor.runs_forger, ex_bind]
  refine (ex_mono _ fun k => ?_).trans (ex_const _ 0).le
  rw [ex_bind]
  change ex (runs c.2 (.ret ((), ())) []) _ ≤ 0
  rw [runs_ret, ex_pure, ex_bind]
  refine (ex_mono _ fun σ₀ => ?_).trans (ex_const _ 0).le
  split_ifs with ok
  · rw [ex_bind]
    exact (ex_mono _ fun s => (tail_zero msg s0 h0 j _ _ _ _ _ fun _ _ => by simp).le).trans (ex_const _ 0).le
  · refine (tail_zero msg s0 h0 j _ _ _ _ _ fun s e => absurd (fun i _ => ?_) ok).le
    rw [Merge.allSome_get e i]; rfl
theorem premises : Premises (everyone msg s0) (ext msg s0) (1 - (merge Γ msg).accept (merge Γ msg).honest) 0 0 where
  closed :=
    { honest := trivial
      tested := fun _ _ => trivial
      negate := fun _ _ => trivial
      missTest := fun _ _ _ => trivial
      quiet := fun {j} _ h => ⟨j, .inl (by rw [h])⟩
      forger := fun {j} _ h => ⟨j, .inr (by rw [h])⟩ }
  efficient _ := rfl
  complete := by simp
  extracts j B _ := by
    rw [Merge.accept_eq, accept_eq', Extractor.extract_eq, sub_zero]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_one _ fun _ => ex_le_one _ fun _ =>
      ex_le_one _ (Extractor.winE_le_one _))) (le_extract msg s0 j B)
  strong B h := by
    obtain ⟨j, rfl | rfl⟩ := h
    · rw [suf_eq, quiet_zero msg s0 h0]; simp
    · rw [suf_eq, forger_zero msg s0 h0]; simp
omit h0

/-- At ML-DSA-65 a signature with an empty commitment hash never verifies. -/
theorem empty_invalid (H : Bytes → Out) (eA : Rho → Mat) (full : Bool) (L : ℕ) (pk : (mldsa H eA full L).PK) (m : Bytes) :
    valid (Γ := mldsa H eA full L) pk m (⟨[], 0, fun _ => false⟩ : Sig) = 0 := by
  have : ∃ P : Prop, ¬ P ∧ (mldsa H eA full L).verify pk m (⟨[], 0, fun _ => false⟩ : Sig) = .ret P := by
    refine ⟨_, ?_, rfl⟩
    rintro ⟨⟨_, h⟩, _⟩
    have := congrArg List.length h
    rw [take, List.length_take, List.length_ofFn] at this
    simp at this
  obtain ⟨P, hP, e⟩ := this
  unfold valid
  rw [e, distr_ret, PMF.pure_apply]; simp [hP]
/-- The plain list at ML-DSA-65: retrieval is right as often as the honest run is accepted. -/
theorem plain (H : Bytes → Out) (eA : Rho → Mat) (full : Bool) (L : ℕ) (msg : Fin u → Bytes) (db) (j : Fin u) :
    (merge (mldsa H eA full L) msg).accept (merge (mldsa H eA full L) msg).honest ≤
      Retrieval.right (ext (Γ := mldsa H eA full L) msg (⟨[], 0, fun _ => false⟩ : Sig) j) db := by
  have := (Retrieval.retrieval u H eA full L _ _ _ _ _ _ (premises msg _ (empty_invalid H eA full L))).1 db j
  simpa using this

end LowerBounds.Trapdoor.Retrieval.Witness
