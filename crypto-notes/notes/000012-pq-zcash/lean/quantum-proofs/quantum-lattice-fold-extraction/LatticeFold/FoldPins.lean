import LatticeFold.Extraction
import LatticeFold.GameLemmas
import QuantumRewinding.ClassicalProver
/-! A small protocol and its honest prover, to test the statement of the extraction theorem. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A K : Type} [Fintype A] [Fintype K]

theorem worlds_unique {E F X Lb : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype X] {V : Lb → X → Prop}
    (u : ∀ l m m', V l m → V l m' → m = m') (g : Game E F X Lb) (ψ : E) : world0 V g ψ = world1 V g ψ :=
  sum_congr rfl fun k _ => by
    rcases (univ.filter (V (g.out k).dig)).eq_empty_or_nonempty with e | ⟨m, e⟩
    · simp [keep, e]
    · have : univ.filter (V (g.out k).dig) = {m} :=
        eq_singleton_iff_unique_mem.2 ⟨e, fun m' a => u _ _ _ (mem_filter.1 a).2 (mem_filter.1 e).2⟩
      simp [keep, this]
theorem gap_zero {wK : K → ℝ} {X Lb : Type} [Fintype X] {G : K → Type} [∀ κ, NormedAddCommGroup (G κ)]
    [∀ κ, InnerProductSpace ℂ (G κ)] [∀ κ, FiniteDimensional ℂ (G κ)] {V : K → Lb → X → Prop} {g : ∀ κ, Game ℂ (G κ) X Lb}
    (u : ∀ κ l m m', V κ l m → V κ l m' → m = m') : gap wK V g 1 = 0 :=
  abs_eq_zero.2 (sum_eq_zero fun κ _ => by beta_reduce; rw [worlds_unique (u κ), sub_self, mul_zero])
theorem seq_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    ∀ {n : ℕ} (_ : 0 < n) {f : Fin n → E →ₗ[ℂ] E} (_ : ∀ j, f j = 0), seq f = 0
  | _ + 1, _, f, h => by rw [seq, h 0, mul_zero]
theorem fail_one_class (𝔯 : Run 𝕊 μ0 ε A) (k0 : 0 < 𝕊.k) (h : ∀ ω ω', 𝔯.P.cls ω = 𝔯.P.cls ω') : 𝔯.fail = 𝔯.w0 := by
  have z : ∀ j y p, 𝔯.fork j y p = 0 := fun j y p => by
    rw [fork, second, show (fun s b => 𝔯.P.cls ((b.2 (pt (Fin.last _) y)).2.2 j) ≠ 𝔯.P.cls s.2)
      = fun (_ : 𝕊.O × 𝕊.Ω) (_ : 𝔯.Bs) => False from funext₂ fun _ _ => eq_false fun k => k (h _ _),
      diag_false, zero_mul, zero_mul, mul_zero, zero_mul]
  have e : ∀ a W, 𝔯.extract a W = 0 := fun a W => by
    rw [extract, seq_zero k0 (f := fun j => 𝔯.fork j a.1 _) fun j => z _ _ _, mul_zero, zero_mul]
  rw [Run.fail, sum_eq_zero fun a _ => sum_eq_zero fun W _ => by simp [e], sub_zero]; rfl
theorem Proto.com_view (P : Proto 𝕊 μ0 ε) {u o} (h : P.opens u o) : P.Com (viewOf o) = u := by
  rw [viewOf, map_smul, h.2, smul_smul, Ring.inverse_mul_cancel _ (P.unit o h.1), one_smul]
theorem binding_core (wK : K → ℝ) (𝔯 : K → Run 𝕊 μ0 ε A)
    (hv : ∀ κ t d m m', (𝔯 κ).P.valid t d m → (𝔯 κ).P.valid t d m' → m = m') (hc : ∀ κ, Function.Injective (𝔯 κ).P.Com)
    {Ah Az CR α φ : ℝ} (a : 0 ≤ Ah) (b : 0 ≤ Az) (c : 0 ≤ CR) (d : 0 ≤ α) (e : 0 ≤ φ) : Hard wK 𝔯 Ah Az CR α φ := by
  have vw : ∀ κ T₀ T₁, (𝔯 κ).viewGame T₀ T₁ viewOf = (𝔯 κ).viewGame T₀ T₁ fun _ => () := fun κ _ _ =>
    sum_congr rfl fun l _ => Adv.congr (V := (𝔯 κ).P.opens) (g := fun _ => viewOf) (g' := fun _ _ => ()) _ (fun j _ u x y p q =>
      iff_of_true (hc κ (((𝔯 κ).P.com_view p).trans ((𝔯 κ).P.com_view q).symm)) rfl) _
  have up : ∀ x : ℝ, √x ≤ √(x + α) + φ := fun x => (Real.sqrt_le_sqrt (le_add_of_nonneg_right d)).trans (le_add_of_nonneg_right e)
  refine ⟨fun t => ?_, ?_, fun j t _ _ => ?_, ?_, ?_, ?_, ?_⟩
  · exact (gap_zero fun κ => hv κ t).trans_le a
  · exact (gap_zero fun κ => hv κ 0).trans_le a
  · exact (gap_zero fun κ => hv κ t).trans_le a
  · exact (gap_zero fun κ _ _ _ p q => hc κ (p.2.trans q.2.symm)).trans_le b
  · have : ∀ κ a m, ¬ (𝔯 κ).P.Collide a m := fun κ a m h =>
      h.elim (fun h => h.2.2 (hv κ _ _ _ _ h.2.1 h.1)) fun h => h.2.2 (hv κ _ _ _ _ h.2.1 h.1)
    simpa [mean, collide, Prog.pr, this] using c
  · simp only [viewStop, vw]; exact up _
  · simp only [viewStale, vw]; exact up _

variable (F : Type) [Field F] [Fintype F]
/-- Four rounds with empty messages and eight columns over a field. -/
abbrev toySets : Sets :=
  { r := 3, k := 8, St := Unit, Dg := Unit, Msg := Unit, Rg := F, Zm := F, Cm := F, Ym := F, Ω := F, Cl := F, O := Unit,
    Z := Unit, o0 := () }
variable {F}
/-- Every column is w, committed by the identity. With one = true all seeds form one class, and with lie = true nothing
is a witness and every challenge is bad. -/
def toyProto (w : F) (one lie : Bool) :
    Proto (toySets F) (if one then 1 else 1 / Fintype.card F) fun _ => if lie then 1 else 0 where
  valid _ _ _ := True
  ok _ := True
  ch ω := ω
  cls ω := if one then 0 else ω
  small n := by
    cases one
    · simpa using card_le_one.2 fun a p b q => (mem_filter.1 p).2.trans (mem_filter.1 q).2.symm
    · simpa using card_le_univ _
  Com := LinearMap.id
  U _ _ := w
  U0 _ := 0
  Y _ _ := 0
  Y0 _ := 0
  Ev _ _ _ := 0
  Vis _ _ _ := True
  Vl _ _ := True
  Op o := IsUnit o.2
  unit _ h := h
  forks _ _ ω j ω' _ _ h _ _ := isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun e => h (by rw [e]))
  Wit _ _ W := lie = false ∧ ∀ i, W i = w
  Bad _ _ _ _ _ := if lie then univ else ∅
  past _ _ _ _ _ _ _ _ _ := rfl
  sparse _ _ _ _ _ _ := by cases lie <;> simp
  lucky _ _ _ W h _ k := by
    cases lie
    · exact (h ⟨rfl, fun i => (k i).1⟩).elim
    · exact ⟨(0 : Fin 3), mem_univ _⟩
/-- One query, at the last point. -/
def toyQuery : Strategy (toySets F).Pt (toySets F).Val :=
  ⟨1, ((), (), 0), fun _ _ => pt (𝕊 := toySets F) (Fin.last _) ((), fun _ => ()), fun _ _ _ _ => rfl⟩
/-- The honest prover: it answers with Σ c_i w. -/
def toyRun (w : F) (one lie : Bool) (τ0 β0 τ1 β1 : ℝ) :
    Run (toySets F) (if one then 1 else 1 / Fintype.card F) (fun _ => if lie then 1 else 0) (Fin 1 → (toySets F).Val) :=
  ⟨toyProto w one lie, toyQuery.adv, fun a => (((), fun _ => ()), fun _ => (), ∑ i, (a 0).2.2 i * w), fun _ => True,
    τ0, β0, τ1, β1⟩
theorem toy_w0 (w : F) (one lie : Bool) (τ0 β0 τ1 β1 : ℝ) : (toyRun w one lie τ0 β0 τ1 β1).w0 = 1 := by
  refine (congrArg (‖·‖ ^ 2) (pj_fix_iff.2 fun b ne => ?_)).trans (QuantumRewinding.Adv.φ_norm _)
  have := Strategy.answers (toyQuery (F := F)) ne (i := 0) Nat.one_pos
  refine ⟨⟨fun _ => trivial, rfl, fun _ => trivial, trivial, trivial, ?_, by simp [toyRun, toyProto]⟩, trivial⟩
  show ∑ i, (b.1 0).2.2 i * w = 0 + ∑ i, (b.2 _).2.2 i • w
  rw [zero_add, show b.1 0 = b.2 _ from this]; rfl
theorem toy_hard (w : F) (one lie : Bool) {𝔯 : K → Run (toySets F) _ _ A} (h : ∀ κ, (𝔯 κ).P = toyProto w one lie) (wK : K → ℝ)
    {Ah Az CR α φ : ℝ} (a : 0 ≤ Ah) (b : 0 ≤ Az) (c : 0 ≤ CR) (d : 0 ≤ α) (e : 0 ≤ φ) : Hard wK 𝔯 Ah Az CR α φ :=
  binding_core wK 𝔯 (fun _ _ _ _ _ _ _ => rfl) (fun κ => by rw [h]; exact Function.injective_id) a b c d e
theorem toy_lie (w : F) (one : Bool) (τ0 β0 τ1 β1 : ℝ) : (toyRun w one true τ0 β0 τ1 β1).fail = 1 := by
  rw [Run.fail, sum_eq_zero fun a _ => sum_eq_zero fun W _ => if_neg fun h => Bool.noConfusion h.1, sub_zero]
  exact toy_w0 ..
theorem toy_one (w : F) (lie : Bool) (τ0 β0 τ1 β1 : ℝ) : (toyRun w true lie τ0 β0 τ1 β1).fail = 1 :=
  (fail_one_class _ (by norm_num) fun _ _ => rfl).trans (toy_w0 ..)
end LatticeFold
