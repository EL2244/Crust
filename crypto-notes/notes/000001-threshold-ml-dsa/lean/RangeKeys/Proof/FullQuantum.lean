import RangeKeys.Proof.FullMore
import RangeKeys.Proof.QuantumRows
/-! # The composed reductions of the full game, and its bound against quantum adversaries with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Full
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {X : Dealing G} {Q Z I' α' T : Type} {R : Q → Type} {V : Z → Type} (E : Fin G.f ↪ Party G)

/-- `toBase` as a layer whose one private oracle is uniform. -/
abbrev relay (X : Dealing G) := Solver.inward (wrap E X) IsDraw
theorem toBase_relay (𝒜 : Adversary G X) : toBase E 𝒜 = (relay E X).run 𝒜 := (Solver.inward_run (wrap E X) IsDraw 𝒜).symm
theorem relays : Compose.Relays (relay E X) Move.isHash RangeKeys.Move.isHash (fun s => s.1.shown) routine [X.Bits × Op]
    (fun _ => True) 0 1 where
  reads := wrap_reads E
  calls := Solver.inward_steps (b := true) ⟨fun _ => trivial, fun x n hx => plays_still E x n hx, fun _ _ => trivial⟩
  sends := Solver.inward_steps (b := false) ⟨fun _ => trivial, fun x n _ => (plays_calls E _ x n).mono (by
    cases x <;> first | exact Bool.toNat_le _ | exact zero_le_one), fun _ _ => trivial⟩
  uniform := by
    constructor <;> rintro ⟨_ | _ | _ | _, h⟩
    exacts [⟨inferInstanceAs (Fintype (X.Bits × Op)), inferInstanceAs (Nonempty (X.Bits × Op)), rfl⟩, h.elim, h.elim, h.elim,
      List.mem_singleton_self _, h.elim, h.elim, h.elim]
  passing u x hx := by
    cases x with
    | base y => exact .inr ⟨.inl y, rfl, hx, rfl⟩
    | draw e σ =>
      simp only [routine]
      cases (u e).filter (·.1 = σ) with
      | none => exact .inr ⟨.inr ⟨.draw e σ, trivial⟩, rfl, rfl, rfl⟩
      | some z => exact .inl ⟨z.2, rfl⟩
    | _ => cases hx
  covers y hy := ⟨.base y, hy, rfl⟩
theorem after_of [Nonempty α'] {o' : Q → Bool} {F : RangeKeys.Adversary G → I' → Prog Q R α'} {fits : T → Prop}
    {ans : T → (x : RangeKeys.Move G) → Prog (Q ⊕ Z) (Two R V) x.Reply} {k n c} (h : Solver.Prepared o' F fits ans k n c) :
    SolvesAfter E X o' F fits ans k n c := by
  obtain ⟨σ, ν, first, host, last, data, rfl, h⟩ := h
  have r := ((relays (X := X) E).comp h).reduction small_full
  rw [show 0 * k + (1 + 1) * n = 2 * n by omega] at r
  let L := (relay E X).comp ⟨σ, Z, V, ν, first, host, last⟩
  have e : (fun 𝒜 : Adversary G X => Layer.run ⟨σ, Z, V, ν, first, host, last⟩ (toBase E 𝒜)) = L.run :=
    funext fun 𝒜 => by rw [toBase_relay, composes]
  exact ⟨L.σ, L.ν, L.first, L.host, L.last, fun s => (s.1.1.shown, data s.2), e ▸ r⟩
theorem solvers : Solvers := fun _ _ E _ hG W m =>
  ⟨fun _ _ h => Solver.cuts _ (toBase_asks E h).2, fun _ i => after_of E (Solver.prepared_euf hG i),
    after_of E (Solver.prepared_msis hG m), fun τ =>
    ⟨after_of E (Solver.prepared_key hG W m τ), after_of E (Solver.prepared_sis hG W m τ)⟩⟩

theorem outer_nonneg (𝒜 : RangeKeys.Adversary G) (m : ℕ) : 0 ≤ outer 𝒜 m :=
  add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by split; exacts [le_rfl, ENNReal.toReal_nonneg])
/-- The value of `lift` at these sizes, for a value of at most `y` in the first game. -/
theorem lift_le (hN : G.N ≤ 128) (hU : G.U ≤ 2 ^ 40) (hΛ : G.Λ ≤ 2 ^ 13) {k d h c : ℕ} (hc : k + h ≤ c) {x y : ℝ}
    (hx : x ≤ y) (hy : 0 ≤ y) :
    lift G (.quantum k d h) x ≤ 1.001 * y + ((d + 1) * c * (4004 / 2 ^ 390) + 1.001 / 2 ^ 271) := by
  have hc' : k + h + 0 ≤ c := hc
  have q0 : (1 : ℝ) / q ^ 17 ≤ 1 / 2 ^ 390 := by norm_num [q]
  have g3 : (Rules.quantum k d h).hideX 1 0 (1 / q ^ 17) ^ 2 ≤ 4 * (d * c * (1 / 2 ^ 390)) :=
    (Solver.hideX_sq hc' (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum k d h).hideX 1 0 (1 / q ^ 17) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum k d h).hideE 1 0 (1 / q ^ 17) ≤ c * (1 / 2 ^ 390) :=
    (Solver.hideE_le hc' (by positivity)).trans (by gcongr)
  have c3 : (G.U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c4 : (G.N : ℝ) ≤ 128 := by exact_mod_cast hN
  have c5 : (G.Λ : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hΛ
  have g5 : ((G.U * G.N * G.Λ) ^ 2 / (2 * q ^ 17) : ℝ) ≤ 1 / 2 ^ 271 :=
    calc _ ≤ ((2 ^ 40 * 128 * 2 ^ 13) ^ 2 / (2 * q ^ 17) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [q]
  have n1 : (0 : ℝ) ≤ c := by positivity
  have dc : (0 : ℝ) ≤ d * c := by positivity
  refine (Solver.root_le (y := y + (c * (1 / 2 ^ 390) + 1 / 2 ^ 271)) (by linarith) (by positivity) g3').trans ?_
  nlinarith
theorem atRowsQuantum_of (hQ : Quantumly) : AtRowsQuantum := by
  intro G X E w hG hX r hr hU hΛ 𝒜 k d h n m c caps hA hc hd hc'
  have fit := (Rows.rowsFit r hr.1 G.L).1
  rw [← hr.signer] at fit
  have p := Solver.stock_nonneg E (toBase E 𝒜.shadow) r.widths
  have o := outer_nonneg (toBase E 𝒜.shadow) m
  have n3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have dc : (0 : ℝ) ≤ (d + 1) * c := by positivity
  have b := (hQ G X E w hG hX _ _ _ fit 𝒜 k d h n m caps hA).trans (lift_le hG.size.2 hU hΛ (c := c) (by omega)
    (Solver.bound_le hG hr hU hΛ _ hc hd hc') (by positivity))
  linarith
end RangeKeys.Full
