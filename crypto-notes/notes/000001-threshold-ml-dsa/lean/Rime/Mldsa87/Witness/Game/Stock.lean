import Rime.Mldsa87.Masked.Witness.Live.Toy
import Rime.Mldsa87.Witness.Game.Nonce
import Rime.Mldsa87.Witness.Game.Rows
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime
open Rime.Mldsa87.Live (Width Zeroed zeroed zeroStr toyF toyWorld)
open Rime.Mldsa87.MaskedForm.Live (rowToy rowToy_fit piece_rows first_gauss first_rows keyCheck_zero)
set_option maxRecDepth 100000

theorem kept_two (m : ℕ) : Strings.kept (fun _ _ => 34) m = .replicate 1088 2 := by
  simp only [Strings.kept]; decide +kernel
theorem bounded_zero : stockPiece (fun _ _ => 34) = some 0 := by
  have g (j : ℕ) (h : j < 256) : (List.replicate 1088 2).getD j 0 = 2 := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  rw [stockPiece, if_pos fun m _ => by rw [kept_two, List.length_replicate]; norm_num]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;>
    · simp only [kept_two, g _ (Nat.mod_lt _ (by norm_num))]; rfl

def Fw (ρ : Row) : Prf := fun K p c lab => if p = 7 ∧ ρ.dist = .uniform then fun _ => 34 else
  toyF ((ρ.vp1, 256), ρ.vp2, 256) (fun _ => ((32 * ρ.V, 1), ρ.V, 1)) (fun _ _ => 0) K p c lab
variable (ρ : Row) (K : Key) (lab : Dig)
theorem use_nonce_w : (Fw ρ).use K (.nonce lab) = zeroStr ((32 * ρ.V, 1), ρ.V, 1) := by funext i; simp [Prf.use, Fw, toyF]
theorem use_abort_w : (Fw ρ).use K (.abort lab) = 0 := by funext i; simp [Prf.use, Fw, toyF, Block.cut]
theorem use_coins_w : (Fw ρ).use K (.coins lab) = fun _ => 0 := by funext i b; simp [Prf.use, Fw, toyF, Block.cut]
theorem use_mask_w (m) : (Fw ρ).use K (.mask m lab) = fun _ => 0 := by funext i; simp [Prf.use, Fw, toyF]
theorem use_id_w (c) : (Fw ρ).use K (.id c lab) = (0 : Dig) := by funext i; simp [Prf.use, Fw, toyF, Block.cut]
theorem live_facts : ∀ ρ ∈ liveListed, ρ.t ≤ 5 ∧
    ρ.hidden ≤ 30000 ∧ ((32 * ρ.V, 1), ρ.V, 1) ∈ nonceWidths ∧ 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 ∧
    ∀ j : Fin 64, ρ.lnMZ.testBit j → (0 : ℤ) < (powers ρ.Z 64 192).getD j 0 := by decide +kernel
theorem listed_cases : ∀ ρ ∈ liveListed, (ρ ∈ rows.take 2 ∨ ρ.dist = .uniform) ∧ ρ ∈ rows := fun _ m => by
  rcases List.mem_append.1 m with g | s
  exacts [⟨.inl g, List.mem_of_mem_take g⟩, ⟨.inr (of_decide_eq_true (List.mem_filter.1 s).2), (List.mem_filter.1 s).1⟩]
theorem live_of_listed {ρ : Row} (m : ρ ∈ liveListed) : ρ ∈ liveRows := List.mem_flatMap.2 ⟨ρ, m, Row.self_fewer (listed_cases ρ m).2⟩
theorem live_cases : ∀ ρ ∈ liveRows, ((∃ K, { ρ with K := K } ∈ rows.take 2) ∨ ρ.dist = .uniform) ∧ ρ ∈ allowed ∧ 0 < ρ.K ∧ ρ.t ≤ 5 ∧
    ρ.hidden ≤ 30000 ∧ ((32 * ρ.V, 1), ρ.V, 1) ∈ nonceWidths ∧ 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 8 ∧
    ∀ j : Fin 64, ρ.lnMZ.testBit j → (0 : ℤ) < (powers ρ.Z 64 192).getD j 0 := fun _ m => by
  obtain ⟨ρ₀, m₀, m₁⟩ := List.mem_flatMap.1 m
  obtain ⟨K, a, b, rfl⟩ := Row.mem_fewer.1 m₁
  have c := listed_cases ρ₀ m₀
  exact ⟨c.1.imp_left fun g => ⟨ρ₀.K, g⟩, mem_allowed.2 ⟨ρ₀, c.2, K, a, b, rfl⟩, Nat.zero_lt_of_lt a, live_facts ρ₀ m₀⟩
structure Rowed (ρ : Row) : Prop where (mem : ρ ∈ liveRows) (pos : 0 < ρ.K) (five : ρ.t ≤ 5) (hidden : ρ.hidden ≤ 30000)
theorem rowed : ∀ ρ ∈ liveRows, Rowed ρ := fun ρ m => let c := live_cases ρ m; ⟨m, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1⟩
variable {ρ}
theorem Rowed.listed (h : Rowed ρ) : ρ ∈ allowed := (live_cases ρ h.mem).2.1
theorem Rowed.nonce (h : Rowed ρ) : gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (zeroStr ((32 * ρ.V, 1), ρ.V, 1)) = some 0 := by
  have z := nonce_zeroed _ (live_cases ρ h.mem).2.2.2.2.2.1
  rw [zeroStr, dif_pos z]; exact z.choose_spec
theorem Rowed.accept (h : Rowed ρ) (c : Challenge) : Mldsa87.accept ρ.Z ρ.L ρ.lnMZ c 0 0 0 = true :=
  Mldsa87.Live.accept_zero (live_cases ρ h.mem).2.2.2.2.2.2.2.2.2 _ c
attribute [local irreducible] keyCheck in
theorem Rowed.fit (h : Rowed ρ) (C : Finset (Fin ρ.n)) (i : Fin ρ.n) : (rowToy ρ C i (Fw ρ)).Fit := by
  obtain ⟨⟨K₀, g⟩ | st, hl, -, -, -, -, t1, tn, n8, -⟩ := live_cases ρ h.mem
  · have d : ρ.dist ≠ .uniform := first_gauss { ρ with K := K₀ } g
    have h₁ (K lab) : (Fw ρ).use K (.piece lab) = zeroStr ((ρ.vp1, 256), ρ.vp2, 256) := by
      rw [← Live.use_piece ((ρ.vp1, 256), ρ.vp2, 256) (fun _ => ((32 * ρ.V, 1), ρ.V, 1)) (fun _ _ => 0) K lab]
      funext j; simp only [Prf.use, Fw, d, and_false, if_false]
    exact rowToy_fit { ρ with K := K₀ } g C i (Fw ρ) h₁ fun K c lab => use_id_w ρ K lab c
  · have z := keyCheck_zero ρ.nb ρ.nom _ _ (piece_rows ρ hl).2.1
    refine ⟨fun K lab => ?_, fun K c lab => use_id_w ρ K lab c, t1, tn, n8.trans (by decide), fun _ _ => z,
      by show ρ.keeps 0 = true; simp only [Row.keeps, z, Bool.or_true]⟩
    rw [show (Fw ρ).use K (.piece lab) = fun _ _ => 34 by funext j; simp [Prf.use, Fw, st]]
    show ρ.dist.draw _ = _
    rw [st]; exact bounded_zero
end Rime.Mldsa87.MaskedForm.Witness
