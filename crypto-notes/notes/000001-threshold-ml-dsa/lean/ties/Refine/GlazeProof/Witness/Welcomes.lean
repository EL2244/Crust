import Refine.GlazeProof.Witness.GameMet
import Refine.GlazeProof.Witness.Exact
import Refine.GlazeProof.Proof.Exact.Honest
/-! # The game's prover runs on a table that reads a hash -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust
open Common (Bytes Seed fixed)
open _root_.Glaze.Game hiding Proof entry digit slack
open _root_.Glaze.Game.Argument _root_.Glaze.Game.Argument.Honest

attribute [local irreducible] HashTree.grow Common.each pointAt in
theorem welcomesMet : WelcomesMet := by
  intro Γ row
  obtain ⟨k1, -, -⟩ := row_small row
  have hN : Γ.ρ.N < 2 ^ 16 := by revert row; generalize Γ.ρ = ρ; revert ρ; decide
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 8192))) (n := 27) (by simp)
  choose g₀ hg using fun z : Ora₃ Γ => z.law.support_nonempty
  let g : (z : Ora₃ Γ) → z.Ans := fun | .finish .. => (0, S) | z => g₀ z
  have drawn (z : Ora₃ Γ) : g z ∈ z.law.support := by
    cases z <;> try exact hg _
    have ex : ∃ x ∈ {x : Fin 4096 × Finset (Fin 8192) | x.2.card = 27}, x ∈ (Common.unif _).support :=
      ⟨(0, S), hS, PMF.mem_support_uniformOfFintype _⟩
    rw [Ora₃.law, Common.given, dif_pos ex]
    exact (PMF.mem_support_filter_iff _).2 ⟨hS, PMF.mem_support_uniformOfFintype _⟩
  let K : Naming Γ := ⟨fun _ => [], fun b => .ofFn b.1 ++ (le 2 b.2.1 ++ le 2 b.2.2), fun l _ => l⟩
  have two {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (e : le 2 a = le 2 b) : a = b := by
    have := congrArg Rust.number e
    rwa [number_le, number_le, Nat.mod_eq_of_lt (ha.trans_eq (by norm_num)), Nat.mod_eq_of_lt (hb.trans_eq (by norm_num))] at this
  obtain ⟨H, reads⟩ := readable Γ K g drawn (fun _ => by simp [K]) (fun _ => by simp [K]) fun b b' hb hb' e => by
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    obtain ⟨e2, e3⟩ := List.append_inj e2 (by simp)
    exact Prod.ext (List.ofFn_injective e1) (Prod.ext (Fin.ext (two (b.2.1.2.trans hN) (b'.2.1.2.trans hN) e2)) (two hb hb' e3))
  obtain ⟨zero, -, x, y, solves⟩ := solves_zero Γ.ρ row Γ.Δ Γ.rules fun _ _ _ _ => .pure (fun _ => ⟨(), fun _ _ => 0, 0, 0⟩, 0)
  obtain ⟨col, fair⟩ := columns.1 x.1.κ
  let z : Sealed := ⟨col, 0, 0, 0⟩
  let b : Name Γ := (0, ⟨0, k1⟩, 0)
  obtain ⟨f, hf⟩ := (fixed g (z.commit b)).support_nonempty
  obtain ⟨π, hπ⟩ := (fixed g (z.prove f b _ (fun c => x.entries c - held z.col c) (x.witness y))).support_nonempty
  refine ⟨H, K, g, b, _, x, y, z, f, π, ⟨row, drawn, ⟨by norm_num [b], by norm_num [FullClaim.shown], fun k => ?_, fun i j => ?_⟩,
    ⟨fair, solves⟩, hf, hπ, ?_⟩, reads⟩
  · show |(0 : ℤ)| ≤ 1
    norm_num
  · simp only [FullClaim.shown, zero]; norm_num
  obtain ⟨n, u, hu, rfl⟩ := mem_prove g hπ rfl rfl rfl
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (hS ▸ by norm_num : 0 < S.card)
  rw [show 2 ^ 20 = (2 ^ 20 - 1) + 1 by norm_num, work, Common.Hop.eval_bind, eval_ora, if_pos rfl] at hu
  exact ⟨p, by rw [← hu]; exact (if_pos hp).trans_ne nofun⟩

end Refine.Glaze.Argument
