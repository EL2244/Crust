import Refine.OgiveGame.Proof.Bytes
import Refine.Ogive.Witness.Party
import Rime.Witness.Stock.Zero
import Rime.Witness.Live.SignBase
import Rime.Witness.Live.Text
/-! # At each row some bytes give a zero piece, a nonce, a noise, pads and a shift -/
noncomputable section
namespace Refine.Ogive.Play.Lives
open Classical Common Function
open Finset hiding image
open _root_.Ogive (Lanes.Tied Lanes.words Lanes.draw Lanes.string padTable shiftOf)
open Rime.Lemmas.Sampler (blk Blk ties ladder)
open Rime.Live.Sign (mem_unif)
set_option maxRecDepth 100000

theorem mem_map {α β : Type} [Fintype α] [Nonempty α] (F : α → β) (x : α) : F x ∈ (F <$> unif α).support :=
  (PMF.mem_support_map_iff ..).2 ⟨x, mem_unif _, rfl⟩
theorem on_draws (ρ : _root_.Ogive.Row) {P : Ogive.Draws → Prop}
    (h₀ : ρ.L = 0 → P (ρ.drawsOn Rime.Strings fun _ => Rime.gaussianSample (32 * ρ.V, 1) (ρ.V, 1))) (h₁ : ρ.L ≠ 0 → P (ρ.drawsOn _ ρ.gridNonce)) :
    P ρ.draws := by unfold _root_.Ogive.Row.draws; split; exacts [h₀ ‹_›, h₁ ‹_›]
theorem lanes_ones (l : ℕ) (T : Blk) (h : ∀ p < 4 * l, ¬ Lanes.Tied (4 * l) T (fun x => decide (x < Lanes.words (4 * l) T)) p) :
    (Lanes.draw T l fun _ _ => 255).isSome := by
  have s (i) (hi : i < 64) : Lanes.string (w := Lanes.words (4 * l) T) (fun _ _ => 255) i = fun x => decide (x < Lanes.words (4 * l) T) :=
    funext fun x => by
      rw [Ogive.Lanes.string, show Rime.le (fun _ : Fin 8 => (255 : Fin 256)) = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]
      split <;> simp [*]
  rw [Ogive.Lanes.draw, if_neg]; · rfl
  rintro ⟨i, hi, c⟩
  rw [s i hi, filter_false_of_mem fun p hp => h p (mem_range.1 hp)] at c
  simp at c
theorem cell_ties : ∀ V ∈ [129600000, 123000000, 222800000, 210000000], ties (fun p => decide (p < 5440)) (blk (32 * V) 1) (blk V 1) < 4 := by
  decide +kernel
theorem grid_ties : ∀ V ∈ [133300000, 126800000, 222800000, 210000000], ∀ p < 4 * 5,
    ¬ Lanes.Tied (4 * 5) (blk (32 * V) 1) (fun x => decide (x < Lanes.words (4 * 5) (blk (32 * V) 1))) p := by
  unfold Ogive.Lanes.Tied; decide +kernel
theorem grid_rounds : ∀ ρ ∈ rows, ρ.L ≠ 0 → ((model ρ).grid.round 0 0).isSome := by decide +kernel
theorem pad_ties : ∀ p < 4 * 1, ¬ Lanes.Tied (4 * 1) padTable (fun x => decide (x < Lanes.words (4 * 1) padTable)) p := by
  unfold Ogive.Lanes.Tied; decide +kernel
theorem gauss_zero : ∀ v ∈ [(13994, 571), (14689, 557)], ∃ X, Rime.gaussianSample (v.1, 256) (v.2, 256) X = some 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) <;> exact ⟨_, Rime.Live.samp_of _ _ [] [] (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
attribute [local irreducible] Rime.gaussianSample Rime.stockPiece blk Ogive.Lanes.draw Ogive.Grid.round
theorem piece_zero {ρ : Row} (h : ρ ∈ rows) : some 0 ∈ (model ρ).draws.piece.support := by
  obtain ⟨X, e⟩ : ∃ X, (model ρ).dist.draw X = some 0 := by
    have c : ∀ ρ ∈ rows, ρ.vp1 ≠ 0 → (ρ.vp1, ρ.vp2) ∈ [(13994, 571), (14689, 557)] := by decide
    by_cases z : ρ.vp1 = 0
    · exact ⟨_, by rw [model, if_pos z]; exact Rime.Live.bounded_zero⟩
    · rw [model, if_neg z]; exact gauss_zero _ (c ρ h z)
  have k := mem_map (model ρ).dist.draw X
  rw [e] at k
  exact on_draws _ (P := fun D => some 0 ∈ D.piece.support) (fun _ => k) fun _ => k
theorem nonce_some {ρ : Row} (h : ρ ∈ rows) : ∃ v ∈ (model ρ).draws.coins.support, ((model ρ).draws.nonce 0 v).isSome := by
  have c : ∀ ρ ∈ rows, ρ.V ∈ if ρ.L = 0 then [129600000, 123000000, 222800000, 210000000] else [133300000, 126800000, 222800000, 210000000] := by
    decide
  have c := c ρ h
  refine on_draws _ (P := fun D => ∃ v ∈ D.coins.support, (D.nonce 0 v).isSome) (fun z => ?_) fun z => ?_
  · rw [if_pos (show ρ.L = 0 from z)] at c
    obtain ⟨y, e⟩ := Witness.sample_ones (v₁ := (32 * ρ.V, 1)) (v₂ := (ρ.V, 1)) (cell_ties _ c)
    exact ⟨fun _ _ => 255, mem_unif (β := Rime.Strings) _, Option.isSome_iff_exists.2 ⟨y, e⟩⟩
  · rw [if_neg (show ¬ ρ.L = 0 from z)] at c
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (lanes_ones 5 (model ρ).firstTable (grid_ties _ c))
    obtain ⟨k, r⟩ := Option.isSome_iff_exists.1 (grid_rounds ρ h z)
    refine ⟨fun _ => (fun _ _ => 255, 0), mem_unif (β := Fin 1024 → (model ρ).DrawBytes) _, ?_⟩
    show ((model ρ).gridNonce 0 fun _ => (fun _ _ => 255, 0)).isSome
    refine List.findSome?_isSome_iff.2 ⟨0, List.mem_finRange _, ?_⟩
    have u (p) : Mat.app 0 (modq y) p = 0 := by simp [Mat.app, ringMul]
    have l : Rime.le (0 : Rime.B 14) = 0 := by simp [Rime.le]
    simp only [_root_.Ogive.Row.draw, e, Option.bind_eq_bind, Option.bind_some, u, _root_.Ogive.Row.roundAt, Pi.zero_apply, l,
      ZMod.val_zero, r, Option.map_some, _root_.RimeCapped.every, Option.isSome_some, implies_true, if_true]
    rfl
theorem noise_some (ρ : _root_.Ogive.Row) : ∃ v ∈ ρ.draws.noise.support, v.isSome := by
  have e : (uncurry _root_.Ogive.noise (fun _ _ => 255, 0)).isSome := by
    rw [uncurry, _root_.Ogive.noise, Option.isSome_map]
    exact lanes_ones 1 padTable pad_ties
  exact on_draws _ (P := fun D => ∃ v ∈ D.noise.support, v.isSome) (fun _ => ⟨_, mem_map _ _, e⟩) fun _ => ⟨_, mem_map _ _, e⟩
theorem enough {ρ : Row} (h : ρ ∈ rows) : false ∈ (model ρ).draws.noPad.support ∧ false ∈ (model ρ).draws.noShift.support := by
  have s : (shiftOf 0).isNone = false := by decide +kernel
  obtain ⟨v, hv, e⟩ : ∃ v ∈ (model ρ).padLaw.support, v.isNone = false := by
    unfold _root_.Ogive.Row.padLaw
    split; · exact ⟨_, mem_map _ 0, rfl⟩
    split; · exact ⟨_, mem_map _ 0, rfl⟩
    refine ⟨_, mem_map _ (0, 0), ?_⟩
    have c : ∀ ρ ∈ rows, ρ.L ≠ 0 → 0 < 256 / ρ.L * ρ.L := by decide
    have k : (List.ofFn (0 : Rime.B 1100)).filter (·.val < 256 / (model ρ).L * (model ρ).L) = List.replicate 1100 0 := by
      rw [show (0 : Rime.B 1100) = fun _ => 0 from rfl, List.ofFn_const]
      exact List.filter_replicate_of_pos (decide_eq_true (c ρ h ‹_›))
    simp only [_root_.Ogive.Row.digitPad, k, List.length_replicate]
    rfl
  have p : false ∈ (Option.isNone <$> (model ρ).padLaw).support := (PMF.mem_support_map_iff ..).2 ⟨v, hv, e⟩
  exact on_draws _ (P := fun D => false ∈ D.noPad.support ∧ false ∈ D.noShift.support) (fun _ => ⟨p, s ▸ mem_map _ 0⟩) fun _ => ⟨p, s ▸ mem_map _ 0⟩
theorem passes_zero {ρ : Row} (h : ρ ∈ rows) : (model ρ).Passes 0 := by
  have c : ∀ ρ ∈ rows, (1183 : ℤ) ^ 2 ≤ ρ.V := by decide
  have z : ∀ {n} (l : Fin n), Common.part (0 : Vec n ℤ) l = 0 := fun _ => rfl
  simp only [_root_.Ogive.Row.Passes, Prod.fst_zero, Prod.snd_zero, z, Rime.times, Pi.zero_apply, neg_zero, ite_self, zero_mul,
    sum_const_zero, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have := sub_nonneg.2 (c ρ h)
  exact ⟨by show 0 ≤ 288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2); positivity, sq_nonneg _⟩
theorem checked_zero {ρ : Row} (h : ρ ∈ rows) (z : ρ.n = 0) : (model ρ).Checked 0 := by
  have c : ∀ ρ ∈ rows, ρ.n = 0 → ρ.off + ρ.tilt + 1176 ≤ 0 := by decide
  unfold _root_.Ogive.Row.Checked
  rw [Rime.Live.Sign.scaled_zero]; exact Rime.Live.keyCheck_zero _ _ _ _ (c ρ h z)
theorem accept_zero {ρ : Row} (h : ρ ∈ rows) (z : ρ.n = 0) (c y) : Rime.accept (64 * ρ.V) 1 ρ.lnMZ c 0 y 0 = true := by
  have e : 2 * ((1 : ℕ) : ℤ) * Rime.cross c 0 y + Rime.energy c 0 + (ρ.lnMZ : ℤ) = ρ.lnMZ := by
    simp [Rime.cross, Rime.energy, Common.scale_zero, Rime.dot]
  have k : ∀ ρ ∈ rows, ρ.n = 0 → ∀ j : Fin 64, ρ.lnMZ.testBit j → 0 < (Rime.powers (64 * ρ.V) 64 192).getD j 0 := by decide +kernel
  simp only [Rime.accept, e, Bool.or_eq_true, decide_eq_true_eq]
  exact .inr fun j hj => by simpa [Rime.le] using k ρ h z j (by simpa using hj)
end Refine.Ogive.Play.Lives
