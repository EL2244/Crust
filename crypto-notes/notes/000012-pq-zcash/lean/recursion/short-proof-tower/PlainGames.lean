import LedgerRules.ChildStepFromTests
import OracleGames
import TowerBytes.AttackerEveryAdvice
import TowerBytes.QuantumAcceptance
/-! The steps of Fin and FinQ as games: a program outputs a proof, the check on bytes runs on the same primitive, and the program wins if the check accepts and the log of both does not decode. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
open Rows (In)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
variable {σ τ ρ : Type} {Q : ℕ}
attribute [local irreducible] opn gs tLanes pinF chkAt Got Im.claim Im.cli Im.leaf Cel DecK
/-- the top: G = gv ω is a uniform function (gv_unif), and the program also chooses the files -/
theorem top_game (ptr pa) (A : OP In Rows.Out ((fam σ τ ρ).ι × Ob)) : let P := A.bind fun x => chkAt x.1.1 ptr pa x.2
    (∀ G, (P.calls G).length ≤ Q) → GSeal.ideal.Pr (fun ω => let x := A.run (GSeal.gv ω); (chkAt x.1.1 ptr pa x.2).run (GSeal.gv ω) = true ∧ ¬ ∃ L V, Got x.1 (GSeal.ideal.log ω (GSeal.up P) ∅) x.2 L V ∧
      (opn x.1.1).claim (fun y => ((fam σ τ ρ).t x.1).EvBase RealK L y ∨ (opn x.1.1).EvC RealB V y) x.2) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 := fun a =>
  ((Fin (σ := σ) (τ := τ) (ρ := ρ)).2.1 Q).game (GSeal.up _) (fun ω => (GSeal.up_ok ω _).1.trans_le (a _)) fun ω ⟨r, n⟩ k =>
    n (k _ ptr pa _ (r ▸ OP.runs_of_calls _ _ fun c m => (GSeal.up_ok ω _).2 ∅ c (by rw [OP.calls_bind]; exact List.mem_append_right _ m)))
variable (i : (fam σ τ ρ).ι)
/-- the batch: C = cph ω is a uniform cipher (cph_unif), asked in both directions -/
theorem batch_game (q : Q ≤ 2 ^ 130) (A : OP Qc (In × Rows.Out) (List Dg × ByteArray)) : let I := opn i.1; let t := (fam σ τ ρ).t i; let O := ideal t.π (TL.hJ (hk i)); let P := A.bind fun x => fw (I.cli x.1 x.2)
    (∀ C, (P.calls (BlakeCipher.pair C)).length ≤ Q) → O.Pr (fun ω => let C := cph _ _ ω; let x := A.run (BlakeCipher.pair C); (I.cli x.1 x.2).run (fwd C) = true ∧ ∃ J y, x.1[J]? = some y ∧
      ¬ ∃ f j, t.Dec (O.log ω (BlakeCipher.up t.π P) ∅) 0 f ∧ (t.lf (J % 2)).Row RealK y (t.lz (t.vk 0) (t.la 0) (t.em 0) f j)) ≤
      BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * Q ^ 2 / 2 ^ 256) := by
  intro I t O P a
  have F := ((Fin (σ := σ) (τ := τ) (ρ := ρ)).2.2.2 i).1 ∅ Q (fun _ m => (notMem_empty _ m).elim) (fun ⟨_, _, n, _⟩ => (notMem_empty _ n).elim) (by simpa using q)
  rw [card_empty, Nat.cast_zero, zero_add] at F
  refine F.game (BlakeCipher.up t.π P) (fun ω => (BlakeCipher.up_ok _ _ ω _).1.trans_le (a _)) fun ω ⟨r, J, y, e, n⟩ k => n ?_
  obtain ⟨L, -, d, v⟩ := k [_]
  obtain ⟨-, l, m, w⟩ := v (J % 2, y) ⟨_, .head _, r ▸ OP.runs_of_calls _ _ fun c m => by
    rw [← fw_calls] at m; obtain ⟨c, u, rfl⟩ := List.mem_map.1 m; exact (BlakeCipher.up_ok _ _ ω P).2 ∅ c (by rw [OP.calls_bind]; exact List.mem_append_right _ u), J, e, rfl⟩
  obtain ⟨_, -, f, j, x, z⟩ := d _ m
  exact ⟨f, j, x, (Prod.mk.inj z).2 ▸ w⟩
theorem lk_runs {β : Type} (P : Pm) {B} : ∀ p : OP (List TowerField.K) (List TowerField.K) β, (∀ c ∈ (lk p).calls (SliceQuantum.pair P), B c.2) →
    p.Runs (KeccakPrograms.ByteWires.onL B) ((lk p).run (SliceQuantum.pair P))
  | .ret _, _ => .ret
  | .ask x k, g => .ask (y := List.ofFn (P fun i => x.getD i 0)) (by have := g _ (.head _); unfold KeccakPrograms.ByteWires.onL; convert this <;> simp [SliceQuantum.pair, List.getElem?_ofFn, -List.ofFn_succ]) (lk_runs P _ fun c m => g c (.tail _ m))
/-- the wallet proofs: ω none is a uniform permutation (perm_unif), asked in both directions -/
theorem wallet_game (q : Q ≤ 2 ^ 130) (A : OP _ _ (ℕ × ByteArray)) : let I := opn i.1; let t := (fam σ τ ρ).t i; let O := FamilyFormats.ideal t.κ2 t.hK; let P := A.bind fun b => lk (I.leaf b)
    (∀ p, (P.calls (SliceQuantum.pair p)).length ≤ Q) → O.Pr (fun ω => let b := A.run (SliceQuantum.pair (ω none)); b.1 < 2 ∧ (lk (I.leaf b)).run (SliceQuantum.pair (ω none)) = true ∧
      ¬ ∃ w, DecK (hk i) (O.log ω (liftK t.κ2 P) ∅) b.1 w ∧ Cel I b.1 (itemB b.2) w) ≤
      BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * Q ^ 2 / 2 ^ 256) := by
  intro I t O P a
  have F := ((Fin (σ := σ) (τ := τ) (ρ := ρ)).2.2.2 i).2.1 ∅ Q (fun _ => 1) ((Ideal.mem_con _).2 fun _ m => (notMem_empty _ m).elim) (fun _ m => (notMem_empty _ m).elim) (by simpa using q)
  rw [card_empty, Nat.cast_zero, zero_add] at F
  refine F.game (liftK t.κ2 P) (fun ω => (liftK_ok _ _ _ ω).1.trans_le (a _)) fun ω ⟨l, r, n⟩ k => n ?_
  obtain ⟨W, -, d, v⟩ := k [_] []
  obtain ⟨w, m, c⟩ := v (_, _) (.inl ⟨_, .head _, l, r ▸ lk_runs _ _ fun c m => (liftK_ok _ _ P ω).2 ∅ _ ⟨c, by rw [OP.calls_bind]; exact List.mem_append_right _ m, rfl⟩, rfl⟩)
  exact ⟨w, d _ m, c⟩
omit i
attribute [local semireducible] Im.claim Got Cel DecK
/-- a claim on a list asks evidence for each signature item, and some evidence for each value word -/
theorem claim_items {I : Im} {e o} (h : I.claim e o) {J y} (l : J < o.2.2.1.length - o.2.1) (m : o.2.2.1[J]? = some y) : if J % 2 = 0 then ∃ u, e (0, u) else e (1, y) := by
  have := h J l y m
  split
  · next z => split at this; exacts [have ⟨_, _, u, _, v⟩ := this; ⟨u, v⟩, ⟨y, z ▸ this⟩]
  · next z => rw [if_neg fun c => z c.2, show J % 2 = 1 by omega] at this; exact this
/-- the batches under a top are cut from what the extractor reads in the log -/
theorem got_decodes {i : (fam σ τ ρ).ι} {D e L V} (h : Got i D e L V) : ∃ x f W, x.L = e.2.2.1 ∧ (fam σ τ ρ).Dec D ⟨i, x⟩ f W ∧ (∀ y ∈ L, ∃ J, y.2 = f J) ∧ ∀ v ∈ V, ∃ J, v.2 = (opn i.1).cutc (W J).1 :=
  have ⟨x, f, W, a, b, c, _, d⟩ := h; ⟨x, f, W, congrArg (·.2.2) a, b, fun y m => (c.2 y m).2, fun v m => (d v m).imp fun _ z => congrArg (·.2) z⟩
/-- a witness fixes its item -/
theorem cel_item {I : Im} {j y y' w} (a : Cel I j y w) (b : Cel I j y' w) : y = y' := a.2.1.symm.trans b.2.1
attribute [local irreducible] EndTheorem.aK EndTheorem.out Cel DecK Im.claim in
/-- a block that passes wins if a listed signature item has no decoded witness -/
theorem wins_of {adv} {i : (famA τ ρ adv).ι} {ptr pa X Y g h k A} : let x := EndTheorem.out (σ := σ) i g h k A; ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true →
    ∀ o ∈ x.2, ∀ J y, J < o.2.2.1.length - o.2.1 → J % 2 = 1 → o.2.2.1[J]? = some y → (¬ ∃ w, DecK (hkA i) ((EndTheorem.wK i).log k (EndTheorem.aK i ptr pa X Y g h A) ∅) 1 w ∧ Cel (opn i.1) 1 y w) →
    EndTheorem.Wins i ptr pa X Y g h k A := fun r o m _ _ l j e n => ⟨r, fun z => n (by simpa only [j, one_ne_zero, if_false] using claim_items (z.2 o m) l e)⟩
section
open HashProofs.CompressedOracleModel
variable {H O : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype O]
attribute [local irreducible] Got Im.claim in
/-- FinQ against a uniformly random function: a top is accepted at most as often as it is accepted with a record that decodes, plus the bound -/
theorem FinQ_real (φ : In → H) (h0 : ∑ x, ‖φ x‖ ^ 2 ≤ 1) (q : List (Step In GSeal.Cell H)) (hA : ∀ s ∈ q, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (hU : ∀ s ∈ q, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖)
    (M : O → (In → H) →ₗ[ℝ] (In → H)) (hM : ∀ φ, ∑ o, ∑ x, ‖M o φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (L : O → Finset (In × GSeal.Cell)) {k : ℕ} (hk : ∀ o, #(L o) ≤ k)
    (rd : ∀ o D, ∀ e ∈ L o, D e.1 ≠ some e.2 → M o (runT D φ q) = 0) (im : O → (fam σ τ ρ).ι) (ob : O → Ob) {ptr pa} (acc : ∀ o, (chkAt (im o).1 ptr pa (ob o)).Runs (GSeal.prim (· ∈ L o)) true) :
    ∑ o, ∑ x, (∑ h : In → GSeal.Cell, ‖M o (runT (fun z => some (h z)) φ q) x‖ ^ 2) / Fintype.card (In → GSeal.Cell) ≤
      ∑ o, ∑ D with ∃ X V, Got (im o) (db ∅ D) (ob o) X V ∧ (opn (im o).1).claim (fun y => ((fam σ τ ρ).t (im o)).EvBase RealK X y ∨ (opn (im o).1).EvC RealB V y) (ob o), ∑ x, ‖M o (runC φ q D) x‖ ^ 2 +
      (8 * q.length ^ 2 * (1 / 2 ^ 132 + q.length / 2 ^ 256) + 2 * k / Fintype.card GSeal.Cell) :=
  real_le φ q M _ (QuantumJoin.FinQ φ h0 q hA hU M hM L hk rd im ob acc)
end
#print axioms top_game
#print axioms batch_game
#print axioms wallet_game
#print axioms FinQ_real
end TowerProofs.ByteImages.FTwoLanes
namespace CompiledCircuits.HiddenChild
open TowerProofs.ChildLayoutSteps (prim)
open LedgerRules.ChainCircuits.ChildWeights
/-- on a log that decodes, a witness of the value circuit shows a statement x of the history proof, with one of the tables near a commitment in the log, valid if the flags are bits -/
theorem history_table {pk T cap m pv D w} (d : DownC pk T cap m pv D) (t : MaskedVerifierText.Tb (MaskedVerifierText.Hy (prim (· ∈ D))) T cap w) : ∃ x f, (∀ j < 55, w (m.c (193 + j)) = x.getD j 0) ∧
    (∃ tr, ∃ u ∈ ((MaskedVerifierText.hf (text (SP pk))).fmt.tabs (· ∈ D) () tr)[0]?, (MaskedVerifierText.L0 TowerProofs.HiddenFolds.s0 64 6 54 x).Cand TowerProofs.HiddenFolds.ptE 7 ((MaskedVerifierText.L0 TowerProofs.HiddenFolds.s0 64 6 54 x).orc [u] 0) f) ∧
    ((∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) → (tabOf 12 pk x ((RH pk).W f)).Holds) :=
  have ⟨tr, _, x, f, _, _, a, b, c⟩ := (d.2 w t).2; ⟨x, f, a, ⟨tr, b⟩, c⟩
end CompiledCircuits.HiddenChild
