import ListChild.ChildProofAssembly
import ListChild.ChildOpeningOracleProof
import ListChild.BuiltFieldOmHomomorphism
import ListChild.TiesValues
import ServiceChild.Mca
/-! The lower step for the fixed child: the verifier's rows => the child's relation. -/
namespace CompiledCircuits.HiddenChildVerifier
open TowerField TowerProofs Finset Classical LedgerRules.ChainCircuits.ChildRowRelation
open TowerProofs.AgreeCount (ek cd u0 u1 s2)
open CompiledCircuits.IndexedVerifierText (Tb Hy)
variable (pk : LedgerRules.ChainCircuits.W4)
def chid : List ℕ := [pk.a.toNat, pk.b.toNat, pk.c.toNat, pk.d.toNat]
abbrev SP := pinned (chid pk)
/-- the log is a function; every witness of V's table has a table f near the first tree of its accepted run, with the relation on the port words x -/
def DownC (T : Array RowChecker.Row) (cap : ℕ) (m : HiddenVerifierText.Map) (pv : List ℕ) (D : Finset (Rows.In × TowerProofs.CellExtract.Cell)) : Prop := let B := TowerProofs.CellExtract.prim (· ∈ D); let t := text (SP pk); (∀ z y y', B (z, y) → B (z, y') → y = y') ∧
  ∀ w, Tb (Hy B) T cap w → pv.map w = shown (SP pk) (w ∘ m.c) ∧ ∃ tr a x f, (IndexedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.CellExtract.norm (IndexedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On (w ∘ m.c) a ∧ (∀ j < 55, w (m.c (193 + j)) = x.getD j 0) ∧
    (∃ u ∈ ((IndexedVerifierText.hf t).fmt.tabs (· ∈ D) () tr)[0]?, (IndexedVerifierText.L0 u0 64 6 54 x).Cand AgreeCount.ptE 7 ((IndexedVerifierText.L0 u0 64 6 54 x).orc [u] 0) f) ∧ ((∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) → (tabOf 12 pk x ((RH pk).W f)).Holds)
variable {pk} (k : okAll (chid pk) = true) (o : BinaryPolyCompare.omOk (SP pk) = true)
attribute [local irreducible] text zs IndexedVerifierText.go okS checkAsk IndexedVerifierText.check OpeningSideTests.okH BinaryPolyCompare.omOk
include k o
theorem fol {σ} (a : Ar (SP pk) σ) : let t := text (SP pk); (∀ j < 55, σ (193 + j) = ((pc t).map σ).getD j 0) ∧ (σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 → IndexedVerifierText.Rn t σ (· = (pc t).map σ) t.sp 0 [] (IndexedVerifierText.VS (RH pk) [u1, s2] u0 64 6 54)) :=
  have k := Bool.and_eq_true_iff.1 k; follows (num HiddenChildVerifier.gen (.inl rfl)) k.1 (fun ρ => ⟨ht_ok HiddenChildVerifier.gen pk, ho pk o, OpeningSideTests.hq k.2⟩) σ fun x m => ev_zero (a _ x m)
/-- Follows holds for the text of SP pk: its arithmetic rows make the oracle proof accept on its words -/
theorem h2 : IndexedVerifierText.Follows (pc (text (SP pk))) (text (SP pk)) (Ar (SP pk)) (IndexedVerifierText.VS (RH pk) [u1, s2] u0 64 6 54) := fun _ a => (fol k o a).2
omit o in
theorem mi8 : (text (SP pk)).mi < 8 := by have := (Bool.and_eq_true_iff.1 k).1; unfold okS at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; unfold SP; omega
/-- one event for all three tables; mca: AgreeCount.mca_hcs proves it -/
theorem child_all (mca : ∀ u ∈ [u0, u1, s2], AgreeCount.MCA AgreeCount.ptE (u.t * 2 ^ u.d) u.k u.a u.B) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × TowerProofs.CellExtract.Cell) γ) (hQ : ∀ ω, (P.calls (TowerProofs.CellExtract.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.CellExtract.bun.ideal.Pr (fun ω => ¬ ∀ {T cap find pv m p L}, checkAsk (SP pk) T cap find pv m p L = true → DownC pk T cap m pv (TowerProofs.CellExtract.bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  have s : IndexedVerifierText.Sound (text (SP pk)) (Ar (SP pk)) (fun σ U => IndexedVerifierText.NearS (RH pk) u0 64 6 54 U ((pc (text (SP pk))).map σ)) (1 / 2 ^ 140) := IndexedVerifierText.link (by positivity) (mi8 k) (φ := fun σ x => x = (pc (text (SP pk))).map σ)
    (Φ := IndexedVerifierText.NearS (RH pk) u0 64 6 54) (fun _ _ x σ y => by obtain ⟨_, rfl, b⟩ := x σ y.1 y.2; exact b) _ _ _ _ _ _ fun σ _ y => ⟨IndexedVerifierText.VS_safe 64 6 54 (num HiddenChildVerifier.gen (.inl rfl)) ⟨rfl, rfl, (by decide : 12 ≤ 20)⟩ AgreeCount.hcs mca, h2 k o σ y.2 y.1⟩
  refine (Ideal.Pr_mono _ fun ω => mt fun d T cap find pv m p L h => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => ?_, fun w x => ?_⟩).trans (TowerProofs.CellExtract.knowH (N := IndexedVerifierText.hf (text (SP pk))) s (by norm_num) q P hQ)
  · have g := TowerProofs.CellExtract.bun.ideal.log_gr ω P ∅ fun _ m => (notMem_empty _ m).elim
    cases show c = c' from (g _ a).symm.trans (g _ a'); exact b.symm.trans b'
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := IndexedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n, r⟩ := d a z; obtain ⟨u, z, f, b, r⟩ := r _ y
  exact ⟨e.2, tr, a, _, f, n, y.1, (fol k o e.1).1, ⟨u, z, b⟩, fun be => holds HiddenChildVerifier.gen (fun _ _ => AgreeCount.cd_ex.choose_spec.1 _ _) be r⟩
omit k o in
/-- at most 34 tables are near one tree -/
theorem list34 (mca : ∀ u ∈ [u0, u1, s2], AgreeCount.MCA AgreeCount.ptE (u.t * 2 ^ u.d) u.k u.a u.B) (x u) : ∃ P : Finset (ℕ → FF), #P ≤ 34 ∧ ∀ f, f ∈ P ↔ (IndexedVerifierText.L0 u0 64 6 54 x).Cand AgreeCount.ptE 7 ((IndexedVerifierText.L0 u0 64 6 54 x).orc [u] 0) f :=
  have := AgreeCount.chain_ok (IndexedVerifierText.rpM 6 (x.getD 54 0)) _ _ (AgreeCount.dec0 64) AgreeCount.hcs mca; AgreeCount.Lv.list this.2.1 this.1 _ _
omit k o in
/-- below 1 at 1.41 x 2^128 calls (128.49 bits) -/
theorem bitsC : BlakeCipher.ρ * ((141 * 2 ^ 128 / 100 : ℝ) * (1 / 2 ^ 140) + 1 / 2 * (141 * 2 ^ 128 / 100) ^ 2 / 2 ^ 256) < 1 := by norm_num [BlakeCipher.ρ]
#print axioms list34
#print axioms h2
#print axioms child_all
end CompiledCircuits.HiddenChildVerifier
