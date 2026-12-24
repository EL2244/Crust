import FreeLane.ValueLaneJoin
import OracleGames
/-! The steps of OneFin as games: a program outputs a proof, the check on bytes runs on the same primitive, and the program wins if the check accepts and the log of both does not decode. -/
set_option autoImplicit false
set_option maxRecDepth 20000
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
open Rows (In)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
variable {σ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {N : ℕ}
attribute [local irreducible] opn gs tLanes t1 pinF chkAt Got Im.claim Im.cli Im.leaf Cel okA
theorem top_game (ptr pa) (A : OP In Rows.Out ((fam1 adv).ι × Ob)) : let P := A.bind fun x => chkAt x.1.1 ptr pa x.2
    (∀ G, (P.calls G).length ≤ N) → GSeal.ideal.Pr (fun ω => let x := A.run (GSeal.gv ω); (chkAt x.1.1 ptr pa x.2).run (GSeal.gv ω) = true ∧ ¬ ∃ L V, Got x.1 (GSeal.ideal.log ω (GSeal.up P) ∅) x.2 L V ∧
      (opn x.1.1).claim (fun y => ((fam1 adv).t x.1).EvBase RealK L y ∨ (opn x.1.1).EvC RealB V y) x.2) ≤ N * (1 / 2 ^ 132) + N ^ 2 / 2 ^ 257 := fun a =>
  ((OneFin (τ := Unit) (ρ := Unit) (adv := adv)).2.1 N).game (GSeal.up _) (fun ω => (GSeal.up_ok ω _).1.trans_le (a _)) fun ω ⟨r, n⟩ k =>
    n (k _ ptr pa _ (r ▸ OP.runs_of_calls _ _ fun c m => (GSeal.up_ok ω _).2 ∅ c (by rw [OP.calls_bind]; exact List.mem_append_right _ m)))
variable (i : (fam1 adv).ι)
theorem batch_game (r : Rf ((tH i).vk 0)) {g} (o : okA (opn i.1) (adv i.1).1 (adv i.1).2 g = true) (e : g ((tH i).vk 0) = r.ref) (q : N ≤ 2 ^ 130) (A : OP Qc (In × Rows.Out) (List Dg × ByteArray)) :
    let I := opn i.1; let t := (fam1 adv).t i; let O := wH i; let P := A.bind fun x => fw (I.cli x.1 x.2)
    (∀ C, (P.calls (BlakeCipher.pair C)).length ≤ N) → O.Pr (fun ω => let C := cph _ _ ω; let x := A.run (BlakeCipher.pair C); (I.cli x.1 x.2).run (fwd C) = true ∧ ∃ J y, x.1[J]? = some y ∧
      ¬ ∃ f j, r.Dec (O.log ω (BlakeCipher.up (tH i).π P) ∅) f ∧ (t.lf (J % 2)).Row RealK y (t.lz (t.vk 0) (t.la 0) (t.em 0) f j)) ≤
      BlakeCipher.ρ ^ 2 * (N * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * N ^ 2 / 2 ^ 256) := by
  intro I t O P a
  have F := (((OneFin (τ := Unit) (ρ := Unit) (adv := adv)).2.2.2 i).2.2 r).1 g o e ∅ N (fun _ m => (notMem_empty _ m).elim) (fun ⟨_, _, n, _⟩ => (notMem_empty _ n).elim) (by simpa using q)
  rw [card_empty, Nat.cast_zero, zero_add] at F
  refine F.game (BlakeCipher.up _ P) (fun ω => (BlakeCipher.up_ok _ _ ω _).1.trans_le (a _)) fun ω ⟨r, J, y, e, n⟩ k => n ?_
  obtain ⟨L, -, d, v⟩ := k [_]
  obtain ⟨-, l, m, w⟩ := v (J % 2, y) ⟨_, .head _, r ▸ OP.runs_of_calls _ _ fun c m => by
    rw [← fw_calls] at m; obtain ⟨c, u, rfl⟩ := List.mem_map.1 m; exact (BlakeCipher.up_ok _ _ ω P).2 ∅ c (by rw [OP.calls_bind]; exact List.mem_append_right _ u), J, e, rfl⟩
  obtain ⟨_, -, f, j, x, z⟩ := d _ m
  exact ⟨f, j, x, (Prod.mk.inj z).2 ▸ w⟩
/-- the program outputs an item and the lanes of a wallet proof of value, whose calls it has made -/
theorem value_game (q : N ≤ 2 ^ 130) (A : OP _ _ (Dg × (ℕ → TowerField.K))) : let O := wK i
    (∀ p, (A.calls (SliceQuantum.pair p)).length ≤ N) → O.Pr (fun ω => let x := A.run (SliceQuantum.pair (ω none)); (lV i).Row (seen A (ω none)) x.1 x.2 ∧
      ¬ ∃ w, Lf.Dec i.2.2.lf (O.log ω (liftK (lV i).κ A) ∅) w ∧ Cel (opn i.1) 0 x.1 w) ≤ BlakeCipher.ρ ^ 2 * (N * (1 / 2 ^ 132) + 3 / 4 * N ^ 2 / 2 ^ 256) := by
  intro O a
  have F := ((OneFin (τ := Unit) (ρ := Unit) (adv := adv)).2.2.2 i).1 ∅ N (fun _ => 1) ((Ideal.mem_con _).2 fun _ m => (notMem_empty _ m).elim) (fun _ m => (notMem_empty _ m).elim) (by simpa using q)
  rw [card_empty, Nat.cast_zero, zero_add] at F
  exact F.game (liftK _ A) (fun ω => (liftK_ok _ _ _ ω).1.trans_le (a _)) fun ω ⟨r, n⟩ k => n (k _ _ ⟨r.1, fun c l => (liftK_ok _ _ A ω).2 ∅ _ (r.2 c l)⟩)
omit i
attribute [local semireducible] Got Im.claim
/-- the batches under a top are cut from what the extractor reads in the log -/
theorem got_decodes {i : (fam1 adv).ι} {D e L V} (h : Got i D e L V) : ∃ x f W, x.L = e.2.2.1 ∧ (fam1 adv).Dec D ⟨i, x⟩ f W ∧ ∀ v ∈ V, ∃ J, v.2 = (opn i.1).cutc (W J).1 :=
  have ⟨x, f, W, a, b, _, _, d⟩ := h; ⟨x, f, W, congrArg (·.2.2.1) a, b, fun v m => (d v m).imp fun _ z => congrArg (·.2) z⟩
attribute [local irreducible] aK out in
/-- a block that passes wins if, for a listed value word, no item has a decoded witness -/
theorem wins_of {i : (fam1 adv).ι} {ptr pa X Y g h k A} : let x := out i g h k A; ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true →
    ∀ o ∈ x.2, (opn i.1).top o.1 → ∀ J y, J < o.2.2.1.length - o.2.1 → J % 2 = 0 → o.2.2.1[J]? = some y →
      (∀ u : (Q × Q) × Dg, Hsh RealB (opn i.1).h (pq y) u.1 (pq u.2) → ¬ ∃ w, Lf.Dec i.2.2.lf ((wK i).log k (aK i ptr pa X Y g h A) ∅) w ∧ Cel (opn i.1) 0 u.2 w) → Wins i ptr pa X Y g h k A :=
  fun r o m t J y l j e n => ⟨r, fun z => have ⟨_, _, u, a, b⟩ := (if_pos ⟨t, j⟩).mp (z.2 o m J l y e); n (_, u) a (b.2 rfl)⟩
#print axioms top_game
#print axioms batch_game
#print axioms value_game
#print axioms wins_of
end TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
