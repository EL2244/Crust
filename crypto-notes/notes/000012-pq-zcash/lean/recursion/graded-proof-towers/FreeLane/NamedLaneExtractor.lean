import FreeLane.ValueLanePremises
import FreeLane.ValueLaneJoin
/-! The lane's text, the tree and the extractor are named. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
/-- the reference tree and decoder, behind the lane J -/
noncomputable def rfJ {k : ReferenceVerifier.Vk} {q l p s} (h : k.GoodU q l p s) : (J : Option ReferenceVerifier.Lnx) → J.all k.lnOk = true → Rf k
  | none, _ => .plain h
  | some _, j => .iso h j
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)}
attribute [local irreducible] opn okW okA setW hdW hw Im.disj t1 tLanes gs pinF ReferenceVerifier.Vk.lnOk ReferenceVerifier.Vk.refI ReferenceVerifier.Vk.ref lane Wins DownG DownK DownH aG aH aK IH chkAt in
theorem EndM {m} {aL : AdL τ ρ} {row GC pin} (o : okM (opn m) (adv m).1 (adv m).2 aL row GC pin = true) : fdOf gB m = pin ∧ setW (opn m) = true ∧ (opn m).disj = true ∧ ∃ i : (fam1 adv).ι, i.1 = m ∧ let t := tH i; let v := t.vk 0
    ∃ (u : v.GoodU (q0 v.f) v.f.lv.tail (t.lv 0).1 (t.lv 0).2) (j : (lane (opn i.1) (adv i.1).1 (adv i.1).2 GC).all v.lnOk = true), let r := rfJ u _ j
    (∀ D0 Q, (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) → ¬ (sig t.π).Col (· ∈ D0) → D0.card + Q ≤ 2 ^ 130 →
      (ideal t.π (hJ i)).Rare (¬ DownH r ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
    ∀ (Ω : Type) [Fintype Ω] ptr pa X Y (g : GSeal.ideal.Ω) (h : (wH i).Ω) (k : (wK i).Ω) (A : Ω → _) (q N c w : ℕ), GSeal.gv g = gB → fwd (cph _ _ h) = Rows.E → ⇑(k none) = KeccakPerm.f → Finds i r X Y → Small i X Y →
      (∀ o, P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) (A o) q) → (∀ j, ((opn i.1).kp j).hop.size < w ∧ (((fam1 adv).t i).lf j).KP.ncall ≤ w) →
      let n := q + (N * c + N * N * (opn i.1).R.op.size + (N + N * ((N + N * (opn i.1).nb) * w)) * w); n ≤ 2 ^ 130 →
      IH GSeal.ideal (¬ DownG adv ·) (fun o => GSeal.ideal.log g (aG i ptr pa h k (A o)) ∅) n → IH (wH i) (¬ DownH r ·) (fun o => (wH i).log h (aH i ptr pa X g k (A o)) ∅) n →
      IH (wK i) (¬ DownK i ·) (fun o => (wK i).log k (aK i ptr pa X Y g h (A o)) ∅) n → (pr fun o => Wins i ptr pa X Y g h k (A o)) ≤
      n * (1 / 2 ^ 132) + n ^ 2 / 2 ^ 257 + (BlakeCipher.ρ ^ 2 * (n * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * n ^ 2 / 2 ^ 256) + BlakeCipher.ρ ^ 2 * (n * (1 / 2 ^ 132) + 3 / 4 * n ^ 2 / 2 ^ 256)) := by
  have k := tasks_iff.1 (Bool.and_eq_true_iff.1 o).2
  obtain ⟨p, i, rfl⟩ := (OneFin (adv := adv)).1 _ _ _ _ _ (k _ (.head _))
  refine ⟨p, k _ (.tail _ (.tail _ (.head _))), k _ (.tail _ (.tail _ (.tail _ (.head _)))), i, rfl, ?_⟩
  have u := k _ (.tail _ (.head _)); have F := ((OneFin (τ := Unit) (ρ := Unit) (adv := adv)).2.2.2 i).2.2
  dsimp only at u ⊢
  generalize lane (opn i.1) (adv i.1).1 (adv i.1).2 GC = J at u ⊢
  cases J with
  | none => exact ⟨(okA_el u).1, rfl, (F _).1 _ u rfl, fun _ _ _ _ _ _ _ _ _ A _ _ _ _ a b c f s d e l => (OneY u rfl a b c f s A d e l).2⟩
  | some J => have u := Bool.and_eq_true_iff.1 u; exact ⟨(okA_el u.2).1, u.1, (F _).1 _ u.2 rfl, fun _ _ _ _ _ _ _ _ _ A _ _ _ _ a b c f s d e l => (OneY u.2 rfl a b c f s A d e l).2⟩
#print axioms EndM
end TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
