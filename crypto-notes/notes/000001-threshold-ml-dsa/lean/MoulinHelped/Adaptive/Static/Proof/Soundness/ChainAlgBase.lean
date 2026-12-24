-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.ChainAlgBase`.
import MoulinMajority.Proof.AlgFit
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Adaptive.Static.Proof.AlgSeats
import MoulinHelped.Adaptive.Static.Proof.FlowBase
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem Stop.interp {V : Type} [AddCommGroup V] [Module Twin V] (hG : G.Ok) {ρ' : ℕ} {S K : Finset (Party G)} {f : ℕ}
    (hS : S ⊆ G.members ρ') (hK : K ⊆ S) (hKc : #K = f + 1) {L X : Party G → V} {c : ℕ → V}
    (hfit : ∀ j ∈ S, L j = curve f c (G.point j)) (hLX : ∀ j ∈ K, L j = X j) :
    (∀ j ∈ S, L j = MoulinMajority.through G.point K X (G.point j)) ∧ c 0 = MoulinMajority.through G.point K X 0 := by
  have hinj : Set.InjOn G.point K := ((hG.2 ρ').1.injOn).mono (fun j hj => hS (hK hj))
  have h128 : ∀ a ∈ K, G.point a ≤ 128 := fun a _ => (hG.1 a).2
  have hc : ∀ e, MoulinMajority.through G.point K X e = curve f c e := by
    intro e
    rw [← through_curve hinj h128 (by omega) c e]
    exact sum_congr rfl fun a ha => by simp only; rw [← hLX a ha, hfit a (hK ha)]
  refine ⟨fun j hj => by rw [hfit j hj, hc], ?_⟩
  rw [hc]
  simp [curve, Finset.sum_range_succ']

theorem Stop.through_mapL (F : Vals →ₗ[Twin] Vals) (s : Finset (Party G)) (v : Party G → Vals) (e : ℕ) :
    MoulinMajority.through G.point s (fun j => F (v j)) e = F (MoulinMajority.through G.point s v e) := by
  simp only [MoulinMajority.through, map_sum, map_smul]
theorem Stop.core_sub (t : Task G) (b : Bool) : t.core b ⊆ (t.dealtTo b).toFinset \ G.corrupt := fun j hj => by
  have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
  exact mem_sdiff.2 ⟨List.mem_toFinset.2 this.1, by simpa using this.2⟩

theorem Stop.coin_eq (P : Plan) (u : Bool → Vals) (v : ℕ) :
    P.coin (fun b n => (u b n).1) v = (wide (skip (P.signs + P.masks + 8 * v, 0) (u false))).1 := by
  simp only [Plan.coin, Plan.quad, read, cell, wide, skip]
  congr 1
theorem Stop.wide_through_narrow (s : Finset (Party G)) (f : Party G → Kp × Kq) (e : ℕ) :
    wide (MoulinMajority.through G.point s (fun a => narrow (f a)) e) =
      (∑ a ∈ s, (weight G.point s a e).1 • (f a).1, ∑ a ∈ s, (weight G.point s a e).2 • (f a).2) := by
  simp only [MoulinMajority.through, wide_sum, wide_smul, wide_narrow]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]
theorem Stop.wide_skip_through (s : Finset (Party G)) (u : Party G → Vals) (m e : ℕ) :
    (wide (skip (m, 0) (MoulinMajority.through G.point s u e))).1 = ∑ a ∈ s, (weight G.point s a e).1 • (wide (skip (m, 0) (u a))).1 ∧
    (wide (MoulinMajority.through G.point s u e)).2 = ∑ a ∈ s, (weight G.point s a e).2 • (wide (u a)).2 := by
  have h1 : skip (m, 0) (MoulinMajority.through G.point s u e) = MoulinMajority.through G.point s (fun a => skip (m, 0) (u a)) e :=
    (Stop.through_mapL (skipL (m, 0)) s u e).symm
  rw [h1]
  simp only [MoulinMajority.through, wide_sum, wide_smul]
  constructor <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem Stop.through_is_curve (hG : G.Ok) {ρ' : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ') {f : ℕ} (hf : #s = f + 1)
    (v : Party G → Vals) : ∃ c, ∀ e, MoulinMajority.through G.point s v e = curve f c e := by
  have hinj : Set.InjOn G.point s := ((hG.2 ρ').1.injOn).mono hs
  have h128 : ∀ a ∈ s, G.point a ≤ 128 := fun a _ => (hG.1 a).2
  refine ⟨fun k => ∑ a ∈ s, coefW G.point s k a • v a, fun e => ?_⟩
  simp only [MoulinMajority.through, curve, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_smul]
  congr 1
  ext
  · rw [weight_fst]
    simp only [Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast, coefW]
    rw [Polynomial.eval_eq_sum_range' (n := f + 1)]
    · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · convert (Lagrange.natDegree_basis (injOn_P hinj h128) ha).trans_lt (by omega : #s - 1 < f + 1)
  · rw [weight_snd]
    simp only [Prod.snd_sum, Prod.snd_mul, Prod.pow_snd, Prod.snd_natCast, coefW]
    rw [Polynomial.eval_eq_sum_range' (n := f + 1)]
    · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · convert (Lagrange.natDegree_basis (injOn_q hinj h128) ha).trans_lt (by omega : #s - 1 < f + 1)
theorem Stop.quads_read (x : Fin 4 → Kp) (i : Fin 4) :
    (wide (skip (8 * i.val, 0) (cut (32, 0) (ofP (flatten (nth x)))))).1 = x i := by
  have hv : (fun c : Fin 8 => (skip (8 * i.val, 0) (cut (32, 0) (ofP (flatten (nth x)))) c).1) = coords (x i) := by
    funext c
    have h1 : 8 * i.val + c.val < 32 := by omega
    have h2 : (8 * i.val + c.val) / 8 = i.val := by omega
    have h3 : (Fin.ofNat 8 (8 * i.val + c.val) : Fin 8) = c := by ext; simp [Fin.ofNat]
    simp only [skip, cut, ofP, if_pos h1, flatten, h2, h3, nth_fin]
  simp only [wide]
  rw [hv]
  exact coords.symm_apply_apply (x i)
theorem Stop.wide_through_fst (s : Finset (Party G)) (u : Party G → Vals) (e : ℕ) :
    (wide (MoulinMajority.through G.point s u e)).1 = ∑ a ∈ s, (weight G.point s a e).1 • (wide (u a)).1 := by
  have h := (Stop.wide_skip_through s u 0 e).1
  have hs : ∀ v : Vals, skip (0, 0) v = v := fun v => by funext n; simp [skip]
  simp only [hs] at h
  exact h
theorem Stop.core_count (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) (b : Bool) : #(t.core b) = t.f + 1 := by
  obtain ⟨K, hK, e⟩ := exists_core_seats hG ht b (.inr hn)
  have nd : ((t.dealtTo b).filter (· ∉ G.corrupt)).Nodup := (seats_nodup t b).filter _
  have le := card_le_card (show K ⊆ ((t.dealtTo b).filter (· ∉ G.corrupt)).toFinset from fun j hj => by simpa using hK hj)
  rw [List.toFinset_card_of_nodup nd] at le
  rw [Task.core, List.toFinset_card_of_nodup (nd.sublist (List.take_sublist _ _)), List.length_take, ← degree_of ht b (.inr hn)]
  omega
end MoulinHelped.Adaptive
