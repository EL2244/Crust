import Moulin.Proof.Chain.WitLive
import MoulinHelped.Witness.Runs.HandNfZ
import MoulinHelped.Witness.Runs.KeyVal
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup}

def Plain (T : Table G) : Prop := ∀ i j u, u ≠ .point false → u ≠ .deal false → T i j u = 0

theorem exists_plain (hS : Shifts) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (d : ℕ → Moulin.Fp) :
    ∃ T : Table G, Plain T ∧ ∀ n < (t.plan.count t false).1, Find.totals t (own' t T δ) false n = d n := by
  obtain ⟨shift, hu, hmove⟩ := hS G t false hG ht
  let v : Vals := fun n => (d n, 0)
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, 0, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) 0 v
  have hC' : ∀ j, j ∉ G.corrupt := fun j => by rw [hC]; exact notMem_empty j
  refine ⟨0 + shift v, fun i j u h1 h2 => ?_, fun n hlt => ?_⟩
  · show (0 : Fin (2 ^ 21) → Twin) + shift v i j u = 0
    rw [hu v i j u h1 h2, add_zero]
  have hhon : ∀ j, (own' t (0 + shift v) δ j).streams = (S.holds (0 + shift v) j).streams := by
    intro j; funext i
    simp [SessionView.holds, own', ownOf, S, hC' i]
  have hzero : ∀ j, (S.holds 0 j).streams = fun _ => (0, 0) := by
    intro j; funext i
    simp [SessionView.holds, S, hC' i]
  have hhand : ∀ j, (own' t (0 + shift v) δ j).received false = 0 := by
    intro j; funext i
    have h2 : (own' t (0 + shift v) δ j).received false i = t.plan.entry t i (own' t (0 + shift v) δ i) false j := rfl
    rw [h2, entry_congr t t.plan i (hhon i), (hpts i (hC' i)).1]
    exact entry_zeroK t t.plan i j _ (hzero i) false
  have hland : t.land false = t.committee := by cases t <;> rfl
  have hpt : ∀ j ∈ t.core false, t.plan.points t j (own' t (0 + shift v) δ j) false =
      vanishing t.committee j • MoulinMajority.cut (t.plan.count t false) v := by
    intro j hj
    have hjs : j ∈ t.dealtTo false := List.mem_toFinset.1 (core_sub t false hj)
    rw [points_congr t t.plan j (hhon j) (hhand j), (hpts j (hC' j)).2 hjs,
      points_zeroK t t.plan j _ (hzero j) (fun _ _ => rfl) false, zero_add, hland]
  have hsub : t.core false ⊆ G.members t.committee := fun j hj =>
    ht.1 (((Find.seats_facts hG ht hn).2.2.2.2 false).2.2.2.1 j (List.mem_toFinset.1 (core_sub t false hj)))
  simp only [Find.totals]
  rw [through_congr' G.point hpt, through_Z_smul hG hsub (Find.core_card hG ht hn false).ge]
  simp [MoulinMajority.cut, hlt, v]

variable {T : Table G} (hT : Plain T) (t : Task G) (δ : Row → ℕ → Pair)
include hT

theorem Plain.point (i j : Party G) : T i j (.point true) = 0 := hT i j _ (by simp) (by simp)
theorem Plain.deal (i j : Party G) : T i j (.deal true) = 0 := hT i j _ (by simp) (by simp)

theorem Plain.curve (i : Party G) (h : Bool → Party G → Vals) (d : ℕ → Pair) (x : ℕ) :
    (⟨fun l => (T i l, T l i), h, d⟩ : PartyState G).curve t i true x = 0 := by
  simp [PartyState.curve, through, hT.point, nth_zero']

theorem Plain.kept (j : Party G) : t.plan.points t j (own' t T δ j) true = 0 := by
  have hh : ∀ i, (own' t T δ j).received true i = 0 := fun i => by
    show t.plan.entry t i ⟨fun l => (T i l, T l i), 0, 0⟩ true j = 0
    unfold Plan.entry
    split_ifs
    · rw [hT.curve t i]; funext n; simp [hT.deal, nth_zero', MoulinMajority.cut]
    · rfl
  unfold Plan.points
  split_ifs
  · have e : (fun i => if i = j then (own' t T δ j).curve t j true (G.point j) else if t.Unseeded true i j then
        (own' t T δ j).received true i - nth (((own' t T δ j).streams i).2 (.deal true))
        else nth (((own' t T δ j).streams i).2 (.point true))) = fun _ => (0 : Vals) := by
      funext i
      split_ifs
      · exact hT.curve t j _ _ _
      · rw [hh]; show 0 - nth (T i j (.deal true)) = 0; rw [hT.deal, nth_zero', sub_zero]
      · show nth (T i j (.point true)) = 0; rw [hT.point, nth_zero']
    rw [e]; exact outputs_zero t t.plan true _
  · rfl

theorem Plain.pad (j : Party G) (s : Finset (Party G)) : padOver j s (own' t T δ j).streams .rounding = 0 := by
  have h : ∀ i j, T i j .rounding = 0 := fun i j => hT i j _ (by simp) (by simp)
  simp [padOver, own', ownOf, h, nth_zero']

theorem Plain.field (j : Party G) (hk : t.slots = 0 := by first | rfl | assumption) : t.plan.roundingMessage t j (own' t T (fun _ => 0) j) = 0 := by
  have hr : t.plan.weightedMask t j (own' t T (fun _ => 0) j) = 0 := by rw [Plan.weightedMask, Plan.cx_plain hk, hT.kept, smul_zero]
  have hs : t.plan.additiveShare t j (own' t T (fun _ => 0) j) = 0 := funext fun n => by
    rw [Plan.additiveShare, hr, hT.pad]; simp
  have hd : (own' t T (fun _ => 0) j).dither = 0 := by simp [own', ownOf, dithOf]
  have hy : ∀ c, t.plan.roundedShare t j (own' t T (fun _ => 0) j) c = 0 := fun c => by
    rw [Plan.roundedShare, hs, hd, rounded]
    exact (zero_add _).trans (Chain.residue_zero _)
  unfold Plan.roundingMessage
  split_ifs
  · simp only [hy, hr, hT.pad]
    funext n
    simp [MoulinMajority.cut, ofQ, flat, nth]
  · rfl
end MoulinHelped.Witness.More
