import MoulinMajority.Sealed.Identify.Proof.BatchPlan
import MoulinMajority.Proof.Correct.Top
import MoulinMajority.Proof.Packed.ShapeAll
import MoulinMajority.Live.Proof.Values
/-! # At a sound commit point the values at 0 follow the program of the batch -/
open Moulin Moulin.Proof MoulinMajority.Packed MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Sealed.Identify.Shape
open Classical Finset Shared.Games Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {c τ : ℕ}

theorem affine_sum {ι : Type} (x : Affine) (S : Finset ι) (u : ι → Fp) (p : ι → Dealt) (one : ∑ j ∈ S, u j = 1) :
    x (∑ j ∈ S, u j • p j) = ∑ j ∈ S, u j * x (p j) := by
  have e (v : Dealt) : x v = x.linear v + x 0 := congrFun (AffineMap.decomp x) v
  rw [e, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [show ∑ j ∈ S, u j * x (p j) = ∑ j ∈ S, u j * (x.linear (p j) + x 0) from sum_congr rfl fun j _ => by rw [← e]]
  simp only [mul_add, sum_add_distrib, ← sum_mul, one, one_mul]
variable (hG : G.Ok) (hw : w.Sane Task.plan) (hc : w.runs[c]? = some a) (hκ : a.result = some κ) {S key K} (ht : a.transcript.task = .batch S key K)
include hG hw hc hκ ht
theorem totals_any (x : Output) (k : ℕ) : (w.secrets a κ x k).1 =
    ∑ j ∈ a.transcript.task.core true, (weight G.point (a.transcript.task.core true) j 0).1 * (κ.out j (w.holds a.transcript j) x k).1 := by
  have ok := (hw.runs c a hc).task.1
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  obtain ⟨h1, -, sub⟩ := total_fst hG ok hn (fun j => (w.peerRun a.transcript j).elim 0 fun b => κ.out j (w.own b)) x k
  rw [World.secrets, if_neg (by simp [hn]), h1]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨b, hb, -⟩ := passed G _ w hG (planned G hG) hw a (List.mem_of_getElem? hc) κ hκ j (sdiff_subset_sdiff subset_union_left (Subset.refl _) (sub hj))
  rw [World.holds, Option.mem_def.1 hb]; rfl
theorem totals_all (sound : w.Sound Task.plan a.transcript) :
    ∃ aim ∈ (w.redraw Task.plan a κ).support, ∀ x k, (aim x k).1 = (w.secrets a κ x k).1 := by
  have ok := (hw.runs c a hc).task.1
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  obtain ⟨h, hmin⟩ := Prog.lead_some hG a.transcript.task ok
  obtain ⟨δ, hδ⟩ := (each 32 fun _ => a.transcript.task.summed).support_nonempty
  have inn {E : Fresh → Prop} {x : Fresh} (hx : E x) : x ∈ (Common.given (unif Fresh) E).support := by
    rw [Common.given, dif_pos ⟨x, hx, PMF.mem_support_uniformOfFintype _⟩]
    exact (PMF.mem_support_filter_iff _).2 ⟨hx, PMF.mem_support_uniformOfFintype _⟩
  obtain ⟨-, one, -⟩ := total_fst hG ok hn 0 .keyMask 0
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨⟨out, seen, γ⟩, hy, e, -⟩ := plain_form hG hw hc hκ ht h0
    have F := planned G hG a.transcript.task ok h0
    have low : ∀ x k, MoulinMajority.Below (if · then (Task.plan a.transcript.task).kept else 0) (out.shared x k) := by
      have hy' := hy
      rw [Option.mem_def, Plan.trace] at hy'
      split_ifs at hy'
      exact (walk_last _ _ _ _ _ _ _ _ hy' (F.within _ _)).1
    have m : w.merge Task.plan a.transcript (fun b i => (w.dealt Task.plan a.transcript b i).1) = fun b n => (w.dealt Task.plan a.transcript b n).1 := by
      funext b n
      unfold World.merge
      split_ifs with hf
      · have c := F.counts
        have hn : n < 2 ^ 22 := by
          rw [ht] at c
          cases b <;> simp only [Plan.Free, ht, Plan.count, Bool.false_eq_true, if_false, if_true] at hf c <;> omega
        simp only [nth, dif_pos hn]
      · rfl
    rw [World.redraw, if_neg (not_not.2 h0), if_neg (not_not.2 hn), Option.mem_def.1 hy, hmin]
    refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨fun b i => (w.dealt Task.plan a.transcript b i).1, inn (by rw [m]; exact (sound.1 h0 hn).2 _ hy),
      (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2
        ⟨δ, hδ, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, fun x k => ?_⟩
    rw [totals_any hG hw hc hκ ht, e]
    dsimp only
    rw [m]
    simp only [Plan.ended, Plan.eval]
    rw [← affine_sum _ _ _ _ one]
    refine low x k _ _ fun b n lt => ?_
    cases b
    · exact absurd lt (Nat.not_lt_zero _)
    simp only [World.dealt, through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, World.points]
  · have pk : Ok a.transcript.task := ⟨hG, ok, h0⟩
    have hS := sizes G _ pk
    obtain ⟨-, go, -, e⟩ := (done_iff hG ok h0).1 (((hw.runs c a hc).kept κ).1 hκ)
    have m : merge a.transcript (values a.transcript.task (w.pointsK a.transcript)) (fun b i => values a.transcript.task (w.pointsK a.transcript) b i) =
        values a.transcript.task (w.pointsK a.transcript) := by
      funext b n
      unfold merge
      split_ifs with hf
      · simp only [nth, dif_pos (Redraw.free_lt hS (go 3 (by decide)) hf)]
      · rfl
    rw [World.redraw, if_pos h0, World.redrawK, hmin]
    refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨fun b i => values a.transcript.task (w.pointsK a.transcript) b i, inn (by rw [m]; exact (sound.2 h0).2),
      (PMF.mem_support_bind_iff ..).2 ⟨δ, hδ, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩, fun x k => ?_⟩
    rw [totals_any hG hw hc hκ ht, e]
    dsimp only
    rw [m]
    simp only [ended, eval]
    rw [← affine_sum _ _ _ _ one]
    refine (Packed.shapes G _ pk a.transcript.reply (go 3 (by decide))).outs x k _ _ fun n _ _ => ?_
    simp only [values, if_true, (core_true pk).1, through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul, World.pointsK]
omit hG hw hc hκ ht in
theorem shaped_congr {r : Row} {x y : OutputShares} {told} (e : ∀ u, u ≠ .key → u ≠ .pad → u ≠ .wideMask → ∀ k, (x u k).1 = (y u k).1) (h : Shaped r x told) :
    Shaped r y told := by
  obtain ⟨z, h⟩ := h
  refine ⟨z, fun τ t => ?_⟩
  have := h τ t
  simpa only [e (.nonce τ) nofun nofun nofun, e (.cross τ) nofun nofun nofun, e (.noise τ) nofun nofun nofun, e .keyMask nofun nofun nofun] using this
theorem secrets_shaped (sound : w.Sound Task.plan a.transcript) (few : ∀ τ, (κ.revealed τ).isSome → τ < 32) :
    Shaped a.transcript.task.row (w.secrets a κ) κ.revealed := by
  obtain ⟨aim, ha, e⟩ := totals_all hG hw hc hκ ht sound
  obtain ⟨h, hmin⟩ := Prog.lead_some hG a.transcript.task (hw.runs c a hc).task.1
  rw [programs G w hG hw.seen c a κ hc (hw.runs c a hc) hκ sound] at ha
  obtain ⟨m, z, δ, rfl⟩ := Live.ideal_support ht hmin ha
  refine shaped_congr (fun u _ _ _ k => e u k) ⟨z, fun τ t => ?_⟩
  have ho : (κ.revealed τ).isSome := Option.isSome_iff_ne_none.2 t
  obtain ⟨cross, -⟩ := Live.formed_aimL (w := w) (a := a) (h := h) (m := m) (z := z) (δ := δ) ho
  refine ⟨few τ ho, fun k _ => ?_, cross, ?_, fun j _ => ?_⟩
  · simp only [FirstBatch.aimL, ho, if_true]
  · simp only [FirstBatch.aimL, ho, if_true]; rfl
  · simp only [FirstBatch.aimL, ho, if_true, Nat.add_comm 1]; rfl
end MoulinMajority.Sealed.Identify.Shape
