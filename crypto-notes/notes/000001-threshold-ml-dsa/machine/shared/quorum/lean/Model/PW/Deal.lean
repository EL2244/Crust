import Model.PW.DealC
import Model.PW.DealD
/-! The draw at ready, in other coordinates. -/
namespace E2E.PW
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist PF2 E2E.PF Dl
attribute [local instance] Semiring.natCast Ring.intCast

theorem Dl.kit_rng {er : Nat → KitDraw} (h : (draws kitDraw kit0 128).Supp er) {t : Nat} (ht : t < 128) (s : Nat) : (er t).r s < 16291530649 := by
  unfold draws at h
  have := prodF_at h t
  rw [if_pos (List.mem_range.2 ht)] at this
  exact er_supp this s
attribute [local irreducible] unifT unifNat draws iid xiAt rowAt
theorem Dl.fits (k : FKey) {B : HBat} {V : Views} (hV : V.Ok B) (x : Base) (hx : (draws kitDraw kit0 128).Supp x.1) (κ : Nat → List FP)
    (c : Nat × Nat → Cell) : Fits k (glue B x) V (setS (min nPh (V.vt.length / 3)) (fun n => (x.2.1 n : FP)) κ)
      (setE V.vt x.1 (setR B.H (truth k (glue B x) V) c)) where
  rng t ht s := by
    have e : (glue B x).d.nonceKit t = x.1 t := if_pos (show t < nKit B.K from ht)
    rw [e]; exact kit_rng hx (by omega) s
  ph p hp := by
    have p32 : p < 32 := by have := Nat.min_le_left nPh (V.vt.length / 3); have : nPh = 24 := rfl; omega
    have e : setE V.vt x.1 (setR B.H (truth k (glue B x) V) c) (p, 1) = setR B.H (truth k (glue B x) V) c (p, 1) := if_neg fun h => by
      obtain ⟨_, _, e⟩ := List.mem_map.1 h; exact absurd (congrArg Prod.snd e) (by decide : ¬ (0 : Nat) = 1)
    have t : ∀ i ∈ B.H, ∀ l ∈ B.H, ∀ n, n < 60 → (setR B.H (truth k (glue B x) V) c (p, 1)).T i l n = truth k (glue B x) V p i l n :=
      fun i hi l hl n hn => if_pos ⟨⟨p32, rfl, hi, hl⟩, hn⟩
    refine ⟨if_pos hp, ?_, fun i hi n hn => ?_⟩
    · unfold setE
      rw [if_pos (List.mem_map.2 ⟨p, List.mem_range.2 (by omega), rfl⟩)]
      refine List.map_congr_left fun t m => ?_
      have := (hV.vt.2 t (third_idx hV.vt.1 m).1).1
      simp only [glue, this, if_true]
    · rw [e]
      exact ⟨(t i hi i hi n hn).trans (if_pos rfl), fun l hl ne => (t i hi l hl n hn).trans (if_neg ne)⟩

attribute [local irreducible] truth in
theorem dealt : StDeal := fun k B V hB hV f f' h => by
  have q := nKit_le (K := B.K)
  have hv : ∀ t ∈ V.vt, t < 128 := fun t m => by have := (hV.vt.2 t m).1; omega
  have l : V.vt.length ≤ nKit B.K := by
    have := hV.vt.1.length_le_of_subset (l₂ := List.range (nKit B.K)) fun t m => List.mem_range.2 (hV.vt.2 t m).1
    rwa [List.length_range] at this
  have nv : min nPh (V.vt.length / 3) ≤ 32 := by have := Nat.min_le_right nPh (V.vt.length / 3); omega
  have e : (keyTab.E fun κ => cells.E (f' κ)) =
      (draws kitDraw kit0 128).E fun er => keyTab.E fun κ => cells.E fun c => f' κ (setE V.vt er c) :=
    (E_congr _ fun κ => (stepC hV.vt.1 hv (by omega) (f' κ)).symm.trans (E_comm _ _ _)).trans (E_comm _ _ _)
  refine Rat.le_trans ?_ (le_of_eq' e.symm)
  rw [E_base]
  refine E_mono_supp fun er he => ?_
  rw [← stepB nv fun κ => cells.E fun c => f' κ (setE V.vt er c)]
  refine E_mono _ fun ex => ?_
  rw [← E_one keyTab_mass ((unifT (Ix → FP)).E fun lt => f (er, ex, lt))]
  refine E_mono _ fun κ => ?_
  refine Rat.le_trans (E_mono _ fun lt => ?_) (le_of_eq' (stepA k (B := glue B (er, ex, fun _ => 0)) V hB.2.2.1 hB.2.2.2
    fun c => f' (setS (min nPh (V.vt.length / 3)) (fun n => (ex n : FP)) κ) (setE V.vt er c)))
  rw [← E_one cells_mass (f (er, ex, lt))]
  exact E_mono _ fun c => h _ _ _ (fits k hV (er, ex, lt) he κ c)

end E2E.PW
