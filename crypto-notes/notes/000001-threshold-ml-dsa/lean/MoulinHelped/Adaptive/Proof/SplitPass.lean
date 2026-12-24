import MoulinHelped.Adaptive.Proof.SplitKin
/-! # The first commit in a session takes a family to a mixture of families -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags
open scoped ENNReal
attribute [local irreducible] Check.instFintypeF4 instFintypeF8
variable {G : Setup} {g : Oracles} {s : State G} {Γ : Ghost G} {w w₀ : World G} {ds : List (Due G)} {I : SessionId G} {W : Noise G → Prop}
  {a : PrepRun G} {κ : PrepResult G} {C : Crowd G} {of : ℕ} {mk : Prop}

/-- The draws for the new session move no key of an older test. -/
theorem key_place (hG : G.Ok) (good : Good s Γ g w₀ ds) (new : mk → ∀ C ∈ crowds s w₀ ds, (∃ ρ, C.t = .keygen ρ) → C.of ≠ of)
    (n : Noise G) (x : Loc) (hC : C ∈ crowds s w₀ ds) (T : Tests C) (k : Fin 8) (hk : 6 ≤ k.val) :
    nth (place ds.length of mk n x) C.keyNo k = nth n C.keyNo k := by
  rcases e : C.t with ρ | _ | ⟨S, key, ρ⟩
  · rw [nth_place, if_neg fun c => c.2.elim (fun c => by omega) fun c => new c.1 C hC ⟨ρ, e⟩ (by simpa only [Crowd.keyNo, e] using c.2.2)]
  · exact absurd (by rw [e]) T
  · obtain ⟨i, hi⟩ := honest_nonempty hG (crowd_facts good.well.tidy hC).1
    obtain ⟨y, hy, -⟩ := (holds_key good.well hC (.inr ⟨ρ, e⟩)).2.2 i hi
    obtain ⟨-, C₀, h₀, m⟩ := pin_rec hG good.well hy
    simp only [Crowd.keyNo, e]
    rw [nth_place, if_neg fun c => c.2.elim (fun c => by omega) fun c => new c.1 C₀ h₀ m.make (m.of.trans c.2.2)]
variable (hG : G.Ok) (fine : Fine g ⟨s, Γ, w₀, ds, W⟩) (ps : (virt w₀ s).Passing s.takes (virt w s) a κ I) (same : w.committed = w₀.committed)
  (hn : w₀.committed.lookup I = none) (sd : w.Sound Task.plan a.transcript)
include hG fine ps same hn sd in
theorem couples : Couples s Γ w a κ (w.ideal a κ) := by
  have good : Good s Γ g w₀ ds := fine.good
  obtain ⟨pays, rid, -, -, fit⟩ := pass_facts firsts_holds hG good ps hn
  have ok : a.transcript.task.Ok := pays.ok
  have nz := good.length same ▸ good.unnoted
  rcases ht : a.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · exact couples_make hG ok ht nz (fit sd (by rw [ht]; rfl))
  · exact couples_batch ht _
  · refine couples_hand hG ok ht nz (rid.trans ps.run.2.2.symm) ?_
    have V := (pass_ready kept_holds hG good ps same hn sd 0 0).well
    have ct : (fresh w (w.due a κ s) (w.added a κ 0 0)).t = .reshare S key ρ := by rw [fresh_t, ht]; rfl
    obtain ⟨i, hi⟩ := honest_nonempty hG (ct.symm ▸ ht ▸ ok : (fresh w (w.due a κ s) (w.added a κ 0 0)).t.Ok)
    obtain ⟨y, hy, -⟩ := (holds_key V (good.fresh_mem same) (.inr ⟨ρ, ct⟩)).2.2 i hi
    exact based_of_rec hG good hy
include hG fine same in
theorem fine_with (logs : Logs) {Γ' : Ghost G} {v D} (good' : Good s Γ' g (w.with I v) (ds ++ [D])) :
    Fine g ⟨s, Γ', w.with I v, ds ++ [D], W⟩ := by
  have good : Good s Γ g w₀ ds := fine.good
  have len := good.length same
  have cs := good.crowds_with (I := I) (v := v) (D := D) same
  have up {C} (hC : C ∈ crowds s w₀ ds) : C ∈ crowds s (w.with I v) (ds ++ [D]) := cs ▸ List.mem_append_left _ hC
  have vw : virt (w.with I v) s = (virt w s).with I v := virt_with (len ▸ good.unnoted)
  refine ⟨⟨good', ?_, fun n n' h => fine.weighed.keys n n' fun C hC => h C (up hC), fine.weighed.mass.trans ?_⟩,
    fun C hC T k hk dr => ?_⟩
  · show Logged s ((virt (w.with I v) s).crowds (ds ++ [D]))
    rw [vw]
    exact (logs G g (virt w₀ s) s ds hG good.well fine.logged).2.2.1 (virt w s) I v D (vw ▸ good'.well) (virt_passed same s)
  · have sub (k : ℕ) : #{no ∈ range ds.length | (drew s no k).isSome} ≤ #{no ∈ range (ds ++ [D]).length | (drew s no k).isSome} :=
      card_le_card (filter_subset_filter _ (range_subset_range.2 (by simp)))
    exact ENNReal.div_le_div_right (Nat.cast_le.2 (add_le_add (sub 4) (sub 5))) _
  · rcases List.mem_append.1 (cs ▸ hC : C ∈ crowds s w₀ ds ++ [fresh w D v]) with h | h
    · exact fine.told C h T k hk dr
    · rw [List.mem_singleton.1 h, show (fresh w D v).no = ds.length from len.symm] at dr
      have := good.none_new (k := k) (by have := (mem_Icc.1 hk).1; omega)
      exact absurd (this ▸ dr : (none : Option Vals).isSome) nofun
omit [Bad] in
theorem mean_if {α : Type} (p : PMF α) (q : Prop) [Decidable q] (φ : α → ℝ≥0∞) :
    (if q then avg p φ else 0) = avg p fun x => if q then φ x else 0 := by
  split_ifs
  exacts [rfl, (Up.mean_const ..).symm]
theorem passes_of (logs : Logs) : Passes' := by
  rintro G g ⟨s, Γ, w₀, ds, W⟩ w a κ I Φ Φ' hG fine ps same hn sd ds' h go
  have good : Good s Γ g w₀ ds := fine.good
  obtain ⟨st, pre, r₁, r₂, K, H⟩ := couples hG fine ps same hn sd
  obtain ⟨-, -, lt, -⟩ := pass_facts firsts_holds hG good ps hn
  have len := good.length same
  have R := pass_ready kept_holds hG good ps same hn sd
  have new := fun m => (new_key good same (R 0 0).well lt m).1
  have kn := fun m => (new_key good same (R 0 0).well lt m).2
  have lc := loc_eq (a := a) (κ := κ) good same
  generalize (fresh w (w.due a κ s) 0).keyNo = of at new kn lc
  have mp := good.member_place hG same new
  have wp (n x) : W (place ds.length of (∃ ρ, a.transcript.task = .keygen ρ) n x) ↔ W n :=
    (fine.weighed.keys n _ fun C hC T _ c hc => key_place hG good new n x hC T c hc).symm
  let A (Φ : Z3 G → ℝ≥0∞) (n : Noise G) (y π) := if W n then Φ ((member s Γ w ds n).1.with I (w.added a κ (a.transcript.task.untagged y) π +
    Tags.coinOf a.transcript.task st (fetch ds.length of n 5) + pre y (Tags.trim (a.transcript.task.receivers = ∅) (fetch ds.length of n))),
      (member s Γ w ds n).2) else 0
  have step (y) (hy : y ∈ (w.ideal a κ).support) (π) : avg (unif (Noise G)) (fun n => A Φ n y π) ≤ avg (unif (Noise G)) fun n => A Φ' n y π := by
    have V := (R (a.transcript.task.untagged y) π).well
    obtain ⟨g', -⟩ := good.with same V lt ps.grows.parted (H y hy π).1 (by rw [len]; exact (H y hy π).2)
    have := h _ _ (fine_with hG fine same logs g') (R _ π)
    simp only [Kin.mean, Kin.at, ds', good.member_with same, coin_eq good ps same V _ _ _ _ of, lc] at this
    exact this
  have law (Φ : Z3 G → ℝ≥0∞) : Kin.mean ⟨s, Γ, w, ds, W⟩ (go Φ) =
      avg (w.ideal a κ) fun y => avg (unif (Table G)) fun π => avg (unif (Noise G)) fun n => A Φ n y π :=
    calc _ = avg (unif (Noise G)) fun n => avg (unif Loc) fun x => avg (w.ideal a κ) fun y => avg (unif (Table G)) fun π =>
          A Φ (place ds.length of (∃ ρ, a.transcript.task = .keygen ρ) n x) y π := by
          refine Up.mean_congr _ fun n _ => ?_
          simp only [A, mp, fetch_place lt kn, wp, ← mean_if]
          exact if_congr Iff.rfl (K.real (fetch ds.length of n) fun v => Φ ((member s Γ w ds n).1.with I v, (member s Γ w ds n).2)) rfl
      _ = _ := by
          rw [mean_place fun n => avg (w.ideal a κ) fun y => avg (unif (Table G)) fun π => A Φ n y π, Up.mean_comm]
          exact Up.mean_congr _ fun y _ => Up.mean_comm ..
  exact (law Φ).trans_le ((Up.mean_mono _ fun y hy => Up.mean_mono _ fun π _ => step y hy π).trans_eq (law Φ').symm)
end MoulinHelped.Adaptive.Rift
