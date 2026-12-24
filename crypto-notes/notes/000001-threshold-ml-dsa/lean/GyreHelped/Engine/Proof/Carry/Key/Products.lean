import GyreHelped.Engine.Proof.Carry.Key.ProdShows
/-! # Batch 2 hides, on split views too

The map in a triangle: each mask of batch 2 moves by `Z_{C'}` times the lane of its product's change, each cover of the first take by
the rest, and the check's tape and covers as the check's half of Hides moves them. Before the round has opened, a helper sends
nothing or the round, whose values less covers stay; after it, the batch sends what its check sends. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

namespace KeyProd
variable {p : Setup} {L : Layer.LockField}

/-! ## What a helper sends -/

/-- After the dealing, the take and the round, a batch sends what its check sends, on the covers of its second take. -/
theorem sends_check {α : Type} (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (n : ℕ) (τ τ' : ℕ → Fq)
    (log : List (Show Fq × (Fin g.κ → Fq))) (a : α) (c : Plan g.κ Fq α) (cv : ℕ → ℕ → Fq) (A W : List (Input g.κ))
    (hA : takesIn A = 1) (h : c.run (A ++ W) = (check g pub n τ τ' log (.pass a)).run W) :
    Hide.sends c cv (A ++ W) = Hide.sends (check g pub n τ τ' log (.pass a)) (fun _ u => cv 1 u) W := by
  unfold Hide.sends
  rw [h]
  cases e : (check g pub n τ τ' log (.pass a)).run W with
  | «show» v k =>
    obtain ⟨h1, h2⟩ := Hide.check_show_takes g pub n τ τ' log a e
    simp only [Hide.takesIn_append, hA, h1, Hide.coversUsed_append_of_taken A W h2]
  | _ => rfl

section Sends
variable (sl : Key.Slots L)
/-- Batch 2 at a helper, where the caps let it run: the dealing, the take, the round and the check. -/
theorem batchTwo_eq (j : Fin p.M) (K : Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (B : Fin 256 → Fin sl.d → Fq) (τ τ' : ℕ → Fq)
    (hc : ¬ 2 ^ 24 < p.N * 256 * sl.d + p.N * 256 * sl.d) :
    ∃ res : List (Fin 1 → Fq) → Fin p.N → Fin 256 → Fin sl.d → Fq, batchTwo sl j K B τ τ' =
      .deal (p.N * 256 * sl.d) (p.N * 256 * sl.d) (.take (.show (maskedShows sl p.N K B τ) fun o =>
        check (Key.geo p.M p.h) (At 1 (helperPt j)) (p.N * 256 * sl.d) τ τ' ((maskedShows sl p.N K B τ).zip o) (.pass (res o)))) := by
  obtain ⟨res, e⟩ := products_eq sl p.N (pubAt j) K B τ
  refine ⟨res, ?_⟩
  unfold batchTwo batch
  rw [if_neg hc, e]
  rfl
theorem batchTwo_stop (j : Fin p.M) (K : Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (B : Fin 256 → Fin sl.d → Fq) (τ τ' : ℕ → Fq)
    (hc : 2 ^ 24 < p.N * 256 * sl.d + p.N * 256 * sl.d) : batchTwo sl j K B τ τ' = .stop := by
  unfold batchTwo batch
  rw [if_pos hc]
end Sends

theorem sends_of_stop {κ : ℕ} {α : Type} {c : Plan κ Fq α} {W : List (Input κ)} (h : c.run W = .stop) (cv : ℕ → ℕ → Fq) :
    Hide.sends c cv W = [] := by
  unfold Hide.sends
  rw [h]
/-- A plan that deals, takes and asks a round of `n` shows sends, at a view that does not pass the round, nothing or the round. -/
theorem sends_before {α : Type} {r n : ℕ} {v : List (Show Fq)} {k : List (Fin 1 → Fq) → Plan 1 Fq α} (cv : ℕ → ℕ → Fq)
    (hv : v.length = n) {W : List (Input 1)} (hW : ¬ ∃ o W', o.length = n ∧ W = .dealt :: .taken :: .shown o :: W') :
    Hide.sends (.deal r n (.take (.show v k))) cv W =
      if W = [.dealt, .taken] then v.mapIdx fun i y => y.value - cv 0 i else [] := by
  have stop : ∀ W₀ : List (Input 1), W₀ ≠ [.dealt, .taken] → (Plan.deal r n (.take (.show v k))).run W₀ = .stop →
      Hide.sends (.deal r n (.take (.show v k))) cv W₀ =
        if W₀ = [.dealt, .taken] then v.mapIdx fun i y => y.value - cv 0 i else [] := fun W₀ h1 h2 => by
    rw [if_neg h1, sends_of_stop h2]
  rcases W with _ | ⟨a, W⟩
  · rw [if_neg (by simp)]; rfl
  by_cases ha : a = .dealt
  swap
  · refine stop _ (by simp [ha]) ?_
    cases a <;> first | exact absurd rfl ha | exact Plan.run_stop W
  subst ha
  rcases W with _ | ⟨b, W⟩
  · rw [if_neg (by simp)]; rfl
  by_cases hb : b = .taken
  swap
  · refine stop _ (by simp [hb]) ?_
    cases b <;> first | exact absurd rfl hb | exact Plan.run_stop W
  subst hb
  rcases W with _ | ⟨c, W⟩
  · rw [if_pos rfl]
    simp [Hide.sends, Plan.run, Plan.after, takesIn, coversUsed]
  refine stop _ (by simp) ?_
  cases c with
  | shown o =>
    have ho : ¬ o.length = v.length := fun h => hW ⟨o, W, h.trans hv, rfl⟩
    show (if o.length = v.length then k o else .stop).run W = .stop
    rw [if_neg ho, Plan.run_stop]
  | _ => exact Plan.run_stop W
end KeyProd
open KeyProd

/-- **Batch 2 hides, on split views too**, from the check's half of Hides. -/
theorem hidesProducts (hH : Hide.CheckHalf) : HidesProducts := by
  intro p L sl U K ΔK B ΔB hp hE hC hA
  have hg := geo_ok hp
  let log (τ : Fin p.M → ℕ → Fq) (j : Fin p.M) : List (Show Fq × (Fin 1 → Fq)) :=
    (maskedShows sl p.N (K j) (B j) (τ j)).zip (roundOf (p.N * 256 * sl.d) (U j))
  have hlen : ∀ τ j, (log τ j).length = p.N * 256 * sl.d := fun τ j => by
    simp only [log, List.length_zip, length_maskedShows, length_roundOf, min_self]
  have hfst : ∀ τ j, (log τ j).map (·.1) = maskedShows sl p.N (K j) (B j) (τ j) := fun τ j =>
    List.map_fst_zip (by rw [length_maskedShows, length_roundOf])
  have hex := fun τ : Fin p.M → ℕ → Fq => hH (Key.geo p.M p.h) p.Ch p.C' (p.N * 256 * sl.d)
    (fun j => checkOf (p.N * 256 * sl.d) (U j)) (log τ) (showMoves sl K ΔK B ΔB)
    (fun u => liftAt p (prodGap sl K ΔK B ΔB u)) τ (α := Fin p.N → Fin 256 → Fin sl.d → Fq) hg (Ch_subset p)
    (Key.card_C' p hp) (echoBound_checkOf hE) (coinBound_checkOf hE hC hA) (showMoves_low sl K ΔK B ΔB hp)
    (fun u => liftAt_low hp _)
    (fun j _ => by
      have := congrArg (List.map fun y : Show Fq => y.pairs.length) (hfst τ j)
      rw [List.map_map, pairs_maskedShows] at this
      rw [showMoves, pairs_maskedShows]
      exact this)
    (fun t ht => by
      have ht' : t < p.N * 256 * sl.d := by rwa [length_showMoves] at ht
      have e : (fun j => if j ∈ p.Ch then (0 : Fq) else
          (Hide.moveShow (helperPt j) ((log τ j).getD t (⟨[], 0⟩, 0)).1 ((showMoves sl K ΔK B ΔB).getD t ⟨[], 0⟩)).value -
            ((log τ j).getD t (⟨[], 0⟩, 0)).1.value) = fun j => coverMove sl K ΔK B ΔB j t := by
        funext j
        split_ifs with hj
        · exact ((coverMove_cover sl K ΔK B ΔB hp t).1 j hj).symm
        · have e1 : ((log τ j).getD t (⟨[], 0⟩, 0)).1 =
              (maskedShows sl p.N (K j) (B j) (τ j))[t]'(by rw [length_maskedShows]; exact ht') := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact ht'), Option.getD_some]
            simp only [log, List.getElem_zip]
          rw [e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, move_at sl K ΔK B ΔB hp j (τ j) ht',
            value_moved sl K ΔK B ΔB hj (τ j) ht', add_sub_cancel_left]
      rw [e]
      exact (coverMove_cover sl K ΔK B ΔB hp t).2)
  choose A hA1 hA2 hA3 hA4 hA5 using hex
  rw [pairs_showMoves] at hA3 hA4
  refine ⟨Hide.tri (fun j u => zAt p j * prodGap sl K ΔK B ΔB u) (fun _ => coverMove sl K ΔK B ΔB) A, fun x => rfl,
    fun x => ⟨fun u => ?_, fun u => ?_, fun k u => ?_, fun j u hu => ?_, fun j u hu => ?_, fun j u hu => ?_,
      fun j u hu => ?_, fun j k u hk => ?_⟩, fun x j hj W hW => ?_⟩
  · exact ⟨liftAt p (prodGap sl K ΔK B ΔB u), liftAt_low hp _, fun j => by rw [liftAt_eval hp]; rfl⟩
  · obtain ⟨T, h1, h2⟩ := hA1 x.1 (Hide.checkPart x)
    exact ⟨T u, h1 u, fun j => by rw [Hide.tri_tape, h2]; rfl⟩
  · by_cases h0 : k = 0
    · subst h0
      simp only [Hide.tri_cover0, add_sub_cancel_left]
      exact coverMove_cover sl K ΔK B ΔB hp u
    by_cases h1 : k = 1
    · subst h1
      exact hA2 x.1 (Hide.checkPart x) u
    · simp only [Hide.tri_cover _ _ _ x _ h0 h1, sub_self]
      exact ⟨fun _ _ => rfl, map_zero _⟩
  · rw [Hide.tri_fst, Pi.add_apply, Pi.add_apply, prodGap_past sl K ΔK B ΔB ((le_filled hg _).trans hu), mul_zero, add_zero]
  · rw [Hide.tri_tape]
    exact hA3 x.1 (Hide.checkPart x) j u ((le_filled hg _).trans hu)
  · rw [Hide.tri_cover0, coverMove_past sl K ΔK B ΔB j ((le_filled hg _).trans hu), add_zero]
  · rw [Hide.tri_cover1]
    exact hA4 x.1 (Hide.checkPart x) j u ((le_filled hg _).trans hu)
  · exact Hide.tri_cover _ _ _ x j (by omega) (by omega) u
  by_cases hc : 2 ^ 24 < p.N * 256 * sl.d + p.N * 256 * sl.d
  · rw [batchTwo_stop sl j _ _ _ _ hc, batchTwo_stop sl j _ _ _ _ hc, sends_of_stop (Plan.run_stop W),
      sends_of_stop (Plan.run_stop W)]
  set y := Hide.tri (fun j u => zAt p j * prodGap sl K ΔK B ΔB u) (fun _ => coverMove sl K ΔK B ΔB) A x with hy
  have e1 : y.1 j = fun v => x.1 j v + zAt p j * prodGap sl K ΔK B ΔB v := rfl
  obtain ⟨res, e⟩ := batchTwo_eq sl j (K j) (B j) (x.1 j) (x.2.1 j) hc
  obtain ⟨res', e'⟩ := batchTwo_eq sl j (K j + zAt p j • ΔK) (B j + zAt p j • ΔB) (y.1 j) (y.2.1 j) hc
  by_cases hr : ∃ o W', o.length = p.N * 256 * sl.d ∧ W = .dealt :: .taken :: .shown o :: W'
  · obtain ⟨o, W', ho, rfl⟩ := hr
    obtain ⟨hW', hro⟩ := prefix_checkOf ho hW
    have h5 := (hA5 x.1 (Hide.checkPart x) (fun _ => res o) (fun _ => res' o) j hj W' hW').2
    have el : (log x.1 j).zipWith (fun z s => (Hide.moveShow (helperPt j) z.1 s, z.2)) (showMoves sl K ΔK B ΔB) =
        (maskedShows sl p.N (K j + zAt p j • ΔK) (B j + zAt p j • ΔB) (y.1 j)).zip o := by
      refine List.ext_getElem (by simp only [List.length_zipWith, List.length_zip, hlen, length_showMoves, length_maskedShows,
        ho]) fun u h1 h2 => ?_
      have hu : u < p.N * 256 * sl.d := by simpa only [List.length_zip, length_maskedShows, ho, min_self] using h2
      simp only [log, List.getElem_zipWith, List.getElem_zip, hro]
      rw [move_at sl K ΔK B ΔB hp j (x.1 j) hu]
      rfl
    have et : (fun u => x.1 j u + (liftAt p (prodGap sl K ΔK B ΔB u)).eval (helperPt j)) = y.1 j :=
      funext fun u => by rw [liftAt_eval hp]; rfl
    rw [el, et] at h5
    simp only [log, hro] at h5
    have s1 := sends_check (Key.geo p.M p.h) (At 1 (helperPt j)) (p.N * 256 * sl.d) (x.1 j) (x.2.1 j)
      ((maskedShows sl p.N (K j) (B j) (x.1 j)).zip o) (res o) (batchTwo sl j (K j) (B j) (x.1 j) (x.2.1 j)) (x.2.2 j)
      [.dealt, .taken, .shown o] W' (by simp [takesIn]) (by
        rw [e]
        show (if o.length = _ then _ else Plan.stop).run W' = _
        rw [if_pos (by rw [length_maskedShows]; exact ho)])
    have s2 := sends_check (Key.geo p.M p.h) (At 1 (helperPt j)) (p.N * 256 * sl.d) (y.1 j) (y.2.1 j)
      ((maskedShows sl p.N (K j + zAt p j • ΔK) (B j + zAt p j • ΔB) (y.1 j)).zip o) (res' o)
      (batchTwo sl j (K j + zAt p j • ΔK) (B j + zAt p j • ΔB) (y.1 j) (y.2.1 j)) (y.2.2 j)
      [.dealt, .taken, .shown o] W' (by simp [takesIn]) (by
        rw [e']
        show (if o.length = _ then _ else Plan.stop).run W' = _
        rw [if_pos (by rw [length_maskedShows]; exact ho)])
    exact s1.trans (h5.trans s2.symm)
  · rw [e, e', sends_before _ (length_maskedShows _ _ _ _ _) hr, sends_before _ (length_maskedShows _ _ _ _ _) hr]
    split_ifs
    · refine List.ext_getElem (by simp only [List.length_mapIdx, length_maskedShows]) fun u h1 h2 => ?_
      have hu : u < p.N * 256 * sl.d := by simpa only [List.length_mapIdx, length_maskedShows] using h1
      simp only [List.getElem_mapIdx, e1]
      rw [value_moved sl K ΔK B ΔB hj (x.1 j) hu, hy, Hide.tri_cover0]
      ring
    · rfl
end GyreHelped.Engine
