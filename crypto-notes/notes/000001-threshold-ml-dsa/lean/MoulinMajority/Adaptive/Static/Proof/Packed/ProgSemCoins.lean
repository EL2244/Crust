-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ProgSemCoins`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgSemFour
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeB3
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V : Dealt}

theorem length_claimsAt (hs : Shaped t γ) : (∀ n ∈ Icc 4 10, (claimsAt t n).length = zeroed t n) ∧
    (claimsAt t 11).length = 244 * attemptGroups t := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have hn' := mem_Icc.1 hn
    have := hs.lengths.1 n (mem_Icc.2 (by omega))
    rw [showsAt, if_neg (by omega), if_pos (by omega), less, openedIn, if_neg (by omega)] at this
    simp only [leading, List.length_append, List.length_map, List.length_range, List.length_zipIdx] at this
    omega
  · have := hs.lengths.1 11 (by decide)
    rw [showsAt, if_neg (by decide), if_neg (by decide), List.length_map, openedIn, if_pos rfl] at this
    rw [this]; show 0 + 2 * attemptGroups t + 242 * attemptGroups t = _; omega
theorem truthAt_get {n j : ℕ} (hj : j < (claimsAt t n).length) (s : ℕ) :
    truthAt t V n j s = (claimsAt t n)[j].truth (atSlot t V s) := by
  rw [truthAt, List.getElem?_eq_getElem hj]; rfl
theorem mask_eleven (hk : Kinds t) {j : ℕ} (hj : j < (claimsAt t 11).length) :
    (claimsAt t 11)[j].mask = if j < 2 * attemptGroups t then none else some true := by
  have e := congrArg (·[j]?) hk.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at e
  have len := congrArg List.length hk.2
  simp only [List.length_map, List.length_append, List.length_replicate] at len
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate, if_pos h] at e
    exact Option.some.inj e
  · rw [List.getElem?_append_right (by simpa using h), List.getElem?_replicate, if_pos (by simp; omega)] at e
    exact Option.some.inj e
variable (hs : Shaped t γ) (hk : Kinds t) (hM : Masked t γ V) {s : ℕ} (hst : s < t.slots)
include hs hk hM hst
theorem sem_step {n : ℕ} (hn : n < 7) {last : List (List Fp) → Prop → Coins → Prop} (h : (prog t n).Sem (atSlot t V s) last) :
    ∃ y, (prog t (n + 1)).Sem (atSlot t V s) fun ys P b => last (y :: ys) P b := by
  obtain ⟨k, e⟩ := hs.steps n (by omega)
  have mem : n + 4 ∈ Icc 4 10 := mem_Icc.2 (by omega)
  have next : prog t (n + 1) = k ((List.range (claimsAt t (n + 4)).length).map fun j => (0, out t (n + 4) j)) := by
    rw [prog, e]
  rw [e] at h
  have meets : List.Forall₂ (MeetsAt (atSlot t V s)) (claimsAt t (n + 4))
      ((List.range (claimsAt t (n + 4)).length).map fun j => (0, out t (n + 4) j)) := by
    refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    refine ⟨fun e' => ?_, fun _ => ?_⟩
    · rw [hk.1 _ mem _ (List.getElem_mem h1)] at e'; cases e'
    · rw [← truthAt_get h1]
      exact (hM.masked _ mem i ((length_claimsAt hs).1 _ mem ▸ h1) s hst).symm
  refine ⟨((List.range (claimsAt t (n + 4)).length).map fun j => ((0 : Fp), out t (n + 4) j)).map (·.1),
    next ▸ (h _ meets).mono fun ys P P' b hP hl => ?_⟩
  have : ((∀ z ∈ (claimsAt t (n + 4)).zip ((List.range (claimsAt t (n + 4)).length).map fun j => ((0 : Fp), out t (n + 4) j)),
      z.1.mask = none → z.2.1 = z.1.truth (atSlot t V s)) ∧ P) = P' := propext ⟨fun x => hP.1 x.2, fun x => ⟨fun z hz e' =>
    absurd ((hk.1 _ mem _ (List.of_mem_zip hz).1).symm.trans e') (by simp), hP.2 x⟩⟩
  exact this ▸ hl
theorem sem_path {o : Coins} (ho : ends t γ s = some o) {last : List (List Fp) → Prop → Coins → Prop}
    (h : (prog t 1).Sem (atSlot t V s) last) : ∃ pre : List (List Fp), pre.length = 6 ∧
      last (pre ++ [(List.range (244 * attemptGroups t)).map fun j => (got t γ s j).1]) (∀ j < 2 * attemptGroups t, truthAt t V 11 j s = (got t γ s j).1) o := by
  have walk : ∀ n ≤ 6, ∃ pre : List (List Fp), pre.length = n ∧
      (prog t (n + 1)).Sem (atSlot t V s) fun ys P b => last (pre ++ ys) P b := by
    intro n hn
    induction n with
    | zero => exact ⟨[], rfl, h⟩
    | succ n ih =>
      obtain ⟨pre, len, hp⟩ := ih (by omega)
      obtain ⟨y, hy⟩ := sem_step hs hk hM hst (by omega) hp
      exact ⟨pre ++ [y], by simp [len], by simpa only [List.append_assoc, List.singleton_append] using hy⟩
  obtain ⟨pre, len, hp⟩ := walk 6 le_rfl
  obtain ⟨k, e⟩ := hs.steps 7 (by decide)
  have l11 := (length_claimsAt hs).2
  change prog t 7 = .step (claimsAt t 11) k at e
  rw [e] at hp
  have meets : List.Forall₂ (MeetsAt (atSlot t V s)) (claimsAt t 11) ((List.range (claimsAt t 11).length).map (got t γ s)) := by
    refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have m := mask_eleven hk h1
    refine ⟨fun e' => ?_, fun e' => ?_⟩
    · have lt : i < 2 * attemptGroups t := by by_contra c; rw [m, if_neg c] at e'; cases e'
      simp only [got, if_pos lt, zero_add]
    · have ge : ¬ i < 2 * attemptGroups t := fun c => e' (by rw [m, if_pos c])
      have := hM.ties (i - 2 * attemptGroups t) (by omega) s hst
      rw [show 2 * attemptGroups t + (i - 2 * attemptGroups t) = i by omega, truthAt_get h1] at this
      exact this.symm
  have sem := hp _ meets
  have done : k ((List.range (claimsAt t 11).length).map (got t γ s)) = .done o := by
    rw [ends, e] at ho
    dsimp only at ho
    split at ho
    · rename_i x hx; rw [hx, Option.some.inj ho]
    · cases ho
  rw [done] at sem
  refine ⟨pre, len, ?_⟩
  have eP : ((∀ z ∈ (claimsAt t 11).zip ((List.range (claimsAt t 11).length).map (got t γ s)),
      z.1.mask = none → z.2.1 = z.1.truth (atSlot t V s)) ∧ True) = ∀ j < 2 * attemptGroups t, truthAt t V 11 j s = (got t γ s j).1 := by
    refine propext ⟨fun x j hj => ?_, fun x => ⟨fun z hz e' => ?_, trivial⟩⟩
    · have lt : j < (claimsAt t 11).length := by omega
      rw [truthAt_get lt]
      refine (x.1 ((claimsAt t 11)[j], got t γ s j) ?_ (by rw [mask_eleven hk lt, if_pos hj])).symm
      exact List.mem_iff_getElem.2 ⟨j, by simpa using lt, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
      have lt : i < (claimsAt t 11).length := by simpa using hi
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range] at e' ⊢
      have lt' : i < 2 * attemptGroups t := by by_contra c; rw [mask_eleven hk lt, if_neg c] at e'; cases e'
      rw [← x i lt', truthAt_get lt]
  simp only [Program.Sem] at sem
  rw [eP, List.map_map, l11] at sem
  exact sem
theorem coins_at (hz : Sized t) (hR : Rooted t V) {o : Coins} (ho : ends t γ s = some o) :
    ∃ ys : List (List Fp), (∀ j < 2 * attemptGroups t, goodOf ys j = (got t γ s j).1) ∧ (∀ j < 2 * attemptGroups t, goodOf ys j = 0 ∨ goodOf ys j = 1) ∧
      (∀ g, (o g).isSome ↔ g < attemptGroups t ∧ (selOf ys g).isSome) ∧
      ((∀ j < 2 * attemptGroups t, truthAt t V 11 j s = (got t γ s j).1) ↔
        ∀ j < 2 * attemptGroups t, goodOf ys j = if Prog.gateB (bitsAt t V s) j < Moulin.P then 1 else 0) ∧
      ((∀ j < 2 * attemptGroups t, truthAt t V 11 j s = (got t γ s j).1) → ∀ g f, o g = some f → ∀ n,
        read (atSlot t V s) (f n) = Prog.coinVal (bitsAt t V s) ys g n) := by
  have sem := Prog.semCoins' (attemptGroups t) (fun g j => out t 4 (3 * polysPerVector t + 764 * g + j)) (bitsAt t V s) (atSlot t V s) hz.units.2.2.1
    (by have := hz.units.2.2.2.1; omega) fun g hg j hj => bit_at hM hst hR hg hj
  obtain ⟨pre, len, h1, h2, h3, h4, h5⟩ := sem_path hs hk hM hst ho sem
  refine ⟨_, fun j hj => ?_, h2, h3, h4, h5⟩
  rw [goodOf, List.getD_append_right _ _ _ _ len.le, len]
  simp [show j < 244 * attemptGroups t by omega]
end MoulinMajority.Adaptive.Packed.Prog
