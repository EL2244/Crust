import Refine.MoulinMajorityFull.Proof.PackedProgReadyBlocks
import Refine.MoulinMajorityFull.Proof.PackedProgReadyGame
import Refine.MoulinMajorityFull.Proof.PackedProgReadyView
open Common Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {mw ms : Prog} {c : moulin_majority_full.packed.program.Packed}

theorem flat_blocks (W : View) (k : ℕ) : W.flat k = (blocks W.shows W.values).flatMap fun x => W.cl k x.1 x.2 := by
  simp only [View.flat, blocks, List.flatMap_assoc, List.flatMap_map]

theorem exists_round (t : MoulinMajority.Task G) {p : ℕ} : ∀ m, 3 ≤ m → p < placesTo t m →
    ∃ e, 3 ≤ e ∧ e < m ∧ placesTo t e ≤ p ∧ p < placesTo t (e + 1)
  | 0, h, _ => by omega
  | m + 1, h, hp => by
    by_cases hm : m = 2
    · subst hm; simp [placesTo] at hp
    by_cases hle : placesTo t m ≤ p
    · exact ⟨m, by omega, by omega, hle, hp⟩
    · obtain ⟨e, a, b, c', d⟩ := exists_round t (p := p) m (by omega) (by omega)
      exact ⟨e, a, by omega, c', d⟩

theorem roundAt_spec {p : ℕ} (hp : p < placesTo t 12) :
    3 ≤ (roundAt t p).1 ∧ (roundAt t p).1 ≤ 11 ∧ (roundAt t p).2 < openedIn t (roundAt t p).1 ∧
      p = placesTo t (roundAt t p).1 + (roundAt t p).2 := by
  obtain ⟨e, h3, h12, hlo, hhi⟩ := exists_round t 12 (by omega) hp
  rw [placesTo_succ h3] at hhi
  obtain ⟨j0, rfl⟩ : ∃ j0, p = placesTo t e + j0 := ⟨p - placesTo t e, by omega⟩
  have hj : j0 < openedIn t e := by omega
  rw [roundAt_eq h3 (by omega) hj]
  exact ⟨h3, by omega, hj, rfl⟩

theorem flatMap_range {α β : Type} (l : List α) (F : α → List β) :
    l.flatMap F = (List.range l.length).flatMap fun s => ((l[s]?).map F).getD [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, ih, List.flatMap_map]; rfl

theorem Is.board_view (h : Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed) (ys : ℕ → Fp) :
    mw.board ys = (blocks (viewOf c mw ys).shows (viewOf c mw ys).values).map fun x =>
      ((viewOf c mw ys).prods x.1 x.2, (viewOf c mw ys).v x.1 x.2) := by
  have hI := h.wide.1
  have hall := h.records_all hl
  have hrec := h.records
  rw [hall, List.take_length] at hrec
  let bg : List (ℕ × ℕ) × Option ℕ × Bool → List (Fp × Fp) × Fp := fun s =>
    (s.1.map fun p => (mw.val ys p.1, mw.val ys p.2), match s.2.1 with | none => 0 | some w => if s.2.2 then -mw.val ys w else mw.val ys w)
  have hb : mw.board ys = (c.wide.claims.val.flatMap (cw mw.lists)).map bg := by
    rw [hI.claims, List.map_map]
    rfl
  rw [hb, List.map_flatMap, flatMap_range, hrec.2.1]
  simp only [blocks, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun s hs => ?_
  rw [List.mem_range] at hs
  have hs' : s < c.wide.claims.val.length := hrec.2.1 ▸ hs
  have hr := hI.recs _ (List.getElem_mem hs')
  have hlen : (c.wide.claims.val[s]'hs').len.val = (viewOf c mw ys).values s := by
    have := congrArg (fun l => l[s]?) hrec.2.2
    simpa [viewOf, List.getElem?_map, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hs'] using this
  simp only [List.getElem?_eq_getElem hs', Option.map_some, Option.getD_some, cw, List.map_map, ← hlen]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_def, bg, View.prods, viewOf, List.getElem?_eq_getElem hs', Option.map_some, Option.getD_some,
    List.map_map]
  refine Prod.ext rfl ?_
  have hl1 : (c.wide.claims.val[s]'hs').less.val ≤ 1 := hr.2.2.2.1
  by_cases hv : (c.wide.claims.val[s]'hs').v.len.val = 0
  · simp [hv]
  · by_cases hq : (c.wide.claims.val[s]'hs').less.val = 0
    · simp [hv, hq]
    · have : (c.wide.claims.val[s]'hs').less.val = 1 := by omega
      simp [hv, this]

theorem Is.board_game (ht : Ok t) (h : Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed) (y : ℕ → Fp) :
    mw.board (mw.path y) = (valuesTo t 12).map fun x => evalP V ((showsAt t (γ 3) x.1)[x.2]?.getD noClaim) := by
  have h1 := h.landedClaims y
  have hlen : (mw.board (mw.path y)).length = mw.landed := by simp [Prog.board, ← hl, Prog.count]
  rw [← hlen, List.take_length] at h1
  rw [h1, showsTo_eq ht (γ 3) (le_refl 12)]

theorem Is.kinds_view (h : Is c t seat keeps V vq cov γ 12 mw ms) (ys : ℕ → Fp) :
    (blocks (viewOf c mw ys).shows (viewOf c mw ys).values).map (fun x => (viewOf c mw ys).kind x.1) =
      (valuesTo t 12).map fun x => kdOf (kindAt t (γ 3) x.1 x.2) := by
  have hs := congrArg (List.map fun x => kdOf x.1) h.shows
  rw [roundsTo_eq, List.map_map] at hs
  simp only [Function.comp_def] at hs
  rw [← hs]
  simp only [flat, List.map_flatMap, List.map_map, Function.comp_def]
  rw [flatMap_range]
  simp only [blocks, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun s hs' => ?_
  rw [List.mem_range] at hs'
  have hs2 : s < c.reveals.val.length := hs'
  simp only [viewOf, List.getElem?_eq_getElem hs2, Option.map_some, Option.getD_some]
  apply List.ext_getElem
  · simp
  · intro i _ _; simp [List.getElem?_eq_getElem hs2]
end Refine.MoulinMajorityFull.Packed
