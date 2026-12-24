import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardFold
import MoulinMajority.Proof.Packed.ShapeOnce
open Common MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem coverOf_lt_count (ht : Ok t) (r : Broadcast G) {n j : ℕ} (hn : n ∈ Finset.Icc 3 11) (hj : j < openedIn t n) :
    coverOf t r n j < coverCount t := by
  have F := ht.facts
  have hn' := Finset.mem_Icc.1 hn
  have hst := MoulinMajority.Packed.start_mono (t := t) (show n + 1 ≤ 12 by omega)
  have hsucc := start_succ t (n := n) hn'.1
  have hW : 0 < Packed.width t := by
    obtain ⟨⟨-, hk2, -, hd, -, -⟩, -⟩ := sized ht
    unfold Packed.width; unfold deg at hd; omega
  have htied : 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t ≤ Packed.width t * tied t := by
    unfold tied; exact le_per_mul _ _ hW
  have hm : Packed.width t * (mixing t + tied t) = Packed.width t * mixing t + Packed.width t * tied t := by ring
  unfold coverCount
  rcases cover_cases r hn hj with ⟨-, hB, e⟩ | ⟨hk, e⟩ | ⟨ha, hz, e⟩
  · have := F.mixAt_lt hB
    simp only [rest, Bool.false_eq_true, ↓reduceIte] at this
    rw [e]; omega
  · rcases hk with ⟨rfl, -⟩ | ⟨rfl, h2, h244⟩
    · have := F.tiedOf6 r j; rw [e]; omega
    · rw [e, tiedOf11]; omega
  · rw [e]; omega

theorem kindAt_unnamed (r : Broadcast G) {v : ℕ} (hv : ¬ Named t n v) :
    kindAt t r n v = if ((showsAt t r n)[v]?.map (·.pairs.isEmpty)).getD true then .Good else .Masked := by
  have h3 : n ≠ 3 := fun e => hv (.inl e)
  have hA : Packed.ahead t n ≤ v := by by_contra hc; exact hv (.inr (.inl (by omega)))
  have h5 : ¬ (n = 5 ∧ v < polysPerVector t) := by rintro ⟨rfl, hb5⟩; simp [Packed.ahead] at hA; omega
  have h6 : ¬ (n = 6 ∧ v < polysPerVector t) := by rintro ⟨rfl, hb6⟩; simp [Packed.ahead] at hA; omega
  have h11 : ¬ (n = 11 ∧ 2 * attemptGroups t ≤ v) := fun hh => hv (.inr (.inr hh))
  unfold kindAt
  rw [if_neg h3, if_neg h5, if_neg h6, if_neg h11]

theorem kind_const (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) (hn : n ≤ 11) {k x : ℕ}
    (hk : k < (waitRecs c.wide).length) (hx : x < ((waitRecs c.wide)[k]).len.val) :
    kindAt t (γ 3) n (recP c.wide k + x) = kindAt t (γ 3) n (recP c.wide k) := by
  have hP' := recP_succ c.wide hk
  have hall := recP_all h hb
  have hle := recP_mono c.wide (k := k + 1) (k' := (waitRecs c.wide).length) (by omega)
  have hpos := wait_pos h hk
  by_cases hN : ∃ y < ((waitRecs c.wide)[k]).len.val, Named t n (recP c.wide k + y)
  · obtain ⟨y, hy, hNy⟩ := hN
    obtain ⟨e, hem, he1, he2⟩ := hb.all (recP c.wide k + y) (by omega) hNy
    obtain ⟨k'', hk'', hr1, hr2⟩ := named_rec h hb hem
    rw [List.getElem?_eq_getElem hk'', Option.map_some, Option.some.injEq] at hr2
    have hP'' := recP_succ c.wide hk''
    have hkk : k'' = k := by
      rcases Nat.lt_trichotomy k'' k with hl | hq | hg
      · have := recP_mono c.wide (k := k'' + 1) (k' := k) (by omega); omega
      · exact hq
      · have := recP_mono c.wide (k := k + 1) (k' := k'') (by omega); omega
    subst hkk
    obtain ⟨j0, hj0, hx', -⟩ := hb.named e hem
    have hj : j0 = recP c.wide k'' := by omega
    subst hj
    have a1 := (hx' x (by omega)).2.1
    have a0 := (hx' 0 (by omega)).2.1
    simp only [Nat.add_zero] at a0
    rw [a1, a0]
  · push_neg at hN
    rw [kindAt_unnamed _ (hN x hx), kindAt_unnamed _ (by simpa using hN 0 hpos)]
    have p1 := pairs_wait h hb hk hx
    have p0 := pairs_wait h hb hk (x := 0) hpos
    simp only [Nat.add_zero] at p0
    rcases hs1 : (showsAt t (γ 3) n)[recP c.wide k + x]? with _ | s1
    · rw [hs1] at p1; simp at p1
    rcases hs0 : (showsAt t (γ 3) n)[recP c.wide k]? with _ | s0
    · rw [hs0] at p0; simp at p0
    rw [hs1] at p1; rw [hs0] at p0
    simp only [Option.map_some, Option.some.injEq] at p1 p0
    simp only [Option.map_some, Option.getD_some, List.isEmpty_iff, ← List.length_eq_zero_iff, p1, p0]

theorem range_records (c : program.Program) {β : Type} (g : ℕ → β) {K : ℕ} (hK : K ≤ (waitRecs c).length) :
    (List.range K).flatMap (fun k => (List.range (recLen c k)).map fun x => g (recP c k + x)) =
      (List.range (recP c K)).map g := by
  induction K with
  | zero => simp [recP]
  | succ K ih =>
    have hk : K < (waitRecs c).length := by omega
    have hl : recLen c K = ((waitRecs c)[K]).len.val := by simp [recLen, List.getElem?_eq_getElem hk]
    rw [List.range_succ, List.flatMap_append, ih (by omega), recP_succ c hk, List.range_add, List.map_append,
      List.map_map, List.flatMap_singleton, hl]
    rfl
theorem flat_eq (sh : List Reveal) :
    flat sh = (sh.map absS).flatMap fun a => a.2.map fun y => (a.1, y) := by
  simp [flat, absS, List.flatMap_map, Function.comp_def]
theorem flat_fold (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) (hn : n ≤ 11)
    (sh : List Reveal)
    (hsh : sh.map absS = (List.range (waitRecs c.wide).length).map (expShow t c.wide (γ 3) n)) :
    flat sh = opensIn t (γ 3) n := by
  rw [flat_eq, hsh, List.flatMap_map]
  have : ∀ k ∈ List.range (waitRecs c.wide).length,
      (fun a : Kind × List ℕ => a.2.map fun y => (a.1, y)) (expShow t c.wide (γ 3) n k) =
      (List.range (recLen c.wide k)).map fun x => (kindAt t (γ 3) n (recP c.wide k + x), coverOf t (γ 3) n (recP c.wide k + x)) := by
    intro k hk
    have hk' := List.mem_range.1 hk
    have hl : recLen c.wide k = ((waitRecs c.wide)[k]).len.val := by simp [recLen, List.getElem?_eq_getElem hk']
    simp only [expShow, List.map_map, Function.comp_def]
    refine List.map_congr_left fun x hx => ?_
    rw [kind_const h hb hn hk' (by rw [← hl]; exact List.mem_range.1 hx)]
  rw [List.flatMap_congr this, range_records c.wide (fun v => (kindAt t (γ 3) n v, coverOf t (γ 3) n v)) le_rfl,
    recP_all h hb]
  rfl
end Refine.MoulinMajorityFull.Packed
