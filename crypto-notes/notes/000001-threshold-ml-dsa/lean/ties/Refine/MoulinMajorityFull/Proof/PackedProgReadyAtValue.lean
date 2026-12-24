import Refine.MoulinMajorityFull.Proof.PackedProgReadyBoard
import Refine.MoulinMajorityFull.Proof.PackedProgReadyCount
import Refine.MoulinMajorityFull.Proof.PackedProgReadyValue
open Common Moulin MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {mw ms : Prog} {c : moulin_majority_full.packed.program.Packed}

theorem kdOf_inj {a b : moulin_majority_full.packed.reveal.Kind} (h : kdOf a = kdOf b) : a = b := by
  cases a <;> cases b <;> simp_all [kdOf]

theorem Is.count_values (h : Is c t seat keeps V vq cov γ 12 mw ms) (ys : ℕ → Fp) :
    (blocks (viewOf c mw ys).shows (viewOf c mw ys).values).length = (valuesTo t 12).length := by
  simpa using congrArg List.length (h.kinds_view ys)

theorem Is.valueAt (ht : Ok t) (h : Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed)
    (hs : seat = true) (y : ℕ → Fp) {s i : ℕ} (hsn : s < c.reveals.val.length)
    (hi : i < (viewOf c mw (mw.path y)).values s) :
    ValueAt (viewOf c mw (mw.path y)) t V γ s i (roundAt t (before (viewOf c mw (mw.path y)).values s)).1
      (roundAt t (before (viewOf c mw (mw.path y)).values s)).2 keeps := by
  obtain ⟨W, hW⟩ : ∃ W, viewOf c mw (mw.path y) = W := ⟨_, rfl⟩
  rw [hW] at hi ⊢
  obtain ⟨p, hpdef⟩ : ∃ p, before W.values s = p := ⟨_, rfl⟩
  rw [hpdef]
  have hWs : W.shows = c.reveals.val.length := by rw [← hW]; rfl
  have hWv : ∀ s', W.values s' = ((c.reveals.val[s']?).map fun sh => sh.covers.val.length).getD 0 := by
    intro s'; rw [← hW]; rfl
  have hWk : ∀ s', W.kind s' = ((c.reveals.val[s']?).map fun sh => kdOf sh.kind).getD .good := by
    intro s'; rw [← hW]; rfl
  have hWo : ∀ s' i', W.out s' i' = ((c.outputs.val[s']?).map fun o => (wordsP o).getD i' 0).getD 0 := by
    intro s' i'; rw [← hW]; rfl
  have hplaced : (placed 0 c.reveals.val)[s]? = some (p, c.reveals.val[s]) := by
    rw [placed_get 0 _ hsn, Nat.zero_add, ← hpdef]
    congr 2
    exact congrArg (before · s) (funext fun s' => (hWv s').symm)
  have hmem : (p, c.reveals.val[s]) ∈ placed 0 c.reveals.val := List.mem_of_getElem? hplaced
  have hwithin := h.within _ hmem
  have hlenv : W.values s = (c.reveals.val[s]).covers.val.length := by rw [hWv, List.getElem?_eq_getElem hsn]; rfl
  simp only at hwithin
  rw [← hlenv] at hwithin
  have htot : p + i < placesTo t 12 := by
    have h1 := h.count_values (mw.path y)
    rw [hW, blocks_length, ← placesTo_eq] at h1
    have h2 := before_mono W.values (show s + 1 ≤ W.shows by rw [hWs]; omega)
    rw [before_succ, hpdef] at h2
    omega
  obtain ⟨he3, he11, hj0, hp⟩ := roundAt_spec (t := t) (show p < placesTo t 12 by omega)
  have hji : (roundAt t p).2 + i < openedIn t (roundAt t p).1 := by omega
  have hg1 : (blocks W.shows W.values)[p + i]? = some (s, i) := by
    rw [← hpdef]; exact blocks_get (by rw [hWs]; exact hsn) hi
  have hg2 : (valuesTo t 12)[p + i]? = some ((roundAt t p).1, (roundAt t p).2 + i) := by
    conv_lhs => rw [hp, Nat.add_assoc]
    exact valuesTo_get he3 he11 hji
  have hc : (W.prods s i, W.v s i) = evalP V ((showsAt t (γ 3) (roundAt t p).1)[(roundAt t p).2 + i]?.getD noClaim) := by
    have := congrArg (fun l => l[p + i]?) ((h.board_view hl (mw.path y)).symm.trans (h.board_game ht hl y))
    rw [hW] at this
    simp only [List.getElem?_map, hg1, hg2, Option.map_some, Option.some.injEq] at this
    exact this
  have hk : W.kind s = kdOf (kindOf t (roundAt t p).1 ((roundAt t p).2 + i)) := by
    have := congrArg (fun l => l[p + i]?) (h.kinds_view (mw.path y))
    rw [hW] at this
    simp only [List.getElem?_map, hg1, hg2, Option.map_some, Option.some.injEq] at this
    rw [this, kindAt_eq ht _ he3 he11 hji]
  have hcode : (c.reveals.val[s]).kind = kindOf t (roundAt t p).1 ((roundAt t p).2 + i) := by
    apply kdOf_inj; rw [← hk, hWk, List.getElem?_eq_getElem hsn]; rfl
  refine ⟨⟨he3, he11, hi, hwithin⟩, hc, hk, fun e3 => ?_, fun i' hcond => ?_⟩
  ·
    have hsq : (c.reveals.val[s]).kind = .Square := by rw [hcode, e3]; simp [kindOf]
    have hnext := h.next_all hl
    have hb := h.boarded
    rw [hnext, List.take_length] at hb
    have hin : (p, c.reveals.val[s]) ∈ (c.named.val.map fun e => (e.1.val, e.2.1)) := by
      rw [hb, List.mem_filter]; exact ⟨hmem, by simp [hsq]⟩
    obtain ⟨en, hen, heq⟩ := List.mem_map.1 hin
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hsq1, hsq2⟩ := h.squares
    cases hn : c.named.val with
    | nil => rw [hn] at hen; simp at hen
    | cons hd tl =>
      rw [hn] at hen hsq1
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsq1
      rcases List.mem_cons.1 hen with rfl | htl
      · have hp0 : p = 0 := by rw [← heq.1]; exact hsq1.1
        refine ⟨by omega, ?_⟩
        rw [hlenv, ← heq.2]; exact hsq1.2.2
      · exact absurd (by rw [heq.2]; exact hsq) (hsq2 en (by rw [hn]; exact htl))
  ·
    have ho := h.outputs.2 s hsn
    rw [hplaced] at ho
    have hso : s < c.outputs.val.length := h.outputs.1 ▸ hsn
    have hcond' : ¬ (seat = false ∨ (keeps = false ∧ ((c.reveals.val[s]).kind = .Nx ∨ (c.reveals.val[s]).kind = .Tie))) := by
      rw [hs, hcode]
      rcases hcond with hf | ⟨h1, h2⟩
      · simp [hf]
      · simp [h1, h2]
    simp only at ho
    rw [if_neg hcond', hcode, ← hlenv] at ho
    rw [hWo, List.getElem?_eq_getElem hso, Option.map_some, Option.getD_some, ← List.getD_eq_getElem _ default hso, ho]
end Refine.MoulinMajorityFull.Packed
