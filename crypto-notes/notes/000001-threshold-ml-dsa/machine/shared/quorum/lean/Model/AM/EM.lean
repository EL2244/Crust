import Model.AM.Step
namespace E2E.AD
open Lean.Grind MM Fields Classical
attribute [local irreducible] Pg.keygen Pg.keygenShape Par.out Par.conv Par.test view Par.send

noncomputable def okFix (V : Id → Prop) (F : List Id) (y : Reply) : Reply :=
  { y with prv := { y.prv with ok := fun k => y.prv.ok k && !(decide (V k ∧ k ∈ F)) } }
theorem okFix_nil (V : Id → Prop) (y : Reply) : okFix V [] y = y := by
  obtain ⟨c, a1, a2, a3, ok, a5, a6⟩ := y; simp [okFix]
theorem falseTags_wider {R : Par} {C' : Id → Bool} {V : Id → Prop} {tags tags' : List Tag} {J J' : Join} {j : Id} (tr : List Reply)
    (y : Reply) (hl : J'.link = J.link) (sub : ∀ k, R.C k = true → C' k = true) (hV : ∀ k, C' k = true → R.C k = false → V k)
    (hV' : ∀ k, V k → C' k = true) (hg : ∀ g : Tag, C' g.i = false → (g ∈ tags' ↔ g ∈ tags)) :
    (withC R C').falseTags tags' J' j tr (okFix V (R.falseTags tags J j tr y) y) = R.falseTags tags J j tr y := by
  generalize hF : R.falseTags tags J j tr y = F
  unfold Par.falseTags at hF ⊢
  rw [wc_lst]
  split
  · rename_i nm snd rcv len e
    simp only [e] at hF
    split
    · rename_i c
      rw [if_pos c] at hF
      rw [← hF]
      refine List.filter_congr fun k hk => decide_eq_decide.2 (and_congr_right fun ne => not_congr ?_)
      have mem : k ∈ List.filter (fun k => decide (k ≠ j ∧ ¬ R.Valid tags J j tr y nm k)) snd ↔ ¬ R.Valid tags J j tr y nm k := by
        simp [hk, ne]
      unfold Par.Valid at mem ⊢
      simp only [okFix, wc_C, hl, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [mem]
      have a := sub k; have b := hV k; have d := hV' k; have g := hg ⟨nm, k, j, tr.map (·.com), y.com.ents k⟩
      dsimp only at g
      cases e1 : C' k <;> cases e2 : R.C k <;> simp_all <;> grind
    · rename_i c; rw [if_neg c] at hF; exact hF
  · rename_i n
    split at hF
    · rename_i e; exact absurd e (n _ _ _ _)
    · exact hF
theorem runSt_ext {a b : RunSt} (h1 : a.join = b.join) (h2 : a.tr = b.tr) (h3 : a.dead = b.dead) (h4 : a.tags = b.tags) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

def dropT (P : Id → Bool) (φ : Id → Join → Join) (t : RunSt) : RunSt where
  join j := if P j then none else (t.join j).map (φ j)
  tr j := if P j then [] else t.tr j
  dead j := !P j && t.dead j
  tags := t.tags.filter fun g => !P g.i

theorem release_eq (C : Id → Bool) (ω : Om) (t : RunSt) (i : Id) : release C ω t i = dropT (fun j => decide (j = i)) (freeze C ω i) t := by
  refine runSt_ext ?_ ?_ ?_ ?_
  · funext j; simp [release, dropT]
  · funext j; simp [release, dropT, upd]
  · funext j; simp only [release, dropT, upd]; by_cases e : j = i <;> simp [e]
  · simp [release, dropT]

end E2E.AD
