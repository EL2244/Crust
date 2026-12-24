import MoulinMajority.Counted.Proof.Programs.RelayLawView
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority
open Common
open MoulinMajority.Linking.Guess (put put_self put_ne)
open MoulinMajority.Linking.Defer (dp lookup_one lookup_points input_label)
open Moulin.Engine (nth)
variable {G : Setup} {L : Look} {s : HiddenStore G} {t t' t'' : Shelf G}

def Same (t t' : Shelf G) : Prop := t' = { t with held := t'.held, count := t'.count, told := t'.told }
theorem Same.trans (h : Same t t') (h' : Same t' t'') : Same t t'' := by
  unfold Same at *; rw [h', h]
theorem View.fixed (V : View s t) (h : Same t t') (F) : View { s with fixed := F } t' := by
  rw [h]; exact { V with }
def plus (L : Look) (F : List (Place × Stated × ℕ)) : Look := fun x => (L x).or (F.lookup x)
theorem plus_append (F F') : plus (plus L F) F' = plus L (F ++ F') := by
  funext x; simp only [plus, List.lookup_append, Option.or_assoc]
theorem look_append (s : HiddenStore G) (F) : plus (look s) F = look { s with fixed := s.fixed ++ F } := by
  funext x; simp only [plus, look, List.lookup_append]
theorem plus_one {x e} (h : L x = none) : plus L [(x, e)] = more L x e := by
  funext y; rw [plus, lookup_one, more]; split_ifs with c
  · rw [c, h]; rfl
  · exact Option.or_none
theorem plus_same {F} (h : ∀ x, L x = none → F.lookup x = none) : plus L F = L := by
  funext y; rw [plus]; cases e : L y with
  | none => exact h y e
  | some _ => rfl
abbrev Fixes (L : Look) (t : Shelf G) (p : Sp (Shelf G)) (F : List (Place × Stated × ℕ)) :=
  Both Cell.law ν' (Tabs L t) (pure ()) p fun _ t' T T' => Same t t' ∧ Tabs (plus L F) t' T T'
theorem early_own (x : Place) : Both Cell.law ν' (Tabs L t) (pure ()) (Shelf.cell x) fun _ u T T' => T (.own x) = some u ∧ Tabs L t T T' := by
  intro T T' K K' h F H
  refine (val_ret ()).trans ?_
  cases g : T' (.inr x) with
  | some u => exact (H _ _ _ _ ⟨(h.own x).trans g, h⟩).trans ((val_ret _).symm.trans (val_some (z := Sum.inr x) _ g).symm)
  | none =>
    have n : T (.own x) = none := (h.own x).trans g
    refine (F () T (.own x) n).symm.trans (Eq.trans ?_ (val_none (z := Sum.inr x) _ g).symm)
    exact congrArg _ (funext fun u => (H _ _ _ _ ⟨put_self T (Cell.own x) u, h.put_own x n u⟩).trans (val_ret _).symm)
theorem fix_step (c : ℕ) : ∀ e : Disclosure, Fixes L t (t.fix c e) (e.points c)
  | .draws x v => by
    simp only [Shelf.fix, Disclosure.points]
    cases i : x.input with
    | none => exact .ret fun T T' h => ⟨rfl, by rw [plus_same fun _ _ => rfl]; exact h⟩
    | some y =>
      simp only [Option.elim_some, Option.toList_some, List.map_cons, List.map_nil]
      split_ifs with e
      · refine Both.right (early_own _) fun u => .ret fun T T' ⟨g, h⟩ => ⟨rfl, ?_⟩
        rw [plus_one ((h.held_none _).1 e)]
        exact h.add_draws (fun d => (input_label i).1 d.2) rfl (fun z n => update_of_ne (fun g => n (by rw [g])) ..)
          fun _ => ⟨u, update_self .., g⟩
      · refine .ret fun T T' h => ⟨rfl, ?_⟩
        rw [plus_same fun z n => ?_]
        · exact h
        · rw [lookup_one, if_neg]; rintro rfl; exact e ((h.held_none _).2 n)
  | .dither y r d => by
    simp only [Shelf.fix]
    split_ifs with e
    · refine Both.right (Both.early (z := Cell.dither (c, encode y) r d)
        (post := fun _ u T T' => Tabs (plus L _) (t.holdAll c y u) T T') fun T T' h => ?_) fun u => .ret fun T T' h => ⟨?_, h⟩
      · have l := dither_eq c y 0 ▸ (h.held_none _).1 e
        exact ⟨h.dith _ _ _ _ l, fun u => h.add_dith r d l u⟩
      · rw [Same, (holdAll_spec t c y u).1]
    · refine .ret fun T T' h => ⟨rfl, ?_⟩
      rw [plus_same fun z n => ?_]
      · exact h
      · rw [lookup_points, dif_neg]; rintro ⟨j, l, rfl⟩
        exact e ((h.held_none _).2 (dither_eq c y 0 ▸ (h.group _ _ _ l).1 n))
theorem fix_all (c : ℕ) : ∀ (l : List Disclosure) {L : Look} {t : Shelf G},
    Fixes L t (l.foldlM (fun s => s.fix c) t) (l.flatMap (·.points c))
  | [], L, t => .ret fun T T' h => ⟨rfl, by rw [plus_same fun _ _ => rfl]; exact h⟩
  | e :: l, L, t => by
    rw [List.foldlM_cons, List.flatMap_cons]
    exact Both.right (fix_step c e) fun t' => .pull fun g T T' K K' a F H =>
      fix_all c l T T' K K' a F fun u t'' U U' b => H u t'' U U' ⟨g.trans b.1, plus_append _ _ ▸ b.2⟩
end MoulinMajority.Counted.Programs.Relay
