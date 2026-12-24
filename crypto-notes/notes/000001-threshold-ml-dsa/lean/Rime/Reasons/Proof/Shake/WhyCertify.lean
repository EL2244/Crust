import Rime.Proof.Shake.MarkCopy
import Rime.Reasons.Proof.Explain.Track
import Rime.Witness.Controls.SeizeBase
open Rime.Model Rime.Reasons Rime.Witness.Controls
noncomputable section
namespace Rime.Shake.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control
open Rime.Reasons (Why orSay naming unnamed namingBelow loadWhy roundKeys val_attempt val_failing val_firstOf mapM_at)
variable {ρ : Row} {W : World ρ.n} (g : Control.Table (signer ρ W))

theorem val_orSay (w) (c : Y (signer ρ W) Unit) : Live.val g (orSay w c) = some (if (Live.val g c).isSome then none else some w) := by
  rw [orSay, val_bind, val_attempt]; rfl
theorem val_naming (l) (c : Party (setting ρ W) → Y (signer ρ W) Unit) : Live.val g (naming l c) =
    some ((l.find? fun j => (Live.val g (c j)).isNone).map fun j => .party (number j)) := by
  rw [naming, val_bind, val_failing]; rfl
theorem val_unnamed (l) (c : Party (setting ρ W) → Y (signer ρ W) Unit) : Live.val g (unnamed l c) =
    some ((l.find? fun j => (Live.val g (c j)).isNone).map fun _ => .nobody) := by
  rw [unnamed, val_bind, val_failing]; rfl
theorem orSay_none {w} {c : Y (signer ρ W) Unit} (h : Live.val g c = some ()) : Live.val g (orSay w c) = some none := by
  rw [val_orSay, h]; rfl
theorem naming_none {l} {c : Party (setting ρ W) → Y (signer ρ W) Unit} (h : ∀ j ∈ l, Live.val g (c j) = some ()) :
    Live.val g (naming l c) = some none := by
  rw [val_naming, List.find?_eq_none.2 fun j m => by simp [h j m]]; rfl
theorem namingBelow_none {i} {c : Party (setting ρ W) → Y (signer ρ W) Unit} (h : ∀ j, Live.val g (c j) = some ()) :
    Live.val g (namingBelow i c) = some none := by
  rw [namingBelow, val_bind, val_failing, List.find?_eq_none.2 fun j _ => by simp [h j]]; rfl
theorem passes_on {c : Y (signer ρ W) (Option Why)} {l d} (h : Live.val g c = some none) :
    Live.val g (firstOf (c :: l) d) = Live.val g (firstOf l d) := by rw [val_firstOf, h]; rfl
theorem load_nobody {P : Public (setting ρ W)} {i sec a} (h : Live.val g (load P i sec) = some a) :
    Live.val g (loadWhy i P sec) = some .nobody := by
  have pr : (setting ρ W).pairs = true := rfl
  have n : 1 + ((setting ρ W).n - 1) = ρ.n := by have : 0 < ρ.n := i.pos; show 1 + (ρ.n - 1) = ρ.n; omega
  simp only [load, pr, if_true, true_and, n, val_bind, val_H, val_expand, Option.bind_some, val_idAt, Option.bind_eq_some_iff,
    val_test_some, val_pure, val_all] at h
  obtain ⟨_, t₁, _, t₂, E, hE, _, t₃, _, t₄, -⟩ := h
  have t₂ := (Option.ite_none_right_eq_some.1 t₂).1
  obtain ⟨rfl, some'⟩ := mapM_at hE (0, 0)
  have drawn := val_mapM g (held i) (fun C => attempt (piece (sec.getD (ρ.n + (held i).idxOf C) 0) P.sid C))
    (fun C => some ((Live.val g (piece (T := signer ρ W) (sec.getD (ρ.n + (held i).idxOf C) 0) P.sid C)).getD (0, 0))) fun C m =>
      (val_attempt g _).trans (congrArg some (some' C m))
  have join (k : ℕ) (f : PieceSet (setting ρ W) → Fin 64 × Pair) : ((held i).map fun C => some (f C))[k]?.join = ((held i).map f)[k]? := by
    rw [List.getElem?_map, List.getElem?_map]; cases (held i)[k]? <;> rfl
  simp only [loadWhy, val_bind, drawn, Option.bind_some, val_expand, join]
  rw [passes_on, passes_on, passes_on, passes_on, passes_on]
  · rfl
  · exact orSay_none g ((val_test_some ..).2 t₄)
  · refine namingBelow_none g fun j => (val_test_some ..).2 fun C m _ y e => ?_
    rw [← t₃ C m, Option.mem_def.1 e]; rfl
  · refine namingBelow_none g fun j => (val_test_some ..).2 fun C m _ => ?_
    rw [map_idx m]; rfl
  · refine namingBelow_none g fun j => ?_
    by_cases c : j = i
    · rw [if_pos c]; rfl
    · have := t₂ j (by simp [others, c])
      rw [if_pos c] at this
      rw [if_neg c, val_bind, val_idAt, Option.bind_some]; exact (val_test_some ..).2 this
  · refine orSay_none g ?_
    simp only [val_bind, val_H, Option.bind_some, val_idAt]; exact (val_test_some ..).2 t₁.1
theorem certify_nobody {x p seed i run rs v₂ v₃ rho sid e₃ ps got mine e y}
    (h : Live.val g (toCert (W := W) x p seed i run rs v₂ v₃ rho sid e₃ ps got mine e) = some y) :
    (Live.val g (roundKeys i (.four run rs v₂ v₃ rho sid e₃ ps got mine) (.four e))).bind (fun k =>
      Live.val g (roundWhy p i k (.four run rs v₂ v₃ rho sid e₃ ps got mine) (.four e))) = some .nobody := by
  simp only [toCert, val_bind, val_H, Option.bind_some, Option.bind_eq_some_iff, val_test_some, val_discard, Mk.val_view] at h
  obtain ⟨_, t₁, pads, hp, _, t₂, κ, hκ, sp, hs, b, hb, _, hl, -⟩ := h
  obtain ⟨a, hl, -⟩ := Option.map_eq_some_iff.1 hl
  have heads (j) (op) (m : op ∈ e j) : (e₃ j).images.map (·.1) = some (g (.h (.image v₂ j op))).1 := by
    have := (mapM_at hp []).2 j (List.mem_finRange j)
    rw [Option.mem_def.1 m] at this
    generalize Option.getD _ ([] : List Wide) = z at this
    simp only [Option.elim_some, val_bind, val_H, Option.bind_some, Option.bind_eq_some_iff, val_test_some] at this
    exact this.choose_spec.1
  have pads' : Live.val g ((parties (setting ρ W)).mapM fun j => (e j).elim (pure []) fun op => do
      pure (List.ofFn (← H (T := signer ρ W) (.image v₂ j op)).2)) = some pads := by
    rw [← hp, val_mapM', val_mapM']
    refine congrArg (List.mapM · _) (funext fun j => ?_)
    cases c : e j with
    | none => rfl
    | some op => simp only [Option.elim_some, val_bind, val_H, Option.bind_some, val_test, if_pos (heads j op c), val_pure]
  have sp' : Live.val g ((held i).mapM fun C => (dealer C).elim (pure 0) fun j =>
      if j = i then H (T := signer ρ W) (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)) = some sp := by
    obtain ⟨e₁, e₂⟩ := mapM_at hs 0
    rw [e₁]
    refine val_mapM g _ _ _ fun C m => ?_
    have := e₂ C m
    obtain ⟨j, c⟩ := lead_held m
    simp only [c] at this ⊢
    exact this
  have len : (flat (g (.h (.dealDraw rs .root)) :: κ ++ sp)).length ≤ 32 * (setting ρ W).width := by
    have a : κ.length = (others i).length := by rw [(mapM_at hκ 0).1, List.length_map]
    have b : sp.length = (held i).length := by rw [(mapM_at hs 0).1, List.length_map]
    have c : (others i).length < (List.finRange (setting ρ W).n).length :=
      List.length_filter_lt_length_iff_exists.2 ⟨i, List.mem_finRange i, by simp⟩
    have d : (held i).length ≤ (pieceSets (setting ρ W)).length := List.length_filter_le ..
    rw [List.length_finRange] at c
    rw [flat_length, List.cons_append, List.length_cons, List.length_append, a, b, Setting.width]; omega
  obtain rfl : flat (g (.h (.dealDraw rs .root)) :: κ ++ sp) = b := Option.some.inj ((Witness.Controls.val_unbox g seed _ _ len).symm.trans hb)
  rw [keys_flat] at hl
  simp only [roundKeys, roundWhy, val_bind, hκ, sp', pads', val_H, Option.bind_some, val_pure]
  rw [passes_on, passes_on, passes_on]
  · exact load_nobody g hl
  · exact naming_none g fun j _ => (val_test_some ..).2 fun C _ => t₂ C
  · refine naming_none g fun j _ => ?_
    cases c : e j with
    | none => rfl
    | some op => simp only [Option.elim_some, val_bind, val_H, Option.bind_some]; exact (val_test_some ..).2 (heads j op c)
  · exact orSay_none g ((val_test_some ..).2 t₁)
end Rime.Shake.Reasons
