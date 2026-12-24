import Common.Hops.Proof.ToolsHold
import MoulinMajority.Strong.Proof.WrapIdeal
import MoulinMajority.Proof.Reduction.OneSplit
/-! # One key at a time -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf)
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
open Moulin.Proof.OneKey (Apart' fixed_play lazy_le_sum lazy_second val_fsum fixed_second' fixed_below_ask)
open MoulinMajority.OnBytes (oneHost oneHost_key oneHost_under split_step answer_length)
open Common.Hop (second play)
open Shared.Gauss.Core (avg_map)
variable (C : Caps) (κ : ℕ)

abbrev Listed := List KeyState × List (ℕ × Bytes)
def listing (C' : Caps) (x : Call) (σ : Listed) : Box.X (x.Reply × Listed) :=
  (fun y => (y.1, y.2, shown σ.1 x y.1 ++ σ.2)) <$> IdealSigner.answer C' (IdealSigner.step C) x σ.1
def won (o : ℕ × Many) (σ : Listed) : Box.X Bool := (σ.1[o.1]?.bind (·.live)).elim (pure false) fun k =>
  outnumber (fun y => call (Ora.h y)) k.1 (fun mu => σ.2.count (o.1, mu)) o.2
def pick (o : ℕ × Many) : ℕ × Many := if o.1 = κ then (0, o.2) else (1, [], [])
def forKey (m : List KeyState) : (x : Call) → x.Reply → List (ℕ × Bytes)
  | .under j y, r => if j = κ then shown m (.under 0 y) r else []
  | _, _ => []
theorem serve_listed {α : Type} (G : (z : Empty ⊕ Ora) → Two Nothing Ora.Ans z) (p : Box.X α) (m : Listed) :
    fixed G ((Reduction.below p).serve (Hop.under Nothing (listing C (one C))) m) = (fixed (fun z => G (.inr z)) p).map (·, m) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, m) a).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem nest_listed (G : (z : Empty ⊕ Ora) → Two Nothing Ora.Ans z) (x : Call) (l m rel) :
    fixed G (Law.nest (oneHost C κ) (Hop.under Nothing (listing C (one C))) x (l, m, rel)) =
      (fixed G (Law.nest (oneHost C κ) (Hop.under Nothing (IdealSigner.answer (one C) (IdealSigner.step C))) x (l, m))).map
        fun r => (r.1, r.2.1, r.2.2, forKey κ m x r.1 ++ rel) := by
  simp only [Law.nest, fixed_map]
  rcases x with z | cls | ⟨j, y⟩
  · refine (PMF.pure_map ..).trans (Eq.symm ?_)
    rw [PMF.map_comp]; exact PMF.pure_map ..
  · rw [oneHost_key]; split_ifs
    · simp only [fixed_below_ask, listing, fixed_map, PMF.map_comp]; rfl
    · simp only [serve_listed, OnBytes.serve_below, PMF.map_comp]; rfl
  · rw [oneHost_under]; split_ifs with h
    · simp only [fixed_below_ask, listing, fixed_map, PMF.map_comp, comp_def, forKey, if_pos h]
    · simp only [serve_listed, OnBytes.serve_below, PMF.map_comp, comp_def, forKey, if_neg h, List.nil_append]
theorem count_shown (l : List KeyState) (x r mu) : (forKey κ l[κ]?.toList x r).count (0, mu) = (shown l x r).count (κ, mu) := by
  rcases x with _ | _ | ⟨j, _ | _ | _ | _ | (_ | _ | _ | ⟨no, i⟩)⟩ <;> try (simp only [forKey]; (try split_ifs) <;> rfl)
  rcases r with _ | _ | z <;> try (simp only [forKey]; split_ifs <;> rfl)
  simp only [forKey, shown]
  split_ifs with h
  · subst h
    rw [show l[j]?.toList[0]? = l[j]? by cases l[j]? <;> rfl]
    split <;> simp [List.count_cons]
  · split <;> simp [h]
theorem splits : Splits := by
  intro C B
  let ν : (z : Empty ⊕ Ora) → PMF (Two Nothing Ora.Ans z) := laws (fun e => e.elim) Ora.law
  let run (κ : ℕ) : Prog (Empty ⊕ Ora) (Two Nothing Ora.Ans) Bool := play (pure ((), [], [], []))
    (Law.nest (oneHost C κ) (Hop.under Nothing (listing C (one C)))) (fun o s => second (won (pick κ o) s.2)) B
  have right (κ : ℕ) : (idealGame (one C)).chance ((oneKey C κ).run B) = (lazy ν (run κ) (fun _ => none) true).toReal :=
    (comp_on ..).trans (chance_on ..)
  simp only [right]
  rw [idealGame, chance_on, ← lazy_second Common.Hop.tools (V₀ := Nothing) (fun e => e.elim),
    ← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) (lazy_le_sum ν _ fun G => ?_)
  simp only [run, fixed_second', fixed_play, fixed_pure, avg_pure]
  refine (val_le_rel (fun s t => s = t ∧ s.1.length ≤ C.keys) (h' := fun x s => fixed (fun z => G (.inr z)) (listing C C x s))
    (fin' := fun o σ => ∑ κ ∈ Finset.range C.keys, if o.1 = κ then fixed (fun z => G (.inr z)) (won o σ) true else 0) ?_ ?_ _ _ ([], [])
    ⟨rfl, Nat.zero_le _⟩).trans ?_
  · rintro o σ _ ⟨rfl, hl⟩
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · exact le_rfl
    · rw [List.getElem?_eq_none (hl.trans (by simpa using h))]; exact pure_le nofun
  · rintro x σ _ F F' ⟨rfl, hl⟩ hF
    simp only [listing, fixed_map, avg_map]
    exact avg_le_avg fun r hr => hF _ _ _ ⟨rfl, answer_length C _ _ x σ.1 hl r hr⟩
  rw [val_fsum]
  refine Finset.sum_le_sum fun κ _ => val_le_rel (fun (σ : Listed) (t : List KeyState × Listed) => Apart' κ σ.1 (t.1, t.2.1) ∧
    ∀ mu, t.2.2.count (0, mu) = σ.2.count (κ, mu)) ?_ ?_ _ _ _ ⟨⟨rfl, fun _ _ => rfl, rfl⟩, fun _ => rfl⟩
  · rintro ⟨j, o⟩ ⟨l, rel⟩ ⟨l', m, rel'⟩ ⟨⟨-, -, (rfl : m = _)⟩, h⟩
    split_ifs with e
    · obtain rfl : j = κ := e
      simp only [won, pick, if_true, show l[j]?.toList[0]? = l[j]? by cases l[j]? <;> rfl, show ∀ mu, rel'.count _ = rel.count _ from h, le_refl]
    · exact zero_le
  · rintro x ⟨l, rel⟩ ⟨l', m, rel'⟩ F F' ⟨a, h⟩ le
    rw [nest_listed, listing, fixed_map, avg_map, avg_map]
    refine split_step C κ G x l (l', m) _ _ a fun r s t b => le _ _ _ ⟨b, fun mu => ?_⟩
    rw [List.count_append, List.count_append, show m = _ from a.2.2, count_shown, show rel'.count _ = rel.count _ from h mu]
end MoulinMajority.Strong
