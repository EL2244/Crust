import Refine.Freshet.Proof.Carry.Values
import Refine.Freshet.Proof.Game.Dealt.Layout
/-! # The hashes of the votes on the tables -/
noncomputable section
namespace Refine.Freshet.Whole.Votes
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
variable [Lock] {Y : Setting}

variable {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {sid own : Bytes}
/-- The oracles of a vote. -/
abbrev voting (a : Rho × Mat) (T : Y.Table) (κ : Fin Y.U) (sid own : Bytes) : Oracles := tabled a T κ sid own 0 fun _ _ => none
def labels : List String := ["freshet/commit", "freshet/draw", "freshet/table", "freshet/digest", "freshet/multipliers",
  "freshet/tag", "freshet/check", "freshet/key", "freshet/salt", "freshet/pad"]
omit [Lock] in
theorem labels_apart : ∀ s ∈ labels, (∀ s' ∈ labels, label s = label s' → s = s') ∧ label s ≠ label "freshet/spice" := by decide
theorem form_label {pd : Dig} {z : Point Y.G} {s x} (h : form κ sid own pd z = some (s, x)) : s ∈ labels := by
  unfold form at h
  split at h <;> (try split at h) <;> cases h <;> decide
def formMark (T : Y.Table) (κ : Fin Y.U) (sid own : Bytes) : Mark := Mark.or (fun _ _ => none) fun s x =>
  if h : ∃ z, form κ sid own 0 z = some (s, x) then some (shown h.choose (T h.choose)) else none
theorem mark_label {s x} (h : (formMark T κ sid own s x).isSome) : s ∈ labels := by
  rw [formMark, Mark.or, Option.none_or] at h
  split at h
  · next c => exact form_label c.choose_spec
  · cases h
/-- An input with a byte form answers from the table. -/
theorem voting_form (ok : Y.Ok) (z : Point Y.G) {s x} (h : form κ sid own 0 z = some (s, x)) :
    (∀ n, bytesG (voting a T κ sid own) s x n = Refine.Nilas.first ((shown z (T z)).1[·]!) n) ∧
      ∀ b n, valsG (voting a T κ sid own) s x b n = (List.range n).map ((shown z (T z)).2[·]!) := by
  have c : ∃ z, form κ sid own 0 z = some (s, x) := ⟨z, h⟩
  have e : c.choose = z := form_injective ok c.choose_spec h
  have m := marked_g (O := based Y a) (x := x) (k := formMark T κ sid own) fun s' e hs =>
    (labels_apart s' (mark_label hs)).1 s (form_label h) e
  simp only [formMark, Mark.or, Option.none_or, dif_pos c, Option.elim_some] at m
  subst e
  exact ⟨fun n => congrArg (Refine.Nilas.first · n) m.1, fun b n => congrArg (List.map · _) (m.2.2 b)⟩
omit [Lock] in
theorem first_ofFn {n : ℕ} (v : Fin n → Fin 256) : Refine.Nilas.first ((List.ofFn v)[·]!) n = .ofFn v :=
  congrArg List.ofFn (funext fun i => by simp)
theorem spice_eq (seed : Bytes) (lock : ℕ) (d : Bytes) : spice (voting a T κ sid own) seed lock d = spice Y.O seed lock d := by
  have m := marked_g (O := based Y a) (s := "freshet/spice") (x := seed ++ le 1 lock ++ d) (k := formMark T κ sid own)
    fun s' e hs => ((labels_apart s' (mark_label hs)).2 e).elim
  have m' := marked_g (O := Y.O) (s := "freshet/spice") (x := seed ++ le 1 lock ++ d)
    (k := fun s _ => if s = "freshet/rho" then some (.ofFn a.1, []) else none) fun s' e hs => by
      split at hs
      · next c => subst c; exact absurd e (by decide)
      · cases hs
  rw [formMark, Mark.or, Option.none_or, dif_neg fun ⟨z, c⟩ => absurd (form_label c) (by decide), Option.elim_none] at m
  rw [if_neg (by decide), Option.elim_none] at m'
  exact congrArg (Refine.Nilas.first · 16) (m.1.trans m'.1)
variable (ok : Y.Ok)
include ok
theorem digest_eq (tab M : Bytes) : Spec.digest (voting a T κ sid own) tab M = .ofFn (T (.g (.digest (tab ++ M))) : Dig) :=
  ((voting_form ok (.g (.digest (tab ++ M))) rfl).1 64).trans (first_ofFn _)
theorem check_eq (d : Dig) (j : Party Y) (y : F) :
    Spec.check (voting a T κ sid own) (.ofFn d) 0 (j + 1) y = .ofFn (T (.g (.check d j y)) : Fin 32 → Fin 256) :=
  ((voting_form ok (.g (.check d j y)) rfl).1 32).trans (first_ofFn _)
theorem key_eq (d : Dig) (j : Party Y) (y : F) :
    Spec.check (voting a T κ sid own) (.ofFn d) 1 (j + 1) y = .ofFn (T (.g (.key d j y)) : Fin 24 → Fin 256) :=
  ((voting_form ok (.g (.key d j y)) rfl).1 24).trans (first_ofFn _)
theorem salt_eq (d : Dig) (φ : Fin (Y.s.f + 1) → F) :
    Spec.salt (voting a T κ sid own) (.ofFn d) (.ofFn φ) = .ofFn (T (.g (.salt d φ)) : Core.Salt) :=
  ((voting_form ok (.g (.salt d φ)) rfl).1 48).trans (first_ofFn _)
theorem tag_eq (d : Dig) (b : Bool) (i j : Party Y) (y : F) :
    Spec.tag (voting a T κ sid own) (.ofFn d) b.toNat (spice Y.O own b.toNat (.ofFn d)) (i + 1) (j + 1) y =
      .ofFn (T (.g (.tag d b i j y)) : Fin 10 → Fin 256) :=
  ((voting_form ok (.g (.tag d b i j y)) rfl).1 10).trans (first_ofFn _)
theorem pad_eq (d : Dig) (j : Party Y) (y : F) (i : Fin (Y.s.groups * 256)) :
    (Spec.pad (voting a T κ sid own) (.ofFn d) (j + 1) y Y.s.width)[i.val]! = (T (.g (.pad d j y)) : Vec Y.s.groups Fq) i := by
  rw [Spec.pad, (voting_form ok (.g (.pad d j y)) rfl).2, Refine.RangeKeys.range_map_get _ (by
    have := i.isLt; unfold Spec.Setting.width; omega)]
  show (List.ofFn (T (.g (.pad d j y)) : Vec Y.s.groups Fq))[i.val]! = _
  rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  rfl
theorem multiplier_eq (d : Dig) (k : Fin 2) : multiplier (voting a T κ sid own) (.ofFn d) k = (T (.g (.mult d)) : Fin 2 → F) k := by
  rw [multiplier, (voting_form ok (.g (.mult d)) rfl).2, ← ok.coords (T (.g (.mult d)) k), ofVals, ofVals]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc := Finset.mem_range.1 hc
  rw [Refine.RangeKeys.range_map_get _ (by omega), Nat.zero_add]
  congr 3
  fin_cases k <;> interval_cases c <;> simp [shown, flat]

end Refine.Freshet.Whole.Votes
