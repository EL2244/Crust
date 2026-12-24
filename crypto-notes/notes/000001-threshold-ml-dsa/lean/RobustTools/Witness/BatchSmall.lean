import RobustTools.Witness.BatchMet
import SeedEngine.Witness.GameSmall
/-! # A small setting for played batches

Four holders with one corrupt. Holders 0, 1 and 2 prepare, and holder 0 is corrupt. The program opens one drawn residue in one round, and
its output is a second form of the same value. A string holds the reply and the notes. -/
noncomputable section
namespace RobustTools.Witness.Batch
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting SeedEngine.Witness
open SeedEngine.Witness.Small (Z res ringF ringK spotsQ residues_Z)

/-- The setting. -/
@[reducible] def W : Setting := { Witness.Small.G with Str := Z × (Fin 4 → Witness.Small.Dg), Name := Fin 4 → Witness.Small.Dg }
instance : W.Chosen := ⟨⟨{0}, rfl⟩⟩
/-- The drawn residue. -/
def drawn : W.Wire res where
  slot := ()
  piece _ t _ _ := t
  carried _ _ _ := none
  lasting _ l := l.elim
  const := 0
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial
/-- The program. -/
@[reducible] def prog : W.Program where
  preparers := {0, 1, 2}
  targets := {0, 1, 2}
  round _ := 1
  role _ := .opened {0, 1, 2} ⟨[], [drawn]⟩ .bare
  mask _ _ := 0
  maskSlot _ := ()
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ l := l.elim
  out _ _ := some ⟨drawn, none, ∅⟩
  early _ _ := ()
  late _ _ := ()
  dealers := ∅
  numbers _ := ∅
  weight _ l := l.elim
  bit _ l := l.elim
  factor _ l := l.elim
  side ι := ι.2.elim
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := {0, 1, 2}
  narrow := {0, 1, 2}
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none
@[reducible] def profile : W.Profile where
  parse x := some ⟨prog, x, fun _ _ => (default, false)⟩
  read _ _ e := some fun | .prog _ => e.1 | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 4
/-- Salts of eight bytes, and strings of locks from a given type. -/
@[reducible] def more (S : Type) [Fintype S] [Inhabited S] : Extra W where
  Salt := Witness.Small.Dg
  Seed := S
  entry := ()
  notes e := e.2
  least := 16
  large c := by
    rcases c with _ | _ | r
    · exact (Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 4 (by norm_num))).ge
    · exact le_of_le_of_eq (by norm_num [SeedEngine.q]) (ZMod.card SeedEngine.q).symm
    · exact r.elim
/-- No piece is matched: the hidden stream is the rest. -/
def matching (_ : W.Program) : W.Matching := ⟨0, fun t => t W.plus, 0, 0⟩

theorem wire_eq (o) (h : W.Hand) (e) : prog.wire drawn o h e = spotsQ.points.at (spotsQ.slots.a ()) o h.t := by
  simp [Program.wire, drawn]
theorem last_eq : prog.last = 1 := by simp [Program.last, Program.closing, Program.span, Program.height]
theorem not_linked : ¬ prog.Linked := by simp [Program.Linked]
theorem row_eq (c o V v l) : prog.row c o V v l = ⟨[], fun _ =>
    match c, l with
    | .odd _, .place _ => spotsQ.points.at (spotsQ.slots.a ()) o V.t - prog.replies v ()
    | _, _ => 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p =>
    rcases c with _ | _ | r
    · rfl
    · simp [Program.row, Program.formRow, Program.linear, Program.masked, Setting.only, wire_eq]
    · exact r.elim
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked]; rfl, rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow]; rfl, rfl, r.elim]
theorem entries_eq (c o V v s) : prog.entries c o V v s = [] := by simp [Program.entries, row_eq]
/-- The one tested wire in use is the weight times the value less the reply. -/
theorem tested_eq (o V v i s) : prog.tested (.odd ()) o V v i s = if i = some none then
    ((v.step 1).coins (.odd ())).1.1 () * (spotsQ.points.at (spotsQ.slots.a ()) o V.t - prog.replies v ()) else 0 := by
  rcases i with _ | _ | i
  · simp [Program.tested, not_linked]
  · simp only [Program.tested, Program.Folds, ne_eq, not_true, if_false, if_true, entries_eq, Program.batch, List.map_nil,
      List.sum_nil, zero_sub, neg_neg]
    rw [sum_map_toList, sum_eq_single (.place ()) (fun l _ hl => by rw [row_eq]; cases l <;> simp at hl ⊢) (by simp), row_eq]
    simp [Program.omega]
  · simp [Program.tested, Program.Folds]

theorem shape : prog.Shape profile where
  preparers := ⟨Subset.refl _, Witness.Small.three⟩
  places p := by
    simp [Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.span, Program.Placed, drawn]
    exact ⟨.odd (), rfl⟩
  depth := le_rfl
  claims c := c.elim
  outputs _ _ u e := by cases e; exact ⟨⟨by simp [drawn], fun _ l => l.elim⟩, by simp⟩
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, Witness.Small.three⟩
  narrow := ⟨Subset.refl _, le_trans (by decide : 1 + 1 ≤ 2 * 1 + 1) Witness.Small.three⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o V v s := by rw [if_neg (by simp [Program.Folds])]; exact .inl (entries_eq ..)

theorem good : prog.Good (matching prog) profile := by
  have no : ¬ prog.Matched () := by simp [Program.Matched]
  have same : ∀ h h', (matching prog).Alike h h' → h = h' := fun h h' k => by
    have t : h.t = h'.t := funext fun U => by
      by_cases e : U = W.plus
      · rw [e]; exact k.2.1
      · simpa [known, e] using congrFun k.1 U
    have c := k.2.2.1
    have v := k.2.2.2
    cases h; cases h'; cases t; cases c; cases v; congr; exact Subsingleton.elim _ _
  refine ⟨shape, fun c V v _ b h l e => ?_, fun _ _ _ c => c.elim, fun t => ?_, fun _ _ _ _ _ _ _ _ k => absurd k no,
    ⟨fun h h' _ k => ?_, fun _ ⟨_, _, k⟩ => by cases k⟩, fun h h' x named r _ k _ => ?_, fun _ h h' e _ k _ => ?_,
    fun k => absurd k not_linked⟩
  · by_cases k : l = .place ()
    · subst k
      rw [sum_eq_single (.place ()) (fun l _ k => by rw [row_eq]; cases l <;> simp [Row.value] at k ⊢)
        (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
      simpa using h
    · rw [row_eq]; cases l <;> simp [Row.value] at k ⊢
  · exact ⟨fun b k _ => by simpa [matching, Setting.pick] using k, fun m => ⟨t W.plus, by simp [matching, Setting.pick], fun p k => absurd k no⟩⟩
  · obtain rfl := same _ _ k
    exact ⟨fun x x' e e' p ⟨S, φ, k⟩ => (by cases k), fun e e' p S term ws cut k => (by cases k), by simp, by simp, by simp⟩
  · obtain rfl := same _ _ k
    simp
  · obtain rfl := same _ _ k
    exact ⟨fun _ => ⟨⟨nofun, fun _ _ => rfl⟩, rfl⟩, fun c => c.elim, nofun, fun ι => ι.2.elim⟩

/-- **The small setting meets all premises.** -/
theorem smallMet (S : Type) [Fintype S] [Inhabited S] : W.Ok ∧ profile.Ok matching ∧ (∀ x y, profile.parse x = some y → Extra.Robust y.prog ∧ ¬ y.prog.Linked) ∧
    1 ≤ (more S).least ∧ ∀ c, (more S).least ≤ residues (W.ring c).Λ := by
  refine ⟨{ Witness.Small.ok with }, ⟨fun x y e => ?_, by decide, singleton_nonempty _, Subset.refl _⟩, fun x y e => ?_, show 1 ≤ 16 by decide, fun c => ?_⟩
  · cases e
    exact ⟨good, Exact.fields_le (G := W) _ fun _ _ => rfl⟩
  · cases e
    exact ⟨⟨fun k => k (), rfl, fun _ ⟨_, _, _, k⟩ => (by cases k), fun _ l => l.elim⟩, not_linked⟩
  · rcases c with _ | _ | r
    exacts [(residues_galoisField 2 4).ge, le_of_le_of_eq (by norm_num [SeedEngine.q]) residues_Z.symm, r.elim]

end RobustTools.Witness.Batch
