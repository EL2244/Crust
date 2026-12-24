import SeedEngine.Witness.GamePackedLeak
import SeedEngine.Witness.ProgramBundled
/-! # Too many slots: the rules without the cap, and a small setting

The rule on spare parties asks for at most `f + 1` slots. This file states all rules but this cap, and gives a program that meets
them. Five holders with `f = 1` all prepare, and holder 0 is corrupt. Values are residues modulo `q` in three slots, and each set of
four holders has a key for covers. Holder 0 sends a note in round 1. A place of round 2 keeps the note times a lasting wire. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

section Rules
variable {G : Setting} [G.Chosen]

/-- The rule on spare parties without the cap on slots. -/
def Roomy (P : G.Program) : Prop :=
  let κ := Fintype.card G.σ
  2 * G.f + κ ≤ #P.preparers ∧ (∀ B ∈ G.family, #B = κ + 1) ∧
  ∀ A ⊆ P.preparers, #P.preparers ≤ #A + G.f → ∃ O ⊆ A, #O = κ ∧ ∀ j ∈ P.preparers, j ∉ O → insert j O ∈ G.family

/-- All rules for a program but the cap. With no bundle it meets all rules, and its bundles meet the other rules on packed places. -/
def Uncapped (P : G.Program) (M : G.Matching) (X : G.Profile) : Prop :=
  (bundled P (fun _ => none) P.pack).Good M X ∧ ∀ p b, P.bundle p = some b → Roomy P ∧ P.Packs p b

/-- All premises on a profile but the cap. -/
structure OkUncapped (X : G.Profile) (M : G.Program → G.Matching) : Prop where
  good : ∀ x y, X.parse x = some y → Uncapped y.prog (M y.prog) X ∧ #y.fields ≤ X.width
  two : 2 ≤ X.width
  used : X.used.Nonempty
  rowed : X.rowed ⊆ X.used

/-- **Only the cap is left out.** A program meets all rules exactly if it meets these and, if it packs a place, the cap. -/
theorem good_iff_cap {P : G.Program} {M : G.Matching} {X : G.Profile} :
    P.Good M X ↔ Uncapped P M X ∧ ∀ p b, P.bundle p = some b → Fintype.card G.σ ≤ G.f + 1 :=
  ⟨fun h => ⟨⟨good_bundled h nofun, fun p b k => let ⟨⟨a, _, c⟩, d⟩ := h.shape.packs p b k; ⟨⟨a, c⟩, d⟩⟩,
      fun p b k => (h.shape.packs p b k).1.2.1⟩,
    fun ⟨⟨h, a⟩, c⟩ => good_bundled (P := bundled P (fun _ => none) P.pack) (bundle := P.bundle) (pack := P.pack) h fun p b k =>
      ⟨⟨(a p b k).1.1, c p b k, (a p b k).1.2⟩, (a p b k).2⟩⟩

/-- The same for a profile. -/
theorem ok_iff {X : G.Profile} {M : G.Program → G.Matching} :
    X.Ok M ↔ OkUncapped X M ∧ ∀ x y, X.parse x = some y → ∀ p b, y.prog.bundle p = some b → Fintype.card G.σ ≤ G.f + 1 :=
  ⟨fun h => ⟨⟨fun x y k => ⟨(good_iff_cap.1 (h.good x y k).1).1, (h.good x y k).2⟩, h.two, h.used, h.rowed⟩,
      fun x y k => (good_iff_cap.1 (h.good x y k).1).2⟩,
    fun ⟨h, c⟩ => ⟨fun x y k => ⟨good_iff_cap.2 ⟨(h.good x y k).1, c x y k⟩, (h.good x y k).2⟩, h.two, h.used, h.rowed⟩⟩
end Rules

namespace Cap
open Small (Z Dg residues_Z card_Dg)

/-- Points of bits. -/
def spotsE : Spots (Fin 5) (Fin 3) (GaloisField 2 4) :=
  (exists_spots (GaloisField 2 4) (by rw [GaloisField.card 2 4 (by norm_num)]; simp) 0).choose

/-- Holder `j` stands at `j + 1`, and the slots at 0, `-1` and `-2`. -/
def spotsQ : Spots (Fin 5) (Fin 3) Z := primeSpots q 5 3 (by norm_num)

/-- The check ring of bits. -/
@[reducible] def ringK : CheckRing (Fin 5) (Fin 3) :=
  ⟨GaloisField 2 4, spotsE.points, spotsE.slots.a, spotsE.slots.slot, (nodes_of_four (residues_galoisField 2 4) le_rfl).choose,
    (nodes_of_four (residues_galoisField 2 4) le_rfl).choose_spec⟩

/-- The check ring of residues. -/
@[reducible] def ringF : CheckRing (Fin 5) (Fin 3) :=
  ⟨Z, spotsQ.points, spotsQ.slots.a, spotsQ.slots.slot, (exists_nodes Z (by rw [residues_Z]; norm_num)).choose,
    (exists_nodes Z (by rw [residues_Z]; norm_num)).choose_spec.1⟩

/-- The one kind of values. -/
@[reducible] def res : Kind (Fin 5) (Fin 3) where
  V := Z
  P := Z
  pts := spotsQ.points
  slot := spotsQ.slots.a
  isSlot := spotsQ.slots.slot
  W := ⊤
  pr := .id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- The setting. -/
@[reducible] def G : Setting where
  H := Fin 5
  f := 1
  corrupt := {0}
  σ := Fin 3
  base := 0
  S := Unit
  kind _ := res
  Mod := Unit
  modulus _ := .large 0
  R := Empty
  K := ringK
  F _ := ringF
  more := Empty.elim
  E := GaloisField 2 4
  ptsE := spotsE.points
  slotE := spotsE.slots.a
  isSlotE := spotsE.slots.slot
  prE := (bits spotsE).pr
  prE_one := (congrArg (bits spotsE).pr (map_one (algebraMap (ZMod 2) (GaloisField 2 4))).symm).trans ((bits spotsE).pr_up (1 : ZMod 2))
  ptsQ _ := spotsQ.points
  slotQ _ := spotsQ.slots.a
  isSlotQ _ := spotsQ.slots.slot
  embE := .id _
  embQ _ := .id _
  θ _ := Fin.elim0
  w := 1
  star := 1
  deep := 0
  top := 0
  Place := Bool
  Claim := Empty
  Tie _ := Empty
  Num := Empty
  Digit := Empty
  sort _ := ()
  claimSort := Empty.elim
  Car _ := Empty
  Las _ := Unit
  Out _ := Unit
  lasSlot _ _ := 0
  Stream := Z
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Unit
  Dg := Dg
  Mac := ZMod (2 ^ 64)
  Name := Fin 5 → Dg
  Str := Z
  A := Unit
  B := Unit
  Bundle := Unit
  carrier _ := ⟨Z, spotsQ.points, spotsQ.slots⟩
  family := powersetCard 4 univ

instance : G.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem ok : G.Ok where
  one := le_rfl
  within := Subset.refl _
  field := Field.toIsField (GaloisField 2 4)
  char := inferInstanceAs (CharP (GaloisField 2 4) 2)
  order := orderOf_one
  pointE _ := rfl
  slotE _ := rfl
  pointQ _ _ := rfl
  slotQ _ _ := rfl
  free _ _ _ := Subsingleton.elim _ _
  sizes _ := Proof.largeFits 0

/-- The lasting wire times the note. -/
def scaled : G.Wire res where
  slot := 0
  piece _ _ _ _ := 0
  carried _ c := c.elim
  lasting _ _ e := some ⟨.mulLeft (e false), fun _ _ => mul_left_comm .., fun _ _ => mul_left_comm .., fun _ _ => trivial⟩
  const := 0
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The mask plus the reply. -/
def kept : G.Wire res where
  slot := 0
  piece _ t _ _ := t
  carried _ c := c.elim
  lasting _ _ _ := none
  const e := e true
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The note of holder 0, and the kept place. -/
@[reducible] def role : Bool → G.Role res
  | false => .note 0 fun _ _ _ => 0
  | true => .kept univ ⟨[], [scaled]⟩

/-- The program with the bundles `b`. Its output is the kept value. -/
@[reducible] def prog (b : Bool → Option Unit) : G.Program where
  preparers := univ
  targets := univ
  round p := cond p 2 1
  role := role
  mask _ t := t
  maskSlot _ := 0
  depth := 2
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ c := c.elim
  needs _ _ := True
  out _ _ := some ⟨kept, none, ∅⟩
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
  wide := univ
  narrow := univ
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none
  bundle := b
  pack _ _ := ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

/-- The kept place lies in the bundle. -/
abbrev packed : Bool → Option Unit := fun p => cond p (some ()) none

/-- No place lies in the bundle, so the kept place is sent under pads. -/
abbrev flat : Bool → Option Unit := fun _ => none

/-- The profile. A string is the reply at the one place of a round. -/
@[reducible] def profile (b : Bool → Option Unit) : G.Profile where
  parse x := some ⟨prog b, x, fun _ c => c.elim⟩
  read _ _ e := some fun | .prog _ => e | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-- The hidden stream is the matched piece. -/
def matching : G.Matching := ⟨fun t _ => t G.plus, 0, 0, 0⟩

variable {b b' : Bool → Option Unit}

theorem not_linked : ¬ (prog b).Linked := by simp [Program.Linked]

theorem sealed : (prog b).Sealed := fun p => by cases p <;> trivial

theorem last_eq : (prog b).last = 2 := by simp [Program.last, Program.closing, Program.span, Program.height]

theorem row_none (c o W v l) (h : l ≠ .place true) : (prog b).row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => cases p; exacts [rfl, absurd rfl h]
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem roomy : Roomy (prog b) := by
  refine ⟨by simp, fun B hB => (mem_powersetCard.1 hB).2, fun A _ hA => ?_⟩
  obtain ⟨O, hO, e⟩ := exists_subset_card_eq (s := A) (n := 3) (by simp at hA; omega)
  exact ⟨O, hO, e, fun j _ hj => mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem hj, e]⟩⟩

theorem when_bundle : (prog packed).when (.bundle ()) = 2 :=
  (round_bundle (P := prog packed) (p := true) rfl fun p k => by cases p; exacts [absurd k nofun, rfl]).symm

theorem shape : (prog flat).Shape (profile b) where
  preparers := ⟨Subset.refl _, by simp⟩
  places p := by
    cases p
    · exact ⟨⟨le_rfl, mem_univ _⟩, one_le_two⟩
    · refine ⟨⟨one_le_two, ⟨Subset.refl _, by simp, fun _ => by simp⟩, ⟨nofun, fun w k => ?_⟩, .odd (), rfl⟩, le_rfl⟩
      cases List.mem_singleton.1 k
      exact ⟨fun _ c => c.elim, fun _ _ _ _ => ⟨⟨sealed, fun ⟨_, _, k⟩ => nomatch k⟩, trivial, rfl⟩⟩
  depth := one_le_two
  claims c := c.elim
  outputs _ _ _ k := by cases k; exact ⟨⟨fun _ c => c.elim, nofun⟩, nofun⟩
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, by simp⟩
  narrow := ⟨Subset.refl _, by simp⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by rw [if_neg (by simp [Program.Folds])]; exact .inr (by simp)

theorem separates : (prog b).Separates := fun c W v _ a h l e => by
  by_cases k : l = .place true
  · subst k
    rw [sum_eq_single (.place true) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
      (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
    simpa using h
  · simp [row_none _ _ _ _ _ k, Row.value]

/-- The true reply is the note times the lasting value, less the mask. -/
theorem truth_eq (h : G.Hand) (x e) : (prog b).truth h x e true = e false * h.las () () - ∑ U, h.t U := by
  simp [Program.truth, Program.form, Program.linear, Program.masked, Points.at, Program.wire, scaled, Program.before]

theorem output_eq (h : G.Hand) (x named r) :
    (prog b).wire kept none h ((prog b).run h x named (r + 2)) = named false * h.las () () := by
  have run : (prog b).run h x named (r + 2) true = named false * h.las () () - ∑ U, h.t U := by
    induction r with
    | zero =>
      have f : (prog b).Formed true := trivial
      have g : ¬ (prog b).Formed false := id
      simp only [Program.run, if_pos f, if_neg g, truth_eq, cond, if_true]
    | succ r ih =>
      rw [← ih, Program.run.eq_2 _ _ _ _ (r + 2)]
      exact if_neg (show 2 ≠ r + 2 + 1 by omega)
  simp [Program.wire, kept, Points.at, run]

/-- With no bundle the program meets all rules. -/
theorem good : (prog flat).Good matching (profile b) := by
  have yes : (prog flat).Matched true := trivial
  refine ⟨shape, separates, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k l m _ => ?_, ⟨fun h h' _ k => ?_,
    fun _ _ => sealed⟩, fun h h' x named r _ k l _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · exact ⟨fun a _ k => by simpa [pick, matching] using k true yes, fun m => ⟨m true, rfl, fun p k => by
      cases p; exacts [k.elim, by simp [pick, matching]]⟩⟩
  · cases p
    · exact m.elim
    rw [truth_eq, truth_eq, l, sub_right_inj, ← add_sum_erase _ _ (mem_univ G.plus), ← add_sum_erase _ _ (mem_univ G.plus),
      sum_congr rfl fun U hU => show _ = h'.t U by simpa [known, ne_of_mem_erase hU] using congrFun k.1 U, add_left_inj]
    rfl
  · refine ⟨fun _ _ _ _ p ⟨_, _, k⟩ => ?_, fun _ _ p _ _ _ _ k => ?_, fun _ _ _ _ p => ?_, fun p _ _ _ _ _ k => ?_, fun _ => rfl⟩
    all_goals cases p <;> first | rfl | (cases k; rfl) | cases k
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => (by cases p <;> cases k), by cases p <;> rfl⟩, fun d => ⟨fun c => c.elim,
      funext fun ι => ι.2.elim, fun _ => rfl, fun _ s o u k => ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' d
    cases k
    rw [output_eq, output_eq, l]

theorem shields : (prog b).Shields matching := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ => rfl, fun _ _ _ k t => by cases k; cases t⟩

theorem fields_le (x : G.Name) : #(Request.fields (G := G) ⟨prog b, x, fun _ c => c.elim⟩) ≤ 5 := by
  refine (card_union_le _ _).trans (add_le_add (a := _) (b := 5) (d := 0) (card_image_le.trans (card_le_univ _)) ?_)
  exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ ⟨_, c, _⟩ => c.elim)).le

theorem flat_ok : (profile flat).Ok fun _ => matching :=
  ⟨fun x _ e => by cases e; exact ⟨good, fields_le x⟩, show 2 ≤ 5 by decide, singleton_nonempty _, Subset.refl _⟩

/-- **The packed program meets all rules but the cap,** with `f + 2` slots. -/
theorem packed_ok : (OkUncapped (profile packed) fun _ => matching) ∧ Fintype.card G.σ = G.f + 2 := by
  refine ⟨⟨fun x _ e => ?_, show 2 ≤ 5 by decide, singleton_nonempty _, Subset.refl _⟩, rfl⟩
  cases e
  refine ⟨⟨good, fun p _ k => ⟨roomy, ?_⟩⟩, fields_le x⟩
  cases p
  · cases k
  · exact ⟨when_bundle.symm, nofun, fun w k => by cases List.mem_singleton.1 k; rfl⟩

end Cap
end SeedEngine.Witness
