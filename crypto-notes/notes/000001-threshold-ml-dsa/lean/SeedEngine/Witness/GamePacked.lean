import SeedEngine.Witness.GameSmall
/-! # Packed places in the game: a small setting

Four holders with `f = 1` all prepare, and holder 0 is corrupt. Values are residues modulo `q` in two slots. Each set of three
holders has a key for covers. One bundle carries the places of the second round. -/
noncomputable section
namespace SeedEngine.Witness.Bundle
open Common Finset Function Classical Setting Proof.Promise
open Small (Z Dg residues_Z card_Dg)
open scoped ENNReal

/-- Points of bits. -/
def spotsE : Spots (Fin 4) Bool (GaloisField 2 4) :=
  (exists_spots (GaloisField 2 4) (by rw [GaloisField.card 2 4 (by norm_num)]; simp) false).choose

/-- Points of residues. -/
def spotsQ : Spots (Fin 4) Bool Z := (exists_spots Z (by simp [q]) false).choose

/-- The check ring of bits. -/
@[reducible] def ringK : CheckRing (Fin 4) Bool :=
  ⟨GaloisField 2 4, spotsE.points, spotsE.slots.a, spotsE.slots.slot, (nodes_of_four (residues_galoisField 2 4) le_rfl).choose,
    (nodes_of_four (residues_galoisField 2 4) le_rfl).choose_spec⟩

/-- The check ring of residues. -/
@[reducible] def ringF : CheckRing (Fin 4) Bool :=
  ⟨Z, spotsQ.points, spotsQ.slots.a, spotsQ.slots.slot, (exists_nodes Z (by rw [residues_Z]; norm_num)).choose,
    (exists_nodes Z (by rw [residues_Z]; norm_num)).choose_spec.1⟩

/-- The one kind of values. -/
@[reducible] def res : Kind (Fin 4) Bool where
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

/-- Places: in each slot two of the first round and one of the second. -/
abbrev Place := Option Bool × Bool

/-- The setting. -/
@[reducible] def G : Setting where
  H := Fin 4
  f := 1
  corrupt := {0}
  σ := Bool
  base := false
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
  Place := Place
  Claim := Empty
  Tie _ := Empty
  Num := Empty
  Digit := Empty
  sort _ := ()
  claimSort := Empty.elim
  Car _ := Empty
  Las _ := Empty
  Out _ := Bool
  lasSlot _ := Empty.elim
  Stream := Place → Z
  Priv := Bool → Z
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Place → Z
  Dg := Dg
  Mac := ZMod (2 ^ 64)
  Name := Fin 4 → Dg
  Str := Place → Z
  A := Place
  B := Unit
  Bundle := Unit
  carrier _ := ⟨Z, spotsQ.points, spotsQ.slots⟩
  family := powersetCard 3 univ

instance : G.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem plus_eq : G.plus = ⟨{0}, rfl⟩ := rfl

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

/-- The program with these places, rounds and outputs. The places `(none, s)` lie in the bundle. -/
@[reducible] def prog (role : Place → G.Role res) (round : Place → ℕ) (out : Bool → Option (G.Output res)) : G.Program where
  preparers := univ
  targets := univ
  round := round
  role := role
  mask p t := t p
  maskSlot := Prod.snd
  depth := 2
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ c := c.elim
  needs _ l := l.elim
  out _ := out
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
  pair l := (match l with | .place p => p | _ => (some false, false), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none
  bundle p := if p.1 = none then some () else none
  pack _ _ := ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

/-- The profile with one program. A string holds the replies at all places. -/
@[reducible] def profile (P : G.Program) : G.Profile where
  parse x := some ⟨P, x, fun _ c => c.elim⟩
  read _ _ e := some fun | .prog p => e p | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 4

/-- A wire in slot `s` with pieces `a` and the constant `k`. -/
def wire (s : Bool) (a : G.Sets → G.Stream → Z) (k : G.Replies → Z) : G.Wire res where
  slot := s
  piece U t _ _ := a U t
  carried _ c := c.elim
  lasting _ l := l.elim
  const := k
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

variable {ρ : Place → G.Role res} {r : Place → ℕ} {out : Bool → Option (G.Output res)}

theorem wire_none (s p k) (h : G.Hand) (e : G.Replies) : (prog ρ r out).wire (wire s p k) none h e = ∑ U, p U (h.t U) + k e := by
  simp [Program.wire, wire, Points.at]

theorem placed {l : Prop} (w : G.Wire res) : (prog ρ r out).Placed l w := ⟨fun _ c => c.elim, fun _ l => l.elim⟩

theorem last_eq : (prog ρ r out).last = 2 := by simp [Program.last, Program.closing, Program.span, Program.height]

theorem not_linked : ¬ (prog ρ r out).Linked := by simp [Program.Linked]

/-- The rule on spare parties: each set of three or four holders has two members, and these have a key with each other holder. -/
theorem spare : (prog ρ r out).Spare := by
  refine ⟨by simp, by simp, fun B hB => (mem_powersetCard.1 hB).2, fun A _ hA => ?_⟩
  obtain ⟨O, hO, e⟩ := exists_subset_card_eq (s := A) (n := 2) (by simp at hA; omega)
  exact ⟨O, hO, e, fun j _ hj => mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem hj, e]⟩⟩

theorem when_bundle {n : ℕ} (h : ∀ s, r (none, s) = n) : (prog ρ r out).when (.bundle ()) = n := by
  refine le_antisymm (Finset.sup_le fun p hp => ?_) (h false ▸ Finset.le_sup (f := r) (by simp))
  obtain ⟨a, s⟩ := p
  obtain rfl : a = none := by simpa using hp
  exact (h s).le

theorem shape {n : ℕ} (h : ∀ s, r (none, s) = n) (fit : ∀ p, (prog ρ r out).Fitted p ∧ r p ≤ 2)
    (ho : ∀ o u, out o = some u → u.knows = ∅)
    (hp : ∀ s, ∃ φ : G.Form res, (ρ (none, s) = .kept univ φ ∨ ρ (none, s) = .opened univ φ .fixed) ∧ φ.All (·.slot = s)) :
    (prog ρ r out).Shape (profile (prog ρ r out)) where
  preparers := ⟨Subset.refl _, by simp⟩
  places := fit
  depth := one_le_two
  claims c := c.elim
  outputs _ o u k := ⟨placed _, fun j hj => by rw [ho o u k] at hj; exact absurd hj (notMem_empty _)⟩
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, by simp⟩
  narrow := ⟨Subset.refl _, by simp⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by rw [if_neg (by simp [Program.Folds])]; exact .inr (by simp)
  packs p b k := by
    obtain ⟨a, s⟩ := p
    obtain rfl : a = none := by simpa using k
    obtain ⟨φ, e | e, all⟩ := hp s <;> exact ⟨spare, by simp only [Program.Packs, e]; exact ⟨(h s).trans (when_bundle h).symm, all⟩⟩

theorem separates (h : ∀ S φ, ρ (some false, false) ≠ .kept S φ ∧ ∀ a, ρ (some false, false) ≠ .opened S φ a) :
    (prog ρ r out).Separates := fun c W v _ b k l e => by
  have zero : ∀ l, (prog ρ r out).pair l = ((some false, false), none) → ((prog ρ r out).row c none W v l).value = 0 := fun l e => by
    cases l with
    | claim n => exact n.elim
    | layer j i => exact i.elim0
    | place p =>
      obtain rfl : p = (some false, false) := congrArg Prod.fst e
      simp only [Program.row]
      split
      exacts [absurd ‹_› (h _ _).1, absurd ‹_› ((h _ _).2 _), by simp [Row.value]]
    | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked, Row.value], by simp [Program.row, Row.value], r.elim]
    | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, Row.value], by simp [Program.row, Row.value], r.elim]
  by_cases z : b = ((some false, false), none)
  · exact zero l (e.trans z)
  · rw [sum_eq_single l (fun l' hl' ne => absurd ?_ ne) (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at k
    · simpa using k
    · have e' : (prog ρ r out).pair l' = b := by simpa only [mem_filter, mem_univ, true_and] using hl'
      subst e
      cases l <;> cases l' <;> first | exact absurd rfl z | exact absurd e'.symm z | exact congrArg _ (congrArg Prod.fst e')

theorem known_eq {t t' : G.Sets → G.Stream} (k : known t = known t') {U : G.Sets} (hU : U ≠ G.plus) : t U = t' U := by
  simpa [known, hU] using congrFun k U

theorem profile_ok {P : G.Program} {M : G.Matching} (h : P.Good M (profile P)) : (profile P).Ok fun _ => M where
  good x y e := by
    obtain rfl := Option.some.inj e
    refine ⟨h, (card_union_le _ _).trans (add_le_add (a := _) (b := 4) (d := 0) (card_image_le.trans (card_le_univ _)) ?_)⟩
    exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ ⟨_, c, _⟩ => c.elim)).le
  two := show 2 ≤ 4 by decide
  used := singleton_nonempty _
  rowed := Subset.refl _

end SeedEngine.Witness.Bundle
