import SeedEngine.Witness.ProgramFrame
import SeedEngine.Proof.PlainWires
import SeedEngine.Proof.PlainRules

/-! # A tag after the round of the weights

Four programs of one profile. Party 0 inputs a residue in round 1, a kept place reads it in round 2, which is the round of the
weights, and a tag toward party 1 reads the kept wire and a lasting wire in round 3. If `fold` holds the kept place is a product and
rings fold, and else it is a sum and no ring folds. If `few` holds the program tests the ring of residues alone. -/
noncomputable section
namespace SeedEngine.Witness.Late
open Finset Function Classical Setting Proof.Plain Sizes

/-- The places. -/
inductive Place
  | input
  | gate
  | tag

instance : Fintype Place := Fintype.ofEquiv _ (proxy_equiv% Place)

/-- The kind of values at each place. -/
@[reducible] def sort : Place → Row4
  | .tag => .tag
  | _ => .res

variable (Z : Sizes)

/-- A value for each place. -/
abbrev Vector := (p : Place) → (Z.kind (sort p)).V

/-- The names. A stream holds a residue, the key of the tag and a position for each place. A request names salts and form. -/
@[reducible] def names : Names where
  Place := Place
  Claim := Empty
  Tie := Empty
  Num := Empty
  Digit := Empty
  sort := sort
  claimSort := nofun
  Car _ := Empty
  Las _ := Unit
  Out _ := Bool
  Stream := (ZMod q × FieldF) × Vector Z
  Priv := ZMod q
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := (ZMod q × FieldF) × Vector Z
  Name := (Fin Z.N → Digest) × Bool × Bool

/-- The setting. -/
abbrev G := Z.setting (names Z)

instance : (G Z).Chosen := ⟨Z.plus⟩

/-- The drawn residue. -/
def drawn : (G Z).Wire Z.res := .drawn 0 fun t => ⟨t.1.1, trivial⟩

/-- The key of the tag, which party 1 knows. -/
def key : (G Z).Wire Z.tag := .known 0 1 fun t => ⟨t.1.2, trivial⟩

/-- The wire `μ + e` of a place. -/
def held (p : Place) (owner : Option (Fin Z.N)) : (G Z).Wire (Z.kind (sort p)) := .held (G := G Z) p 0 owner fun t => t.2 p

/-- The kept wire plus the lasting wire, as a whole value. -/
def tagged : (G Z).Wire Z.tag := ((held Z .gate none).add (Wire.last (G := G Z) .res ())).map fun _ => Z.resToTag

/-- The form of the kept place. -/
def gate : Bool → (G Z).Form Z.res
  | true => ⟨[(held Z .input (some 0), drawn Z)], []⟩
  | false => ⟨[], [held Z .input (some 0), drawn Z]⟩

/-- The places. -/
def role (fold : Bool) : (p : Place) → (G Z).Role (Z.kind (sort p))
  | .input => .input 0 fun o _ => o.priv
  | .gate => .kept univ (gate Z fold)
  | .tag => .loose univ ⟨[(key Z, tagged Z)], []⟩ (some 1)

/-- The outputs: the kept wire, the mask of the tag and its key. -/
def out : (s : Row4) → Bool → Option ((G Z).Output (Z.kind s))
  | .res, false => some ⟨held Z .gate none, none, ∅⟩
  | .tag, false => some ⟨.mask 0 none fun t => t.2 .tag, none, ∅⟩
  | .tag, true => some ⟨key Z, none, {1}⟩
  | _, _ => none

/-- The ring is left out. -/
def skips (few : Bool) : (G Z).Rg → Bool
  | .odd _ => false
  | _ => few

/-- The programs. -/
def prog (fold few : Bool) : (G Z).Program :=
  { Z.empty (names Z) with
    round := fun | .input => 1 | .gate => 2 | .tag => 3
    role := role Z fold
    mask := fun p t => t.2 p
    depth := 2
    tail := 1
    needs := fun s _ => s = .res
    out := out Z
    into := fun s c => bif skips Z few c then none else Z.ways (names Z) s c
    blocks := fun c => bif fold && !skips Z few c then List.replicate 6 8 else []
    rings := bif few then some {.odd ()} else none }

/-- The public rule from names to requests. -/
def parse : (names Z).Name → Option (G Z).Request
  | (salt, fold, few) => some ⟨prog Z fold few, salt, fun _ c => c.elim⟩

/-- The profile. Verdict may test all three rings. -/
abbrev X : (G Z).Profile := profile (parse Z) (Z.N + 1)

/-- The sources of a stream. Each place has a mask. -/
def layout : (G Z).Layout where
  Src := ZMod q × FieldF
  src t := t.1
  pack := .refl _

/-- The natural matching. -/
def matching (P : (G Z).Program) : (G Z).Matching := P.natural (layout Z) 0

variable {Z} {fold few : Bool}

theorem not_linked : ¬ (prog Z fold few).Linked := not_nonempty_empty

theorem products {p S φ} (h : (prog Z fold few).role p = .kept S φ ∨ ∃ how, (prog Z fold few).role p = .opened S φ how) :
    φ.prods.length ≤ (bif fold then 1 else 0) ∧ sort p = .res := by
  rcases h with h | ⟨how, h⟩ <;> cases p <;> cases h
  cases fold <;> exact ⟨le_rfl, rfl⟩

theorem shape : (prog Z fold few).Shape (X Z) where
  preparers := ⟨Subset.rfl, many''⟩
  places p := by
    refine ⟨?_, by cases p <;> exact Nat.le_of_ble_eq_true rfl⟩
    cases p
    case input => exact ⟨le_rfl, mem_univ _⟩
    case gate =>
      refine ⟨(by decide : 1 ≤ 2), ⟨Subset.rfl, many', fun _ => many''⟩, ?_, .odd (), rfl⟩
      cases fold
      · refine ⟨nofun, fun w hw => ?_⟩
        rcases List.mem_pair.1 hw with rfl | rfl
        exacts [placed_held _ _ _ _ _, placed_drawn _ _ _]
      · refine ⟨fun t ht => ?_, nofun⟩
        cases List.mem_singleton.1 ht
        exact ⟨placed_held _ _ _ _ _, placed_drawn _ _ _, rfl⟩
    case tag =>
      refine ⟨(by decide : 1 ≤ 3), ⟨Subset.rfl, many', fun _ => many''⟩, ⟨fun t ht => ?_, nofun⟩, fun _ _ => mem_univ _⟩
      cases List.mem_singleton.1 ht
      exact ⟨placed_known _ _ _ _, placed_map _ (placed_add (w := held Z .gate none) (w' := Wire.last (G := G Z) .res ()) _
        (placed_held _ _ _ _ _) (placed_last (prog Z fold few) trivial rfl) rfl) _, rfl⟩
  depth := (by decide : 1 ≤ 2)
  claims c := c.elim
  outputs := by
    rintro (_ | _ | _ | _) (_ | _) u ⟨⟩
    · exact ⟨placed_held _ _ _ _ _, nofun⟩
    · exact ⟨placed_mask _ _ _ _, nofun⟩
    · exact ⟨placed_known _ _ _ _, fun j hj => by cases mem_singleton.1 hj; exact known_known _ _ _⟩
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty j)
  sides ι := ι.2.elim
  wide := ⟨Subset.rfl, many''⟩
  narrow := ⟨Subset.rfl, many'⟩
  rowed _ _ _ := mem_univ _
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks c := by
    change (bif _ then List.replicate 6 8 else []).length ≤ 6 ∧ (∀ b ∈ bif _ then List.replicate 6 8 else [], _) ∧ _
    refine ⟨?_, ?_, fun _ => mem_univ _⟩ <;> cases fold && !skips Z few c <;> simp
  folds c o W v s := by
    have le (m : ℕ) (h : ∀ p S φ, ((prog Z fold few).into (sort p) c).isSome →
        ((prog Z fold few).role p = .kept S φ ∨ ∃ how, (prog Z fold few).role p = .opened S φ how) → φ.prods.length ≤ m) :=
      entries_le (prog Z fold few) c o W v s m (row_prods_le _ c o W v m h (fun a => a.elim) fun _ l => absurd l not_linked)
    cases e : fold && !skips Z few c
    · rw [if_neg (show ¬ (prog Z fold few).Folds c from fun k => k (by change cond _ _ _ = _; rw [e]; rfl))]
      refine .inl (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (le 0 fun p S φ hi hp => ?_)))
      cases fold
      · exact (products hp).1
      · change (cond (skips Z few c) none _ : Option _).isSome at hi
        rw [show skips Z few c = true by simpa using e] at hi
        cases hi
    · have b : (prog Z fold few).blocks c = List.replicate 6 8 := by change cond _ _ _ = _; rw [e]; rfl
      have a : Fintype.card (G Z).Line ≤ Fintype.card Place + (Fintype.card Empty + (2 + Fintype.card (Fin Z.N) * (parts 10 + 1))) :=
        card_line (G Z)
      have three : Fintype.card Place = 3 := (Fintype.card_congr (proxy_equiv% Place)).symm.trans (by simp)
      have l : (prog Z fold few).lines.length = Fintype.card (G Z).Line := length_toList _
      have := le 1 fun p S φ _ hp => (products hp).1.trans (by cases fold <;> simp)
      have := Z.few
      rw [three, Fintype.card_empty, Fintype.card_fin, show parts 10 + 1 = 56 from rfl] at a
      rw [if_pos (show (prog Z fold few).Folds c by rw [Program.Folds, b]; simp), b, Program.products_alone rfl]
      refine fun i hi => ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
      rw [List.prod_replicate]
      omega
  late p a _ := by
    cases p
    exacts [absurd a (by decide : ¬ 2 < 1), absurd a (by decide : ¬ 2 < 2), ⟨_, _, _, rfl⟩]
  rings R e := by
    cases few <;> cases e
    refine ⟨singleton_nonempty _, subset_univ _, fun c hc => ?_⟩
    cases c with
    | odd => exact mem_singleton_self _
    | _ =>
      rcases hc with ⟨s, hs⟩ | hc | ⟨hl, -⟩
      exacts [(nomatch hs), (hc (by cases fold <;> rfl)).elim, absurd hl not_linked]

theorem plain : (prog Z fold few).Plain (layout Z) := by
  have source {view A B} {k : Kind (Fin Z.N) (Fin 1)} (F) (g : ZMod q × FieldF → k.W) :
      (prog Z fold few).Built (layout Z) view A B (.family (G := G Z) 0 F fun t => g t.1) :=
    Program.Built.family (P := prog Z fold few) (L := layout Z) (0 : Fin 1) F g
  have input {A B : Place → Prop} (h : A .input) :
      (prog Z fold few).Built (layout Z) (prog Z fold few).pub A B (held Z .input (some 0)) :=
    Program.Built.input (P := prog Z fold few) (p := Place.input) h rfl
  have kept {A B : Place → Prop} (h : A .gate) :
      (prog Z fold few).Built (layout Z) (prog Z fold few).pub A B (held Z .gate none) :=
    Program.Built.kept (P := prog Z fold few) (p := Place.gate) h rfl
  refine ⟨⟨⟨fun a b h h' => Prod.ext h (funext fun p => h' p (by cases p <;> trivial)), fun a m => ⟨(a.1, m), rfl, fun _ _ => rfl⟩⟩,
    fun p => ?_, fun c => c.elim, fun j hj => absurd hj (notMem_empty j), fun ι => ι.2.elim, ?_, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩, ?_⟩
  · cases p
    case input => exact fun x y t t' h => rfl
    case gate =>
      cases fold
      · refine ⟨nofun, fun w hw => ?_⟩
        rcases List.mem_pair.1 hw with rfl | rfl
        exacts [input (by decide : 1 < 2), source (k := Z.res) _ fun a => ⟨a.1, trivial⟩]
      · refine ⟨fun t ht => ?_, nofun⟩
        cases List.mem_singleton.1 ht
        exact ⟨input (by decide : 1 < 2), source (k := Z.res) _ fun a => ⟨a.1, trivial⟩, rfl⟩
    case tag =>
      refine ⟨⟨fun t ht => ?_, nofun⟩, fun _ => respects_of_exact Z.tag_exact⟩
      cases List.mem_singleton.1 ht
      exact ⟨source (k := Z.tag) _ fun a => ⟨a.2, trivial⟩, Program.Built.map (P := prog Z fold few) (fun _ => Z.resToTag)
        (fun _ => map_respects_of_exact Z.res_exact _)
        (.add (kept (by decide : 2 < 3)) (Program.Built.last (P := prog Z fold few) Row4.res ()) rfl), rfl⟩
  · rintro (_ | _ | _ | _) (_ | _) u ⟨⟩
    exacts [⟨kept trivial, Z.res_exact⟩, ⟨Program.Built.loose (P := prog Z fold few) (p := Place.tag) trivial rfl, Z.tag_exact⟩,
      ⟨source (k := Z.tag) _ fun a => ⟨a.2, trivial⟩, Z.tag_exact⟩]
  · rintro p ⟨S, φ, h⟩
    cases p <;> cases h

theorem good : (prog Z fold few).Good (matching Z (prog Z fold few)) (X Z) :=
  let ⟨a, b, c, d, e⟩ := plainRules _ _ _ _ 0 shape plain
  ⟨shape, pairsSeparate _ _ (fun _ _ _ _ _ h => Z.pairs_injective _ h) fun _ _ _ => isUnit_one, fun _ _ _ c => c.elim, a, b, c, d, e,
    fun h => absurd h not_linked⟩

variable (Z)

/-- **The premises can be met.** For up to 255 holders, each `f ≥ 1` with `2f + 1` or more holders, and each `C ⊆ C⁺`, the setting
and the profile of the four programs meet the premises of the theorem. -/
theorem late_ok : (G Z).Ok ∧ ∃ M, (X Z).Ok M := by
  refine ⟨Z.setting_ok _, matching Z, profile_ok _ _ _ (by have := Z.many; have := Z.one; omega) ?_⟩
  rintro ⟨salt, fold, few⟩ y ⟨⟩
  have fields {S : Setting} (y : S.Request) (h : ∀ s c, y.prog.reads s c = none) : #y.fields ≤ Fintype.card S.H + 1 := by
    unfold Request.fields
    refine (card_union_le _ _).trans (add_le_add (card_image_le.trans (card_le_univ _)) (card_le_one.2 fun a ha => ?_))
    obtain ⟨s, c, k, -⟩ := (mem_filter.1 ha).2
    rw [h] at k
    cases k
  exact ⟨good, (fields (S := G Z) _ fun _ _ => rfl).trans_eq (congrArg (· + 1) (Fintype.card_fin _))⟩

theorem height_eq (fold few : Bool) : (prog Z fold few).height = bif fold then 6 else 0 := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) ?_
  · cases fold <;> cases few <;> cases c <;> exact Nat.le_of_ble_eq_true rfl
  · exact le_trans (by cases fold <;> exact le_rfl) (le_sup (f := fun c => ((prog Z fold few).blocks c).length) (mem_univ (.odd ())))

/-- **The tag follows the weights.** It reads a lasting wire and the wire that is kept in the round of the weights. With folds it
stands in the round of the first level, and with none it adds a round after the check. -/
theorem late_holds (fold few : Bool) :
    let P := prog Z fold few
    P.role .tag = .loose univ ⟨[(key Z, tagged Z)], []⟩ (some 1) ∧ (∀ e, ((tagged Z).lasting .res () e).isSome) ∧
    P.round .gate = P.depth ∧ P.round .tag = P.depth + 1 ∧
    if fold then P.when (.level (.odd ()) (0 : Fin 6) 0) = P.round .tag ∧ P.last = 9 else P.closing = 2 ∧ P.last = 3 := by
  refine ⟨rfl, fun e => by simp [tagged, held, Wire.held, Wire.map, Wire.add, Wire.last, Wire.single, Wire.mask, Wire.family,
    Wire.seeds, Wire.public'], rfl, rfl, ?_⟩
  cases fold <;> simp only [Program.last, Program.closing, height_eq]
  exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩]

/-- **Control.** The weights cannot come a round earlier, since only loose places follow them. -/
theorem early_fails (fold few : Bool) : ¬ Program.Shape { prog Z fold few with depth := 1, tail := 2 } (X Z) := fun h =>
  let ⟨_, _, _, e⟩ := h.late .gate (by decide : 1 < 2) (by decide : 2 ≤ 1 + 2)
  nomatch e

end SeedEngine.Witness.Late
