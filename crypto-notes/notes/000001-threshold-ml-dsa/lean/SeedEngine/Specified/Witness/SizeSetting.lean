import SeedEngine.Witness.ProgramSplit

/-! # The engine as specified at its sizes: the setting and the program

Up to 31 holders deal numbers of three drawn bits. Each picks the modulus `q` or 1021 and runs its sums alone. For each modulus a sum place
adds the numbers under it, and a tie says that the reply is their sum. The rows of the link are checked in `K` by six folds. Each row has
a weight of its own, and an answer of the hash holds a stream of pages of 1,088 bytes. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Setting SeedEngine.Witness SeedEngine.Proof.Plain
open SeedEngine.Witness.Short (pair spots kind)

/-- A page of 1,088 bytes. -/
abbrev Page := Fin 1088 → Fin 256

variable (Z : SeedEngine.Witness.Sizes)

/-- The setting. A stream holds pieces of three bits for each holder, and a request is named by its salts. -/
@[reducible] def G : Setting where
  H := Fin Z.N
  f := Z.f
  corrupt := Z.corrupt
  σ := Fin 1
  base := 0
  S := pair.Mod
  kind := kind Z
  Mod := pair.Mod
  modulus := pair.modulus
  R := Empty
  K := Z.ringK
  F m := Z.check ((spots Z m).map (algebraMap _ (GaloisField (pair.modulus m).p (pair.degree m)))) (by
    rw [residues_galoisField]
    exact le_trans (by have := pair.room m; omega) (Nat.le_self_pow (NeZero.ne _) _))
  more := Empty.elim
  E := FieldE
  ptsE := Z.spotsE.points
  slotE := Z.spotsE.slots.a
  isSlotE := Z.spotsE.slots.slot
  prE := Sizes.prE
  prE_one := Sizes.prE_one
  ptsQ m := (spots Z m).points
  slotQ m := (spots Z m).slots.a
  isSlotQ m := (spots Z m).slots.slot
  embE := intoK
  embQ m := algebraMap _ (GaloisField (pair.modulus m).p (pair.degree m))
  θ m t := basisP _ (pair.degree m) (Fin.castLE (pair.sums m) t)
  w := linkGenerator.choose
  star := 2 ^ 256 - 1
  deep := 11
  top := 6
  Place := pair.Mod
  Claim := Empty
  Num := Unit
  Digit := Fin 3
  Tie _ := Unit
  sort m := m
  claimSort := Empty.elim
  Car _ := Empty
  Las _ := Empty
  Out _ := Empty
  lasSlot _ _ := 0
  Stream := Fin Z.N → Fin 3 → ZMod 2
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := (Fin Z.N → Fin 3 → ZMod 2) × ((m : pair.Mod) → ZMod (pair.modulus m).p)
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Name := Fin Z.N → Digest
  Str := ℕ
  A := pair.Mod ⊕ Bool ⊕ Fin Z.N × Fin (parts 11) ⊕ Fin Z.N
  B := Empty
  Tail := Fin 2 → Fin (2 ^ 13) → Page

instance : (G Z).Chosen := ⟨Z.plus⟩

instance : Fintype (G Z).Leaf := Fintype.ofEquiv _ (SeedEngine.Proof.Game.Errors.leafEquiv (G := G Z))

/-- The leaves fit a tree of eleven layers. -/
theorem leaves_fit : Nonempty ((G Z).Leaf ↪ List.Vector Bool 11) := by
  refine Embedding.nonempty_of_card_le ?_
  rw [← Fintype.card_congr (SeedEngine.Proof.Game.Errors.leafEquiv (G := G Z))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit, card_vector,
    Fintype.card_bool, Fintype.sum_sigma, sum_const, card_univ, smul_eq_mul]
  exact (by decide : 1 * 3 + (∑ b : Bool, (pair.modulus b).sums * (pair.modulus b).nbits +
    ∑ b : Bool, (pair.modulus b).sums * (pair.modulus b).kbits) ≤ 2 ^ 11)

/-- Bit `i` of holder `j`. -/
def digit (j : Fin Z.N) (i : Fin 3) : (G Z).Wire (G Z).bits := .known 0 j fun t => ⟨Z.bit.up (t j i), Z.bit.up_mem _⟩

/-- One weight for each row. -/
def pairs : (G Z).Line → (G Z).A × Option (G Z).B
  | .place p => (.inl p, none)
  | .claim c => c.elim
  | .coin b => (.inr (.inl b), none)
  | .layer j i => (.inr (.inr (.inl (j, i))), none)
  | .leaves j => (.inr (.inr (.inr j)), none)

theorem ok : (G Z).Ok :=
  ⟨Z.one, Z.within, Field.toIsField FieldK, inferInstanceAs (CharP FieldK 2), linkGenerator.choose_spec, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, basisP_free pair, pair.ok⟩

theorem paired : (G Z).Paired 256 := by
  have odd (m : pair.Mod) : residues ((G Z).F m).Λ = (pair.modulus m).p ^ pair.degree m := residues_galoisField _ _
  refine ⟨residues_galoisField 2 256, ⟨true, false, ⟨rfl, odd true⟩, ⟨.inr rfl, odd false⟩, fun m => ?_⟩, rfl, ?_, ?_⟩
  · cases m
    exacts [.inr rfl, .inl rfl]
  · exact (Fintype.card_fun (α := Fin 512) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun (α := Fin 256) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])

/-- The layout of the streams, which hold no mask. -/
def layout : (G Z).Layout := ⟨(G Z).Stream, id, .refl _⟩

variable (pick : Fin Z.N → Bool)

/-- The weights of the number of `j`. -/
def weight (j : Fin Z.N) (i : Fin 3) : ℕ := if pick j then 2 ^ (i.val + 20) else 2 ^ i.val

/-- The factor of the number of `j` in the tie of a modulus. -/
def factor (m : Bool) (j : Fin Z.N) : ZMod (pair.modulus m).p := if m = pick j then 1 else 0

/-- The number of `j`, from the streams `t` that it holds, if it lies under the modulus. -/
def count (m : Bool) (j : Fin Z.N) (t : (G Z).Sets → Option (G Z).Stream) : ZMod (pair.modulus m).p :=
  factor Z pick m j * (number (weight Z pick j) fun i => ∑ U, ((t U).map fun a => a j i).getD 0 ≠ 0 : ℕ)

/-- One if a holder picks the modulus, and else zero. -/
def picked (m : Bool) : ZMod (pair.modulus m).p := if ∃ j, m = pick j then 1 else 0

/-- The side of a tie is the reply of the sum of its modulus, or zero if nobody picks the modulus. -/
def side (m : Bool) : (G Z).Wire (kind Z m) := .public' 0 fun e => ⟨picked Z pick m * e m, trivial⟩

/-- The leaves of a dealer. -/
def uses (j : Fin Z.N) : (G Z).Leaf → Prop
  | .num .. => True
  | .nu t _ | .quot t _ => t.1 = pick j

variable (cs : ℕ → (G Z).Coins × (G Z).Tail → (G Z).Coins) (ex : Bool → (G Z).Expansion × (G Z).Tail → (G Z).Expansion)

/-- The program, for a way to read coins and expansions. Only `K` folds, and each layer of a tree puts its new variable first. -/
def core : (G Z).Program where
  preparers := univ
  targets := univ
  round _ := 1
  role m := .sum univ (fun j o _ _ => count Z pick m j o.t) [] id true
  mask := 0
  maskSlot := 0
  depth := 5
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ c := c.elim
  needs _ l := l.elim
  out _ o := o.elim
  early _ _ := ()
  late _ _ := ()
  dealers := univ
  numbers _ := univ
  weight j _ := weight Z pick j
  bit j _ i := digit Z j i
  factor j _ ι _ := factor Z pick ι.1 j
  side ι := side Z pick ι.1
  tied := 1
  layers _ := 11
  leafAt j x := if h : ∃ l, uses Z pick j l ∧ ((leaves_fit Z).some l).toList = x then some h.choose else none
  order _ _ := 0
  wide := univ
  narrow := univ
  into _ _ := none
  lines := univ.toList
  pair := pairs Z
  scale _ := 1
  blocks c := if c = .two then List.replicate 6 8 else []
  layout _ _ i := some i
  coins := cs
  expand := ex
  under j m := m = pick j

/-- Each list of salts names a request, and all strings below the number of messages are replies. Verdict tests `K` and the rings of the
moduli that a holder picks. -/
def rules : (G Z).Profile where
  parse x := some ⟨core Z pick cs ex, x, fun _ c => c.elim⟩
  read _ _ i := if h : i < Fintype.card (G Z).Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := {c | ∀ m, c = .odd m → ∃ j, m = pick j}
  rowed := {.two}
  width := Z.N

/-- The gap: the numbers of the corrupt holders, plus the shown sum, less the side. -/
def gap (t : (G Z).Sets → Option (G Z).Stream) (_ : (G Z).Vals) (e shown : (G Z).Replies) : (G Z).PerTie := fun ι =>
  ∑ j ∈ Z.corrupt, count Z pick ι.1 j (fun U => if j ∈ U.1 then none else t U) + shown ι.1 - picked Z pick ι.1 * e ι.1

theorem uses_iff {j l} : (core Z pick cs ex).Uses j l ↔ uses Z pick j l := by
  cases l with
  | num l i =>
    refine iff_true_intro ⟨mem_univ _, ?_⟩
    show weight Z pick j i ≠ 0
    unfold weight
    split_ifs <;> positivity
  | _ => rfl

theorem total (j) : ∑ i, weight Z pick j i < 2 ^ (pair.modulus (pick j)).bits := by
  unfold weight
  cases pick j <;> decide

theorem shape (hf : (core Z pick cs ex).Fair) : (core Z pick cs ex).Shape (rules Z pick cs ex) where
  fair := hf
  preparers := ⟨Subset.rfl, Sizes.many''⟩
  places _ := ⟨⟨le_rfl, Subset.rfl, fun _ h => (nomatch h), fun h => absurd rfl h⟩, (by decide : 1 ≤ 5)⟩
  depth := (by decide : 1 ≤ 5)
  claims c := c.elim
  outputs _ o := o.elim
  link _ := ⟨le_rfl, le_rfl, mem_singleton_self _, fun ⟨m, j, hj⟩ => mem_filter.2 ⟨mem_univ _, fun _ e =>
    ⟨j, Ring3.odd.inj e ▸ (Program.mem_dealing.1 hj).2⟩⟩⟩
  dealers j _ := by
    have spec {x l} (h : (core Z pick cs ex).leafAt j x = some l) : uses Z pick j l ∧ ((leaves_fit Z).some l).toList = x := by
      simp only [core] at h
      split_ifs at h with e
      exact Option.some.inj h ▸ e.choose_spec
    refine ⟨mem_univ _, (card_le_univ _).trans (by simp), le_rfl, fun l _ => ⟨(total Z pick j).trans_le (by cases pick j <;> decide),
      fun i => ⟨placed_known _ _ _ _, known_known _ _ _⟩⟩, fun x l h => (uses_iff Z pick cs ex).2 (spec h).1,
      fun l h => ⟨((leaves_fit Z).some l).toList, ⟨((leaves_fit Z).some l).toList_length, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
    have e : ∃ l', uses Z pick j l' ∧ ((leaves_fit Z).some l').toList = ((leaves_fit Z).some l).toList := ⟨l, (uses_iff Z pick cs ex).1 h, rfl⟩
    exact (dif_pos e).trans (congrArg some ((leaves_fit Z).some.injective (List.Vector.toList_injective e.choose_spec.2)))
  sides _ := placed_public _ _ _
  short m _ j _ _ _ _ _ h := (show m = pick j from by_contra fun a => h (if_neg a)) ▸ total Z pick j
  factors _ _ _ _ _ _ h := if_neg h
  unused _ ι b o h e := (wire_public (core Z pick cs ex) _ _ _ _ _).trans (mul_eq_zero_of_left (if_neg fun ⟨j, a⟩ =>
    ne_empty_of_mem (Program.mem_dealing.2 ⟨mem_univ j, a⟩) b) _)
  wide := ⟨Subset.rfl, Sizes.many''⟩
  narrow := ⟨Subset.rfl, Sizes.many'⟩
  rowed _ _ h := nomatch h
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks c := by
    by_cases e : c = .two
    · rw [show (core Z pick cs ex).blocks c = List.replicate 6 8 from if_pos e]
      exact ⟨le_rfl, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => mem_singleton.2 e⟩
    · have z : (core Z pick cs ex).blocks c = [] := if_neg e
      exact ⟨z ▸ Nat.zero_le _, fun b hb => absurd (z ▸ hb) List.not_mem_nil, fun f => absurd z f⟩
  folds c o W v s := by
    by_cases e : c = .two
    · have le := entries_le (core Z pick cs ex) c o W v s 1 (row_prods_le _ c o W v 1 (fun _ _ _ h => nomatch h) (fun n => n.elim)
        fun _ _ => le_rfl)
      have lines : Fintype.card (G Z).Line ≤ Fintype.card Bool + (Fintype.card Empty + (2 + Fintype.card (Fin Z.N) * (parts 11 + 1))) :=
        card_line (G Z)
      have := Z.few
      have z : (core Z pick cs ex).blocks c = List.replicate 6 8 := if_pos e
      rw [Fintype.card_fin, Fintype.card_bool, Fintype.card_empty, show parts 11 + 1 = 67 from rfl] at lines
      rw [show (core Z pick cs ex).lines = univ.toList from rfl, length_toList, card_univ] at le
      rw [if_pos (show (core Z pick cs ex).Folds c by rw [Program.Folds, z]; simp), z]
      intro i hi
      rw [Program.products_alone rfl] at hi
      refine ⟨i, ⟨show i < 8 * (8 * (8 * (8 * (8 * (8 * 1))))) by omega, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    · have le := entries_le (core Z pick cs ex) c o W v s 0 (row_prods_le _ c o W v 0 (fun _ _ _ h => nomatch h) (fun n => n.elim)
        fun a _ => absurd a e)
      rw [if_neg (show ¬ (core Z pick cs ex).Folds c from fun f => f (if_neg e))]
      exact .inl (List.eq_nil_of_length_eq_zero (by omega))

theorem plain : (core Z pick cs ex).Plain (layout Z) := by
  refine ⟨⟨⟨fun a b h _ => h, fun a m => ⟨a, rfl, fun p hp => hp.elim⟩⟩, fun p => ⟨fun j x y t t' h => ?_, fun _ h => nomatch h⟩,
    fun c => c.elim, fun j _ l _ i => ?_, fun ι => ?_, fun _ o => o.elim, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    fun p ⟨_, _, h⟩ => nomatch h⟩
  · rw [show t = t' from funext fun U => by simpa [layout] using h U]
  · exact .family (G := G Z) (L := layout Z) (k := (G Z).bits) 0 _ fun a => ⟨Z.bit.up (a j i), Z.bit.up_mem _⟩
  · exact .public' (G := G Z) (k := kind Z ι.1) 0 fun e => ⟨picked Z pick ι.1 * e ι.1, trivial⟩

theorem num_eq (h : (G Z).Hand) (e : (G Z).Replies) (j : Fin Z.N) : (core Z pick cs ex).num h e j () =
    number (weight Z pick j) fun i => ∑ U, ((Program.held j h.t U).map fun a => a j i).getD 0 ≠ 0 := by
  refine congrArg (number _) (funext fun i => decide_eq_decide.2 (not_congr ?_))
  have e₁ : (core Z pick cs ex).wire (digit Z j i) none h ((core Z pick cs ex).before 2 e) =
      Z.bit.up (∑ U, ((Program.held j h.t U).map fun a => a j i).getD 0) := by
    refine (wire_known_none (core Z pick cs ex) h _ _ _ _).trans ?_
    refine Eq.trans (sum_congr rfl fun U _ => ?_) (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm
    by_cases hU : j ∈ U.1 <;> simp [Program.held, hU]
  exact (congrArg (· = 0) e₁).to_iff.trans (map_eq_zero_iff _ (ZMod.castHom (dvd_refl 2) FieldE).injective)

theorem gaps : (core Z pick cs ex).Gaps ((core Z pick cs ex).natural (layout Z) (gap Z pick)) := fun _ h x y e _ _ _ => funext fun ⟨m, _⟩ => by
  have known' (j) (hj : j ∈ Z.corrupt) :
      (fun U : (G Z).Sets => if j ∈ U.1 then none else known h.t U) = Program.held j h.t := funext fun U => by
    by_cases hU : j ∈ U.1
    · simp [Program.held, hU]
    · have : U ≠ (G Z).plus := fun e => hU (e ▸ Z.within hj)
      simp [Program.held, known, hU, this]
  have shown : (core Z pick cs ex).showsOn h x y e m = ∑ j ∈ univ \ Z.corrupt, count Z pick m j (Program.held j h.t) := by
    refine (if_pos rfl).trans ?_
    exact (congrArg _ (map_zero (kind Z m).pr)).trans (add_zero _)
  have left : (core Z pick cs ex).gap h e ⟨m, ()⟩ =
      ∑ j, count Z pick m j (Program.held j h.t) - picked Z pick m * e m := by
    refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (wire_public (core Z pick cs ex) _ _ _ _ _)
    exact (Fintype.sum_unique _).trans (congrArg (fun n : ℕ => factor Z pick m j * n) (num_eq Z pick cs ex h e j))
  refine left.trans ?_
  change _ = gap Z pick _ ((core Z pick cs ex).open' h.vals) e _ ⟨m, ()⟩
  simp only [gap]
  rw [shown, sum_congr (s₁ := Z.corrupt) rfl fun j hj => congrArg (count Z pick m j) (known' j hj), ← sum_sdiff (subset_univ Z.corrupt)]
  ring

/-- The matching. -/
def matching (P : (G Z).Program) : (G Z).Matching := P.natural (layout Z) (gap Z pick)

theorem rules_ok (hf : (core Z pick cs ex).Fair) : (rules Z pick cs ex).Ok (matching Z pick) := by
  refine ⟨fun x y hy => ?_, by have := Z.one; have := Z.many; show 2 ≤ Z.N; omega, ⟨.two, by simp [rules]⟩, by simp [rules]⟩
  cases hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ (gap Z pick) (shape Z pick cs ex hf) (plain Z pick cs ex)
  refine ⟨⟨shape Z pick cs ex hf, pairsSeparate _ _ (fun _ a b _ _ h => ?_) fun _ _ _ => isUnit_one, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅,
    gaps Z pick cs ex⟩, (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩
  have h : pairs Z a = pairs Z b := h
  cases a <;> cases b <;> first | exact Empty.elim ‹Empty› | simp_all [pairs]

theorem used_iff (m) : .odd m ∈ (rules Z pick cs ex).used ↔ ∃ j, m = pick j :=
  ⟨fun h => (mem_filter.1 h).2 m rfl, fun h => mem_filter.2 ⟨mem_univ _, fun _ e => Ring3.odd.inj e ▸ h⟩⟩

/-- An honest plan. -/
def planOf (known : (G Z).Table) (j₀ : Fin Z.N) : (G Z).Plan where
  prog := core Z pick cs ex
  known := known
  lasting _ l := l.elim
  priv _ := ()
  salt _ := 0
  name ν := ν
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := Fintype.equivFin _ m
  lead := j₀

theorem plan_fits (known j₀) : (planOf Z pick cs ex known j₀).Fits (rules Z pick cs ex) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))

theorem never (known j₀ t a) : ¬ (planOf Z pick cs ex known j₀).Refused t a := by
  rintro (⟨r, -, -, -, no⟩ | ⟨⟨d, -, hd⟩, -, no⟩)
  · exact no trivial
  · refine no (funext fun ⟨m, _⟩ => ?_)
    obtain ⟨h₁, h₂⟩ := hd m (by show 1 ≤ 5; decide)
    have left : (core Z pick cs ex).gap ((planOf Z pick cs ex known j₀).hand t) ((core Z pick cs ex).inView a) ⟨m, ()⟩ =
        ∑ j, count Z pick m j (Program.held j t) - picked Z pick m * a m := by
      refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (wire_public (core Z pick cs ex) _ _ _ _ _)
      exact (Fintype.sum_unique _).trans (congrArg (fun n : ℕ => factor Z pick m j * n) (num_eq Z pick cs ex _ _ j))
    refine left.trans (sub_eq_zero.2 ?_)
    by_cases e : ∃ j, m = pick j
    · rw [show picked Z pick m = 1 from if_pos e, one_mul]
      refine Eq.trans ?_ h₂.symm
      refine Eq.trans (b := ∑ j, d j m) ?_ (show ∑ j, d j m = ∑ j, if j ∈ univ then id (d j m) else 0 from
        sum_congr rfl fun j _ => (if_pos (mem_univ j)).symm)
      refine Eq.trans ?_ h₁.symm
      exact ((congrArg _ (map_zero (kind Z m).pr)).trans (add_zero _)).symm
    · rw [show picked Z pick m = 0 from if_neg e, zero_mul]
      exact sum_eq_zero fun j _ => mul_eq_zero_of_left (if_neg fun c => e ⟨j, c⟩) _

end SeedEngine.Specified.Witness.Size
