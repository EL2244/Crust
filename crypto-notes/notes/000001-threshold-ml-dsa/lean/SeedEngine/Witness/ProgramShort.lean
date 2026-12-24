import SeedEngine.Witness.ProgramExactRules
import SeedEngine.Witness.Figures
import SeedEngine.Proof.Game.ErrorsTree

/-! # Ties modulo 1021 on short numbers

The program of `Witness.ProgramPaired` with the short form of the modulus 1021: numbers whose weights total under `2¹⁰`, and
quotients of 31 bits. Each number stands in a tie of each modulus. -/
noncomputable section
namespace SeedEngine.Witness.Short
open Finset Function Classical Setting Proof.Plain

/-- The moduli `q` and 1021, the second for short numbers. -/
def pair : Family where
  Mod := Bool
  modulus b := if b then .large 9 else .short 20
  ok b := by cases b; exacts [(Proof.shortFits 20).1, Proof.largeFits 9]
  degree b := if b then 11 else 26
  pos b := ⟨by cases b <;> simp⟩
  room b := by cases b <;> norm_num
  sums b := by cases b <;> simp

/-- **Quotients of 31 bits need short numbers.** With numbers of 23 bits the true quotient does not fit. -/
theorem long_fails (n : ℕ) : ¬ Modulus.Ok { Modulus.short n with bits := 23 } := fun h =>
  absurd h.fits (show ¬ 2 ^ 20 * ((1021 - 1) * (2 ^ 23 - 1)) / 1021 + 1 < 2 ^ 31 by norm_num)

variable (Z : Sizes)

theorem room (m : pair.Mod) : Z.N + 1 ≤ (pair.modulus m).p := by
  have := Z.few
  cases m
  exacts [show _ ≤ 1021 by omega, show _ ≤ 8380417 by omega]

/-- Points and the slot modulo each prime. -/
def spots (m : pair.Mod) : Spots (Fin Z.N) (Fin 1) (ZMod (pair.modulus m).p) := primeSpots _ Z.N 1 (room Z m)

/-- The residues of a modulus. -/
@[reducible] def kind (m : pair.Mod) : Kind (Fin Z.N) (Fin 1) where
  V := ZMod (pair.modulus m).p
  P := ZMod (pair.modulus m).p
  pts := (spots Z m).points
  slot := (spots Z m).slots.a
  isSlot := (spots Z m).slots.slot
  W := ⊤
  pr := AddMonoidHom.id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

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
  A := pair.Mod ⊕ Bool ⊕ Bool × Fin Z.N
  B := Fin (parts 11)

instance : (G Z).Chosen := ⟨Z.plus⟩

theorem plus_eq : (G Z).plus = Z.plus := rfl

instance : Fintype (G Z).Leaf := Fintype.ofEquiv _ (Proof.Game.Errors.leafEquiv (G := G Z))

/-- The leaves fit a tree of eleven layers. -/
theorem leaves_fit : Nonempty ((G Z).Leaf ↪ List.Vector Bool 11) := by
  refine Embedding.nonempty_of_card_le ?_
  rw [← Fintype.card_congr (Proof.Game.Errors.leafEquiv (G := G Z))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit, card_vector,
    Fintype.card_bool, Fintype.sum_sigma, sum_const, card_univ, smul_eq_mul]
  exact (by decide : 1 * 3 + (∑ b : Bool, (pair.modulus b).sums * (pair.modulus b).nbits +
    ∑ b : Bool, (pair.modulus b).sums * (pair.modulus b).kbits) ≤ 2 ^ 11)

/-- Bit `i` of holder `j`. -/
def digit (j : Fin Z.N) (i : Fin 3) : (G Z).Wire (G Z).bits := .known 0 j fun t => ⟨Z.bit.up (t j i), Z.bit.up_mem _⟩

/-- The number of `j`, from the streams `t` that it holds. -/
def count (j : Fin Z.N) (t : (G Z).Sets → Option (G Z).Stream) : ℕ :=
  number (fun i : Fin 3 => 2 ^ i.val) fun i => ∑ U, ((t U).map fun a => a j i).getD 0 ≠ 0

/-- The side of a tie is the reply of the sum of its modulus. -/
def side (m : pair.Mod) : (G Z).Wire (kind Z m) := .public' 0 fun e => ⟨e m, trivial⟩

/-- Distinct pairs for the rows. -/
def pairs : (G Z).Line → (G Z).A × Option (G Z).B
  | .place p => (.inl p, none)
  | .claim c => c.elim
  | .coin b => (.inr (.inl b), none)
  | .layer j i => (.inr (.inr (false, j)), some i)
  | .leaves j => (.inr (.inr (true, j)), none)

/-- The program. -/
def program : (G Z).Program where
  preparers := univ
  targets := univ
  round _ := 1
  role m := .sum univ (fun j o _ _ => (count Z j o.t : ZMod (pair.modulus m).p)) [] id true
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
  weight _ _ i := 2 ^ i.val
  bit j _ i := digit Z j i
  factor := 1
  side ι := side Z ι.1
  tied := 1
  layers _ := 11
  leafAt _ x := if h : ∃ l, ((leaves_fit Z).some l).toList = x then some h.choose else none
  wide := univ
  narrow := univ
  into _ _ := none
  lines := univ.toList
  pair := pairs Z
  scale _ := 1
  blocks _ := List.replicate 6 8
  layout _ _ i := some i

/-- Each list of salts names a request, all strings below the number of messages are replies, and all rings have rows. -/
def profile : (G Z).Profile where
  parse x := some ⟨program Z, x, fun _ c => c.elim⟩
  read _ _ i := if h : i < Fintype.card (G Z).Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := Z.N

/-- The layout of the streams, which hold no mask. -/
def layout : (G Z).Layout := ⟨(G Z).Stream, id, .refl _⟩

/-- The gap: the numbers of the corrupt holders, plus the shown sum, less the reply. -/
def gap (t : (G Z).Sets → Option (G Z).Stream) (_ : (G Z).Vals) (e shown : (G Z).Replies) : (G Z).PerTie := fun ι =>
  ∑ j ∈ Z.corrupt, (count Z j fun U => if j ∈ U.1 then none else t U : ZMod (pair.modulus ι.1).p) + shown ι.1 - e ι.1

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

theorem shape : (program Z).Shape (profile Z) where
  preparers := ⟨Subset.rfl, Sizes.many''⟩
  places _ := ⟨⟨le_rfl, Subset.rfl, fun _ h => (nomatch h), fun h => absurd rfl h⟩, (by decide : 1 ≤ 5)⟩
  depth := (by decide : 1 ≤ 5)
  claims c := c.elim
  outputs _ o := o.elim
  link _ := ⟨le_rfl, le_rfl, mem_univ _, fun _ => mem_univ _⟩
  dealers j _ := by
    refine ⟨mem_univ _, (card_le_univ _).trans (by simp), le_rfl, fun l _ => ⟨(by decide : ∑ i : Fin 3, 2 ^ i.val < 2 ^ 23),
      fun i => ⟨placed_known _ _ _ _, known_known _ _ _⟩⟩, fun x l _ => ?_, fun l _ => ⟨((leaves_fit Z).some l).toList,
        ⟨((leaves_fit Z).some l).toList_length, ?_⟩, fun x hx => ?_⟩⟩
    · cases l
      exacts [⟨mem_univ _, (Nat.two_pow_pos _).ne'⟩, trivial, trivial]
    · have e : ∃ l', ((leaves_fit Z).some l').toList = ((leaves_fit Z).some l).toList := ⟨l, rfl⟩
      exact (dif_pos e).trans (congrArg some ((leaves_fit Z).some.injective (List.Vector.toList_injective e.choose_spec)))
    · have h := hx.2
      simp only [program] at h
      split_ifs at h with e
      exact (Option.some.inj h ▸ e.choose_spec :).symm
  sides _ := placed_public _ _ _
  short m _ _ _ _ _ _ _ _ := by
    cases m
    exacts [(by decide : ∑ i : Fin 3, 2 ^ i.val < 2 ^ 10), (by decide : ∑ i : Fin 3, 2 ^ i.val < 2 ^ 23)]
  wide := ⟨Subset.rfl, Sizes.many''⟩
  narrow := ⟨Subset.rfl, Sizes.many'⟩
  rowed _ _ _ := mem_univ _
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks _ := ⟨le_rfl, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => mem_univ _⟩
  folds c o W v s := by
    have le := entries_le (program Z) c o W v s 1 (row_prods_le _ c o W v 1 (fun _ _ _ h => nomatch h) (fun n => n.elim)
      fun _ _ => le_rfl)
    have lines : Fintype.card (G Z).Line ≤ Fintype.card Bool + (Fintype.card Empty + (2 + Fintype.card (Fin Z.N) * (parts 11 + 1))) :=
      card_line (G Z)
    have := Z.few
    rw [Fintype.card_fin, Fintype.card_bool, Fintype.card_empty, show parts 11 + 1 = 67 from rfl] at lines
    rw [show (program Z).lines = univ.toList from rfl, length_toList, card_univ] at le
    rw [if_pos (show (program Z).Folds c from by simp [Program.Folds, program])]
    intro i hi
    rw [Program.products_alone rfl] at hi
    refine ⟨i, ⟨show i < 8 * (8 * (8 * (8 * (8 * (8 * 1))))) by omega, rfl⟩, fun m hm => Option.some.inj hm.2⟩

theorem plain : (program Z).Plain (layout Z) := by
  refine ⟨⟨⟨fun a b h _ => h, fun a m => ⟨a, rfl, fun p hp => hp.elim⟩⟩, fun p => ⟨fun j x y t t' h => ?_, fun _ h => nomatch h⟩,
    fun c => c.elim, fun j _ l _ i => ?_, fun ι => ?_, fun _ o => o.elim, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    fun p ⟨_, _, h⟩ => nomatch h⟩
  · rw [show t = t' from funext fun U => by simpa [layout] using h U]
  · exact .family (G := G Z) (L := layout Z) (k := (G Z).bits) 0 _ fun a => ⟨Z.bit.up (a j i), Z.bit.up_mem _⟩
  · exact .public' (G := G Z) (k := kind Z ι.1) 0 fun e => ⟨e ι.1, trivial⟩

theorem num_eq (h : (G Z).Hand) (e : (G Z).Replies) (j : Fin Z.N) :
    (program Z).num h e j () = count Z j (Program.held j h.t) := by
  refine congrArg (number _) (funext fun i => decide_eq_decide.2 (not_congr ?_))
  have e₁ : (program Z).wire (digit Z j i) none h ((program Z).before 2 e) =
      Z.bit.up (∑ U, ((Program.held j h.t U).map fun a => a j i).getD 0) := by
    refine (wire_known_none (program Z) h _ _ _ _).trans ?_
    refine Eq.trans (sum_congr rfl fun U _ => ?_) (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm
    by_cases hU : j ∈ U.1 <;> simp [Program.held, hU]
  exact (congrArg (· = 0) e₁).to_iff.trans (map_eq_zero_iff _ (ZMod.castHom (dvd_refl 2) FieldE).injective)

theorem gaps : (program Z).Gaps ((program Z).natural (layout Z) (gap Z)) := fun _ h x y e _ _ _ => funext fun ⟨m, _⟩ => by
  have known' (j) (hj : j ∈ Z.corrupt) :
      (fun U : (G Z).Sets => if j ∈ U.1 then none else known h.t U) = Program.held j h.t := funext fun U => by
    by_cases hU : j ∈ U.1
    · simp [Program.held, hU]
    · have : U ≠ (G Z).plus := fun e => hU (e ▸ Z.within hj)
      simp [Program.held, known, hU, this]
  have shown : (program Z).showsOn h x y e m =
      ∑ j ∈ univ \ Z.corrupt, (count Z j (Program.held j h.t) : ZMod (pair.modulus m).p) := by
    refine (if_pos rfl).trans ?_
    exact (congrArg _ (map_zero (kind Z m).pr)).trans (add_zero _)
  have left : (program Z).gap h e ⟨m, ()⟩ = ∑ j, (count Z j (Program.held j h.t) : ZMod (pair.modulus m).p) - e m := by
    refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (wire_public (program Z) _ _ _ _ _)
    exact (Fintype.sum_unique _).trans ((one_mul _).trans (congrArg _ (num_eq Z h e j)))
  refine left.trans ?_
  change _ = gap Z _ ((program Z).open' h.vals) e _ ⟨m, ()⟩
  simp only [gap]
  rw [shown, sum_congr (s₁ := Z.corrupt) rfl fun j hj => congrArg (fun t => (count Z j t : ZMod (pair.modulus m).p)) (known' j hj),
    ← sum_sdiff (subset_univ Z.corrupt)]
  ring

/-- **A program with ties modulo `q` and short ties modulo 1021 meets all premises** at the sizes with two moduli, for each corrupt set and
each `C⁺`. All holders deal, and each number has the factor 1 in a tie of each modulus. -/
theorem short_ok : (G Z).Ok ∧ (G Z).Paired 256 ∧ (G Z).modulus false = .short 20 ∧ (G Z).Rings 256 (profile Z).used ∧ (∃ M, (profile Z).Ok M) ∧
    ∀ x, ∃ y, (profile Z).parse x = some y ∧ y.prog.dealers = univ ∧ (∀ j, y.prog.numbers j ≠ ∅) ∧ y.prog.factor = 1 ∧
      ∀ m, Nonempty ((G Z).Tie m) := by
  refine ⟨ok Z, paired Z, rfl, ⟨.inl rfl, fun r => r.elim⟩, ⟨fun P => P.natural (layout Z) (gap Z), fun x y hy => ?_,
    by have := Z.one; have := Z.many; show 2 ≤ Z.N; omega, ⟨.two, mem_univ _⟩, Subset.rfl⟩,
    fun x => ⟨_, rfl, rfl, fun _ => univ_nonempty.ne_empty, rfl, fun _ => ⟨()⟩⟩⟩
  cases hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ (gap Z) (shape Z) (plain Z)
  refine ⟨⟨shape Z, pairsSeparate _ _ (fun _ a b _ _ h => ?_) fun _ _ _ => isUnit_one, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅,
    gaps Z⟩, (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩
  have h : pairs Z a = pairs Z b := h
  cases a <;> cases b <;> first | exact Empty.elim ‹Empty› | simp_all [pairs]

end SeedEngine.Witness.Short
