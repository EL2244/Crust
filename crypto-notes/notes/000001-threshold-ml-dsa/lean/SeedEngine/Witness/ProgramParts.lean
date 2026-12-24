import SeedEngine.Witness.PackedSetting
import SeedEngine.Witness.ProgramShort
import SeedEngine.Main

/-! # Ties in parts on slots

Each slot has a tie modulo `q` of its own. Each holder deals one number for each slot, whose bits lie in this slot. A sum place adds the
numbers of the slot and a drawn residue, and the tie says that the numbers sum to the reply less this residue. So the side of a tie
is hidden, and it lies in the slot of the tie. No ring folds, which asks for `3f + 1` holders. -/
noncomputable section
namespace SeedEngine.Witness.Parts
open Finset Function Classical Setting Proof.Plain

variable (Z : Wide)

/-- Residues modulo `q`. -/
@[reducible] def kind : Kind (Fin Z.N) (Fin Z.κ) where
  V := ZMod q
  P := ZMod q
  pts := Z.spotsQ.points
  slot := Z.spotsQ.slots.a
  isSlot := Z.spotsQ.slots.slot
  W := ⊤
  pr := AddMonoidHom.id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- The setting, with a place, a tie and a number for each slot. -/
@[reducible] def G : Setting where
  H := Fin Z.N
  f := Z.f
  corrupt := Z.corrupt
  σ := Fin Z.κ
  base := 0
  S := Unit
  kind _ := kind Z
  Mod := Unit
  modulus _ := .large 9
  R := Empty
  K := Z.ringK
  F _ := Z.ringF
  more := Empty.elim
  E := FieldE
  ptsE := Z.spotsE.points
  slotE := Z.spotsE.slots.a
  isSlotE := Z.spotsE.slots.slot
  prE := Sizes.prE
  prE_one := Sizes.prE_one
  ptsQ _ := Z.spotsQ.points
  slotQ _ := Z.spotsQ.slots.a
  isSlotQ _ := Z.spotsQ.slots.slot
  embE := intoK
  embQ _ := algebraMap (ZMod q) FieldF
  θ _ t := basisF (t.castLE (by norm_num))
  w := linkGenerator.choose
  star := 2 ^ 256 - 1
  deep := 11
  top := 6
  Place := Fin Z.κ
  Claim := Empty
  Tie _ := Fin Z.κ
  Num := Fin Z.κ
  Digit := Fin 3
  sort _ := ()
  claimSort := Empty.elim
  Car _ := Empty
  Las _ := Empty
  Out _ := Empty
  lasSlot _ := Empty.elim
  Stream := (Fin Z.N → Fin Z.κ → Fin 3 → ZMod 2) × (Fin Z.κ → ZMod q)
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := ((Fin Z.N → Fin Z.κ → Fin 3 → ZMod 2) × (Fin Z.κ → ZMod q)) × (Fin Z.κ → ZMod q)
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Name := Fin Z.N → Digest
  Str := ℕ
  A := Fin Z.κ ⊕ Bool ⊕ Bool × Fin Z.N
  B := Fin (parts 11)

instance : (G Z).Chosen := ⟨Z.plus⟩
instance : Fintype (G Z).Leaf := Fintype.ofEquiv _ (Proof.Game.Errors.leafEquiv (G := G Z))

theorem leaves_fit : Nonempty ((G Z).Leaf ↪ List.Vector Bool 11) := by
  refine Embedding.nonempty_of_card_le ?_
  rw [← Fintype.card_congr (Proof.Game.Errors.leafEquiv (G := G Z))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit, card_vector,
    Fintype.card_bool, Fintype.sum_sigma, sum_const, card_univ, smul_eq_mul]
  have := Z.room
  omega

/-- Bit `i` of the number `l` of holder `j`, in slot `l`. -/
def digit (j : Fin Z.N) (l : Fin Z.κ) (i : Fin 3) : (G Z).Wire (G Z).bits :=
  .known l j fun t => ⟨(G Z).bits.up (t.1 j l i), (G Z).bits.up_mem _⟩

/-- This number, from the streams `t` that the holder has. -/
def count (l : Fin Z.κ) (j : Fin Z.N) (t : (G Z).Sets → Option (G Z).Stream) : ℕ :=
  number (fun i : Fin 3 => 2 ^ i.val) fun i => ∑ U, ((t U).map fun a => a.1 j l i).getD 0 ≠ 0

/-- The drawn residue of slot `l`, times `c`. -/
def draw (c : ZMod q) (l : Fin Z.κ) : (G Z).Wire (kind Z) := .drawn l fun t => ⟨c * t.2 l, trivial⟩

/-- The side of tie `l`, in slot `l`: the reply less the drawn residue. -/
def side (l : Fin Z.κ) : (G Z).Wire (kind Z) := (draw Z (-1) l).add (.public' l fun e => ⟨e l, trivial⟩)

/-- Each row has a pair of its own. -/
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
  role l := .sum univ (fun j o _ _ => (count Z l j o.t : ZMod q)) [draw Z 1 l] id true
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
  bit j l i := digit Z j l i
  factor _ l ι _ := if l = ι.2 then 1 else 0
  side ι := side Z ι.2
  tied := 1
  layers _ := 11
  leafAt _ x := if h : ∃ l, ((leaves_fit Z).some l).toList = x then some h.choose else none
  wide := univ
  narrow := univ
  into _ _ := none
  lines := univ.toList
  pair := pairs Z
  scale _ := 1
  blocks _ := []
  layout _ _ i := some i

/-- The profile. -/
def profile : (G Z).Profile where
  parse x := some ⟨program Z, x, fun _ c => c.elim⟩
  read _ _ i := if h : i < Fintype.card (G Z).Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := {.two}
  width := Z.N

/-- The whole stream holds sources. -/
def layout : (G Z).Layout := ⟨(G Z).Stream, id, .refl _⟩

/-- The gap: the numbers of the corrupt holders, plus the shown sum, less the reply. -/
def gap (t : (G Z).Sets → Option (G Z).Stream) (_ : (G Z).Vals) (e shown : (G Z).Replies) : (G Z).PerTie := fun ι =>
  ∑ j ∈ Z.corrupt, (count Z ι.2 j fun U => if j ∈ U.1 then none else t U : ZMod q) + shown ι.2 - e ι.2

theorem ok : (G Z).Ok :=
  let h := Z.setting_ok
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩

theorem sized : (G Z).Sized 256 := by
  have odd : residues Z.ringF.Λ = q ^ 11 := by
    obtain ⟨m, ⟨-, h⟩, -⟩ := Z.sized.odd
    exact h
  refine ⟨residues_galoisField 2 256, ⟨(), ⟨rfl, odd⟩, fun _ => rfl⟩, rfl, ?_, ?_⟩
  · exact (Fintype.card_fun (α := Fin 512) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun (α := Fin 256) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])

theorem placed {P : (G Z).Program} {l : Prop} {k} (w : (G Z).Wire k) : P.Placed l w := ⟨fun _ c => c.elim, fun _ l => l.elim⟩

variable {Z}

theorem shape (many : 3 * Z.f + 1 ≤ Z.N) : (program Z).Shape (profile Z) where
  preparers := ⟨Subset.rfl, by show _ ≤ #(univ : Finset (Fin Z.N)); rw [card_univ, Fintype.card_fin]; show 2 * Z.f + 1 ≤ _; omega⟩
  places _ := ⟨⟨le_rfl, Subset.rfl, fun _ _ => placed Z _, fun _ => by
    show _ ≤ #(univ : Finset (Fin Z.N)); rw [card_univ, Fintype.card_fin]; show Z.f + 1 ≤ _; omega⟩, (by decide : 1 ≤ 5)⟩
  depth := (by decide : 1 ≤ 5)
  claims c := c.elim
  outputs _ o := o.elim
  link _ := ⟨le_rfl, le_rfl, mem_singleton_self _, fun _ => mem_univ _⟩
  dealers j _ := by
    refine ⟨mem_univ _, (card_le_univ _).trans (by have := Z.room; show Fintype.card (Fin Z.κ) ≤ _; rw [Fintype.card_fin]; omega), le_rfl,
      fun l _ => ⟨(by decide : ∑ i : Fin 3, 2 ^ i.val < 2 ^ 23),
      fun i => ⟨placed Z _, known_known _ _ _⟩⟩, fun x l _ => ?_, fun l _ => ⟨((leaves_fit Z).some l).toList,
        ⟨((leaves_fit Z).some l).toList_length, ?_⟩, fun x hx => ?_⟩⟩
    · cases l
      exacts [⟨mem_univ _, (Nat.two_pow_pos _).ne'⟩, trivial, trivial]
    · have e : ∃ l', ((leaves_fit Z).some l').toList = ((leaves_fit Z).some l).toList := ⟨l, rfl⟩
      exact (dif_pos e).trans (congrArg some ((leaves_fit Z).some.injective (List.Vector.toList_injective e.choose_spec)))
    · have h := hx.2
      simp only [program] at h
      split_ifs at h with e
      exact (Option.some.inj h ▸ e.choose_spec :).symm
  sides _ := placed Z _
  wide := ⟨Subset.rfl, by show _ ≤ #(univ : Finset (Fin Z.N)); rw [card_univ, Fintype.card_fin]; show 2 * Z.f + 1 ≤ _; omega⟩
  narrow := ⟨Subset.rfl, by show _ ≤ #(univ : Finset (Fin Z.N)); rw [card_univ, Fintype.card_fin]; show Z.f + 1 ≤ _; omega⟩
  rowed _ _ h := nomatch h
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks _ := ⟨Nat.zero_le _, nofun, fun f => absurd rfl f⟩
  folds c o W v s := by
    rw [if_neg (show ¬ (program Z).Folds c from fun f => f rfl)]
    exact .inr (by show _ ≤ #(univ : Finset (Fin Z.N)); rw [card_univ, Fintype.card_fin]; exact many)

theorem plain : (program Z).Plain (layout Z) := by
  refine ⟨⟨⟨fun a b h _ => h, fun a m => ⟨a, rfl, fun p hp => hp.elim⟩⟩, fun p => ⟨fun j x y t t' h => ?_, fun w h => ?_⟩,
    fun c => c.elim, fun j _ l _ i => ?_, fun ι => ?_, fun _ o => o.elim, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    fun p ⟨_, _, h⟩ => nomatch h⟩
  · rw [show t = t' from funext fun U => by simpa [layout] using h U]
  · cases List.mem_singleton.1 h
    exact .family (G := G Z) (L := layout Z) (k := kind Z) p _ fun a => ⟨1 * a.2 p, trivial⟩
  · exact .family (G := G Z) (L := layout Z) (k := (G Z).bits) l _ fun a => ⟨(G Z).bits.up (a.1 j l i), (G Z).bits.up_mem _⟩
  · exact .add (.family (G := G Z) (L := layout Z) (k := kind Z) ι.2 _ fun a => ⟨-1 * a.2 ι.2, trivial⟩)
      (.public' (G := G Z) (k := kind Z) ι.2 fun e => ⟨e ι.2, trivial⟩) rfl

theorem num_eq (h : (G Z).Hand) (e : (G Z).Replies) (j : Fin Z.N) (l) :
    (program Z).num h e j l = count Z l j (Program.held j h.t) := by
  refine congrArg (number _) (funext fun i => decide_eq_decide.2 (not_congr ?_))
  have e₁ : (program Z).wire (digit Z j l i) none h ((program Z).before 2 e) =
      (G Z).bits.up (∑ U, ((Program.held j h.t U).map fun a => a.1 j l i).getD 0) := by
    refine (wire_known_none (program Z) h _ _ _ _).trans ?_
    refine Eq.trans (sum_congr rfl fun U _ => ?_) (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm
    by_cases hU : j ∈ U.1 <;> simp [Program.held, hU]
  exact (congrArg (· = 0) e₁).to_iff.trans (map_eq_zero_iff _ (ZMod.castHom (dvd_refl 2) FieldE).injective)

theorem side_eq (h : (G Z).Hand) (e : (G Z).Replies) (l : Fin Z.κ) :
    (program Z).wire (side Z l) none h e = ∑ U, -1 * (h.t U).2 l + e l :=
  (wire_add_none (program Z) h _ _ _).trans (congrArg₂ (· + ·) (wire_drawn_none (program Z) h _ _ _) (wire_public (program Z) _ _ _ _ _))

theorem left (h : (G Z).Hand) (e : (G Z).Replies) (l : Fin Z.κ) : (program Z).gap h e ⟨(), l⟩ =
    ∑ j, (count Z l j (Program.held j h.t) : ZMod q) - (∑ U, -1 * (h.t U).2 l + e l) := by
  refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (side_eq h _ l)
  refine (Finset.sum_eq_single l (fun l' _ hl => ?_) fun h => absurd (mem_univ _) h).trans ?_
  · exact (congrArg (· * _) (if_neg hl)).trans (zero_mul _)
  · exact (congrArg (· * _) (if_pos rfl)).trans ((one_mul _).trans (congrArg _ (num_eq h e j l)))

theorem summed (h : (G Z).Hand) (e : (G Z).Replies) (l : Fin Z.κ) : (program Z).summed h e l = ∑ U, 1 * (h.t U).2 l := by
  have a : (program Z).linear [draw Z 1 l] 1 none h ((program Z).before 1 e) =
      (program Z).wire (draw Z 1 l) none h ((program Z).before 1 e) := by
    rw [linear_one, List.map_singleton, List.sum_singleton]
  exact a.trans (wire_drawn_none (program Z) h _ l _)

theorem gaps : (program Z).Gaps ((program Z).natural (layout Z) (gap Z)) := fun _ h x y e _ _ _ => funext fun ⟨(), l⟩ => by
  have known' (j) (hj : j ∈ Z.corrupt) :
      (fun U : (G Z).Sets => if j ∈ U.1 then none else known h.t U) = Program.held j h.t := funext fun U => by
    by_cases hU : j ∈ U.1
    · simp [Program.held, hU]
    · have : U ≠ (G Z).plus := fun e => hU (e ▸ Z.within hj)
      simp [Program.held, known, hU, this]
  have shown : (program Z).showsOn h x y e l =
      ∑ j ∈ univ \ Z.corrupt, (count Z l j (Program.held j h.t) : ZMod q) + ∑ U, 1 * (h.t U).2 l := by
    have r : (program Z).role l = .sum univ (fun j o _ _ => (count Z l j o.t : ZMod q)) [draw Z 1 l] id true := rfl
    simp only [Program.showsOn, r, if_true, Program.privately, summed, Program.own]
  refine (left h e l).trans ?_
  change _ = gap Z _ ((program Z).open' h.vals) e _ ⟨(), l⟩
  simp only [gap]
  rw [shown, sum_congr (s₁ := Z.corrupt) rfl fun j hj => congrArg (fun t => (count Z l j t : ZMod q)) (known' j hj),
    ← sum_sdiff (subset_univ Z.corrupt)]
  simp only [neg_mul, one_mul, sum_neg_distrib]
  ring

/-- **Ties in parts meet all premises** at the sizes with one modulus, on any number of slots that fits, among `3f + 1` or more holders.
Tie `l` adds the numbers `l` of all holders. Its side and the bits of these numbers lie in slot `l`, and the side reads the streams of all sets. -/
theorem parts_ok (many : 3 * Z.f + 1 ≤ Z.N) : (G Z).Ok ∧ (G Z).Sized 256 ∧ (G Z).Rings 256 (profile Z).used ∧ (∃ M, (profile Z).Ok M) ∧
    ∀ x, ∃ y, (profile Z).parse x = some y ∧ y.prog.dealers = univ ∧ (∀ j, y.prog.numbers j = univ) ∧ (∀ c, ¬ y.prog.Folds c) ∧
      ∀ l, (∀ j l' e, y.prog.factor j l' ⟨(), l⟩ e = if l' = l then 1 else 0) ∧ (∀ j i, (y.prog.bit j l i).slot = l) ∧
        (y.prog.side ⟨(), l⟩).slot = l ∧ ∀ h e, y.prog.wire (y.prog.side ⟨(), l⟩) none h e = e l - ∑ U, (h.t U).2 l := by
  refine ⟨ok Z, sized Z, ⟨.inl rfl, fun r => r.elim⟩, ⟨fun P => P.natural (layout Z) (gap Z), fun x y hy => ?_,
    by have := Z.one; show 2 ≤ Z.N; omega, ⟨.two, mem_univ _⟩, subset_univ _⟩,
    fun x => ⟨_, rfl, rfl, fun _ => rfl, fun _ f => f rfl, fun l => ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl, fun h e => ?_⟩⟩⟩
  swap
  · refine (side_eq h e l).trans ?_
    simp only [neg_mul, one_mul, sum_neg_distrib]
    ring
  cases hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ (gap Z) (shape many) plain
  refine ⟨⟨shape many, pairsSeparate _ _ (fun _ a b _ _ h => ?_) fun _ _ _ => isUnit_one, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅,
    gaps⟩, (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩
  have h : pairs Z a = pairs Z b := h
  cases a <;> cases b <;> first | exact Empty.elim ‹Empty› | simp_all [pairs]

variable (Z) in
/-- An honest plan. -/
def plan (known : (G Z).Table) (j₀ : Fin Z.N) : (G Z).Plan where
  prog := program Z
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

theorem plan_fits (known j₀) : (plan Z known j₀).Fits (profile Z) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))

theorem never (known j₀ t a) : ¬ (plan Z known j₀).Refused t a := by
  rintro (⟨r, -, -, -, no⟩ | ⟨⟨d, -, hd⟩, -, no⟩)
  · exact no trivial
  · refine no (funext fun ⟨(), l⟩ => ?_)
    have r : (plan Z known j₀).prog.role l = .sum univ (fun j o _ _ => (count Z l j o.t : ZMod q)) [draw Z 1 l] id true := rfl
    have k := hd l (by show 1 ≤ 5; decide)
    have s := summed ((plan Z known j₀).hand t) ((program Z).inView a) l
    simp only [r] at k
    obtain ⟨h₁, h₂⟩ := k
    refine (left _ _ l).trans ?_
    have v : (program Z).inView a l = a l := if_pos rfl
    have p : ∀ j y, (program Z).privately j ((program Z).own j ((plan Z known j₀).hand t) ()) ((program Z).inView a) y l =
        (count Z l j (Program.held j t) : ZMod q) := fun _ _ => rfl
    have h₃ : ∑ j, d j l = ∑ j, (count Z l j (Program.held j t) : ZMod q) + ∑ U, 1 * (t U).2 l :=
      h₁.trans (congrArg₂ (· + ·) (sum_congr rfl fun j _ => p j ()) s)
    have h₄ : a l = ∑ j, d j l := h₂.trans (show ∑ j, (if j ∈ univ then id (d j l) else 0) = ∑ j, d j l from sum_congr rfl fun j _ => if_pos (mem_univ j))
    show ∑ j, (count Z l j (Program.held j t) : ZMod q) - (∑ U, -1 * (t U).2 l + (program Z).inView a l) = 0
    rw [v, h₄, h₃]
    simp only [neg_mul, one_mul, sum_neg_distrib]
    ring

/-- **A first honest batch always passes,** since no ring folds. -/
theorem parts_passes (many : 3 * Z.f + 1 ≤ Z.N) (known j₀) :
    Common.mean ((real (profile Z)).law ((plan Z known j₀).run (profile Z)))
      (fun r => Common.ind (¬ ∀ j, (plan Z known j₀).Honest j → (r.2.2 j).isSome)) ≤ 0 := by
  obtain ⟨-, -, -, ⟨M, hM⟩, -⟩ := parts_ok many
  refine (passesAlways _ (ok Z) _ (M (program Z)) (plan Z known j₀) (hM.good 0 _ rfl).1 (plan_fits known j₀) (never known j₀)).trans ?_
  show (program Z).nodeChance ≤ 0
  simp [Program.nodeChance, program]

/-- **Nine slots among 25 holders with `f = 8`** meet the premise on the holders. -/
theorem parts_nine : ∃ Z : Wide, Z.N = 25 ∧ Z.f = 8 ∧ Z.κ = 9 ∧ #Z.corrupt = 8 ∧ 3 * Z.f + 1 ≤ Z.N :=
  ⟨{ N := 25, f := 8, κ := 9, one := by decide, room := by decide, corrupt := {0, 1, 2, 3, 4, 5, 6, 7},
     plus := ⟨{0, 1, 2, 3, 4, 5, 6, 7}, by decide⟩, within := Subset.rfl, family := ∅ }, rfl, rfl, rfl, by decide, by decide⟩

end SeedEngine.Witness.Parts
