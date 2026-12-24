import SeedEngine.Witness.ProgramShort
import SeedEngine.Main

/-! # A long number beside a short one

Each holder deals two numbers. The first is long and stands in the tie modulo `q` alone. The second has weights that total 1023 and
stands in the tie modulo 1021 alone, which has quotients of 31 bits. -/
noncomputable section
namespace SeedEngine.Witness.Mixed
open Finset Function Classical Setting Proof.Plain
open Short (pair spots kind)

variable (Z : Sizes)

/-- The setting of `Witness.ProgramShort` with two numbers. A stream holds pieces of three bits for each number of each holder. -/
@[reducible] def G : Setting :=
  { Short.G Z with
    Num := Bool
    nums := inferInstance
    Stream := Fin Z.N → Bool → Fin 3 → ZMod 2
    stream := inferInstance
    stream' := inferInstance
    Rest := (Fin Z.N → Bool → Fin 3 → ZMod 2) × ((m : pair.Mod) → ZMod (pair.modulus m).p) }

instance : (G Z).Chosen := ⟨Z.plus⟩

theorem plus_eq : (G Z).plus = Z.plus := rfl

instance : Fintype (G Z).Leaf := Fintype.ofEquiv _ (Proof.Game.Errors.leafEquiv (G := G Z))

/-- The leaves fit a tree of eleven layers. -/
theorem leaves_fit : Nonempty ((G Z).Leaf ↪ List.Vector Bool 11) := by
  refine Embedding.nonempty_of_card_le ?_
  rw [← Fintype.card_congr (Proof.Game.Errors.leafEquiv (G := G Z))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit, card_vector,
    Fintype.card_bool, Fintype.sum_sigma, sum_const, card_univ, smul_eq_mul]
  exact (by decide : 2 * 3 + (∑ b : Bool, (pair.modulus b).sums * (pair.modulus b).nbits +
    ∑ b : Bool, (pair.modulus b).sums * (pair.modulus b).kbits) ≤ 2 ^ 11)

/-- Bit `i` of the number `l` of holder `j`. -/
def digit (j : Fin Z.N) (l : Bool) (i : Fin 3) : (G Z).Wire (G Z).bits := .known 0 j fun t => ⟨Z.bit.up (t j l i), Z.bit.up_mem _⟩

/-- Weights that total `7 · 2²⁰` for the number under `q`, and 1023 for the number under 1021. -/
def wt (l : Bool) (i : Fin 3) : ℕ := if l then 2 ^ (20 + i.val) else 341

/-- The number `l` of `j`, from the streams `t` that it holds. -/
def count (l : Bool) (j : Fin Z.N) (t : (G Z).Sets → Option (G Z).Stream) : ℕ :=
  number (wt l) fun i => ∑ U, ((t U).map fun a => a j l i).getD 0 ≠ 0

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
  role m := .sum univ (fun j o _ _ => (count Z m j o.t : ZMod (pair.modulus m).p)) [] id true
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
  weight _ l i := wt l i
  bit j l i := digit Z j l i
  factor _ l ι _ := if l = ι.1 then 1 else 0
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
  ∑ j ∈ Z.corrupt, (count Z ι.1 j fun U => if j ∈ U.1 then none else t U : ZMod (pair.modulus ι.1).p) + shown ι.1 - e ι.1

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
    refine ⟨mem_univ _, (card_le_univ _).trans (by simp), le_rfl, fun l _ => ⟨(by decide : ∀ l, ∑ i : Fin 3, wt l i < 2 ^ 23) l,
      fun i => ⟨placed_known _ _ _ _, known_known _ _ _⟩⟩, fun x l _ => ?_, fun l _ => ⟨((leaves_fit Z).some l).toList,
        ⟨((leaves_fit Z).some l).toList_length, ?_⟩, fun x hx => ?_⟩⟩
    · cases l
      exacts [⟨mem_univ _, (by decide : ∀ l i, wt l i ≠ 0) _ _⟩, trivial, trivial]
    · have e : ∃ l', ((leaves_fit Z).some l').toList = ((leaves_fit Z).some l).toList := ⟨l, rfl⟩
      exact (dif_pos e).trans (congrArg some ((leaves_fit Z).some.injective (List.Vector.toList_injective e.choose_spec)))
    · have h := hx.2
      simp only [program] at h
      split_ifs at h with e
      exact (Option.some.inj h ▸ e.choose_spec :).symm
  sides _ := placed_public _ _ _
  short m _ _ _ l _ _ _ h := by
    have e : l = m := by
      by_contra c
      exact h (if_neg c)
    subst e
    cases l
    exacts [(by decide : ∑ i : Fin 3, wt false i < 2 ^ 10), (by decide : ∑ i : Fin 3, wt true i < 2 ^ 23)]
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
  · exact .family (G := G Z) (L := layout Z) (k := (G Z).bits) 0 _ fun a => ⟨Z.bit.up (a j l i), Z.bit.up_mem _⟩
  · exact .public' (G := G Z) (k := kind Z ι.1) 0 fun e => ⟨e ι.1, trivial⟩

theorem num_eq (h : (G Z).Hand) (e : (G Z).Replies) (j : Fin Z.N) (l : Bool) :
    (program Z).num h e j l = count Z l j (Program.held j h.t) := by
  refine congrArg (number _) (funext fun i => decide_eq_decide.2 (not_congr ?_))
  have e₁ : (program Z).wire (digit Z j l i) none h ((program Z).before 2 e) =
      Z.bit.up (∑ U, ((Program.held j h.t U).map fun a => a j l i).getD 0) := by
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
      ∑ j ∈ univ \ Z.corrupt, (count Z m j (Program.held j h.t) : ZMod (pair.modulus m).p) := by
    refine (if_pos rfl).trans ?_
    exact (congrArg _ (map_zero (kind Z m).pr)).trans (add_zero _)
  have left : (program Z).gap h e ⟨m, ()⟩ = ∑ j, (count Z m j (Program.held j h.t) : ZMod (pair.modulus m).p) - e m := by
    refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (wire_public (program Z) _ _ _ _ _)
    refine (Finset.sum_eq_single m (fun l _ hl => ?_) fun h => absurd (mem_univ _) h).trans ?_
    · exact (congrArg (· * _) (if_neg hl)).trans (zero_mul _)
    · exact (congrArg (· * _) (if_pos rfl)).trans ((one_mul _).trans (congrArg _ (num_eq Z h e j m)))
  refine left.trans ?_
  change _ = gap Z _ ((program Z).open' h.vals) e _ ⟨m, ()⟩
  simp only [gap]
  rw [shown, sum_congr (s₁ := Z.corrupt) rfl fun j hj => congrArg (fun t => (count Z m j t : ZMod (pair.modulus m).p)) (known' j hj),
    ← sum_sdiff (subset_univ Z.corrupt)]
  ring

/-- **A program with ties modulo `q` and short ties modulo 1021 meets all premises** at the sizes with two moduli, for each corrupt set and
each `C⁺`. All holders deal, and each has a long number in the tie modulo `q` alone and a short one in the tie modulo 1021 alone. -/
theorem mixed_ok : (G Z).Ok ∧ (G Z).Paired 256 ∧ (G Z).modulus false = .short 20 ∧ (G Z).Rings 256 (profile Z).used ∧ (∃ M, (profile Z).Ok M) ∧
    ∀ x, ∃ y, (profile Z).parse x = some y ∧ y.prog.dealers = univ ∧ (∀ j, y.prog.numbers j = univ) ∧
      (∀ j l m e, y.prog.factor j l ⟨m, ()⟩ e = if l = m then 1 else 0) ∧
      ∀ j, ∑ i, y.prog.weight j true i = 7 * 2 ^ 20 ∧ ∑ i, y.prog.weight j false i = 1023 := by
  refine ⟨ok Z, paired Z, rfl, ⟨.inl rfl, fun r => r.elim⟩, ⟨fun P => P.natural (layout Z) (gap Z), fun x y hy => ?_,
    by have := Z.one; have := Z.many; show 2 ≤ Z.N; omega, ⟨.two, mem_univ _⟩, Subset.rfl⟩,
    fun x => ⟨_, rfl, rfl, fun _ => rfl, fun _ _ _ _ => rfl,
      fun _ => ⟨(by decide : ∑ i : Fin 3, wt true i = 7 * 2 ^ 20), (by decide : ∑ i : Fin 3, wt false i = 1023)⟩⟩⟩
  cases hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ (gap Z) (shape Z) (plain Z)
  refine ⟨⟨shape Z, pairsSeparate _ _ (fun _ a b _ _ h => ?_) fun _ _ _ => isUnit_one, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅,
    gaps Z⟩, (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩
  have h : pairs Z a = pairs Z b := h
  cases a <;> cases b <;> first | exact Empty.elim ‹Empty› | simp_all [pairs]

/-- **Control.** With the factor 1 in both ties the long number breaks the rule on short numbers. -/
theorem crossed_fails (X : (G Z).Profile) : ¬ Program.Shape { program Z with factor := 1 } X := fun h =>
  absurd (h.short false (show 10 < 23 by decide) ⟨0, by have := Z.many; omega⟩ (mem_univ _) true (mem_univ _) () 0 one_ne_zero)
    (by decide : ¬ ∑ i : Fin 3, wt true i < 2 ^ 10)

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
  · refine no (funext fun ⟨m, _⟩ => ?_)
    obtain ⟨h₁, h₂⟩ := hd m (by show 1 ≤ 5; decide)
    have left : (program Z).gap ((plan Z known j₀).hand t) ((program Z).inView a) ⟨m, ()⟩ =
        ∑ j, (count Z m j (Program.held j t) : ZMod (pair.modulus m).p) - a m := by
      refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (wire_public (program Z) _ _ _ _ _)
      refine (Finset.sum_eq_single m (fun l _ hl => ?_) fun h => absurd (mem_univ _) h).trans ?_
      · exact (congrArg (· * _) (if_neg hl)).trans (zero_mul _)
      · exact (congrArg (· * _) (if_pos rfl)).trans ((one_mul _).trans (congrArg _ (num_eq Z _ _ j m)))
    refine left.trans (sub_eq_zero.2 ?_)
    refine Eq.trans ?_ h₂.symm
    refine Eq.trans (b := ∑ j, d j m) ?_ (show ∑ j, d j m = ∑ j, if j ∈ univ then id (d j m) else 0 from
      sum_congr rfl fun j _ => (if_pos (mem_univ j)).symm)
    refine Eq.trans ?_ h₁.symm
    exact ((congrArg _ (map_zero (kind Z m).pr)).trans (add_zero _)).symm

/-- **A first honest batch passes,** but for the chance that the coin of a level meets a node. -/
theorem mixed_passes (known j₀) :
    Common.mean ((real (profile Z)).law ((plan Z known j₀).run (profile Z)))
      (fun r => Common.ind (¬ ∀ j, (plan Z known j₀).Honest j → (r.2.2 j).isSome)) ≤ (program Z).nodeChance := by
  obtain ⟨-, -, -, -, ⟨M, hM⟩, -⟩ := mixed_ok Z
  exact passesAlways _ (ok Z) _ (M (program Z)) (plan Z known j₀) (hM.good 0 _ rfl).1 (plan_fits Z known j₀) (never Z known j₀)

end SeedEngine.Witness.Mixed
