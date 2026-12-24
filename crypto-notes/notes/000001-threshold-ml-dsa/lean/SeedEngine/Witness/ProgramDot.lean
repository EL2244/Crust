import SeedEngine.Witness.ProgramExactRules
import SeedEngine.Witness.ProgramBasis
import SeedEngine.Witness.ProgramRelaid
import SeedEngine.Proof.Dots
import SeedEngine.Proof.Honest

/-! # A dot that folds on joined products

The program keeps a dot of drawn bits with 3 rows, 256 columns, 2 outer lanes and 4 terms. Its rows hold 6,144 products. The check joins
them to 8, which two levels fold with the last mask, as the specification lays them out. -/
noncomputable section
namespace SeedEngine.Witness.Dotted
open Finset Function Classical Common Setting Sizes Proof.Plain Proof.Dots
open scoped ENNReal

/-- The lanes of the dot: row, column and outer lane. -/
abbrev Lane := Fin 3 × Fin 256 × Fin 2
/-- The sources in a stream: pieces of the bits of both sides. -/
abbrev Src := (Fin 3 → Fin 4 → Fin 2 → ZMod 2) × (Fin 256 → Fin 4 → Fin 2 → ZMod 2)

/-- The names. A stream holds the sources and a piece of each mask, and a request is named by its salts. -/
@[reducible] def names (N : ℕ) : Names where
  Place := Lane
  Claim := Empty
  Tie := Empty
  Num := Empty
  Digit := Empty
  sort _ := .bit
  claimSort _ := .bit
  Car _ := Empty
  Las _ := Empty
  Out _ := Lane
  Stream := Src × (Lane → ZMod 2)
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Src × (Lane → ZMod 2)
  Name := Fin N → Digest

variable (Z : Sizes)

/-- The setting. -/
abbrev G : Setting := Z.setting (names Z.N)

instance : (G Z).Chosen := ⟨Z.plus⟩

/-- The layout of the streams. -/
def layout : (G Z).Layout := ⟨Src, Prod.fst, .refl _⟩

/-- A drawn bit. -/
def drawn (g : Src → ZMod 2) : (G Z).Wire Z.bit := .drawn 0 fun t => ⟨Z.bit.up (g t.1), Z.bit.up_mem _⟩
/-- Lane `o` of the entries `L(r, b)` and `R(k, b)`. -/
def left (r : Fin 3) (b : Fin 4) (o : Fin 2) : (G Z).Wire Z.bit := drawn Z fun a => a.1 r b o
@[inherit_doc left] def right (k : Fin 256) (b : Fin 4) (o : Fin 2) : (G Z).Wire Z.bit := drawn Z fun a => a.2 k b o

/-- The outputs are the kept lanes. -/
def out : (s : Row4) → Lane → Option ((G Z).Output (Z.kind s))
  | .bit, p => some ⟨.held (G := G Z) p 0 none fun t => t.2 p, none, ∅⟩
  | _, _ => none

/-- The program with a pair for each row and six levels. -/
def core : (G Z).Program :=
  { Z.empty (names Z.N) with
    round := fun _ => 1, role := fun p => .kept univ ⟨List.ofFn fun b => (left Z p.1 b p.2.2, right Z p.2.1 b p.2.2), []⟩
    mask := fun p t => t.2 p, out := out Z }

/-- The lanes of one row and one outer lane share a weight. -/
def pair : (G Z).Line → (G Z).A × Option (G Z).B
  | .place p => (.inl (p.1, 0, p.2.2), none)
  | l => Z.pairs _ l

/-- Column `k` takes the basis element `x^k`. -/
def scale : (c : (G Z).Rg) → (G Z).Line → ((G Z).ring c).Λ
  | .two, .place p => (powers 256).gen ^ p.2.1.val
  | _, _ => 1

/-- Only `K` folds, by eight and then by two. -/
def blocks : (G Z).Rg → List ℕ
  | .two => [8, 2]
  | _ => []

/-- The program with these groups and levels, in which each product stands alone. -/
def alone : (G Z).Program := relaid (core Z) (core Z).order (pair Z) (scale Z) (blocks Z)

/-- Its dot. -/
def dot (s : Fin 1) : (alone Z).Dot .two s where
  lanes := 2
  rows := 3
  cols := 256
  terms := 4
  one := by decide
  line r k o := .place (r, k, o)
  x := (powers 256).gen
  ω v r o := ((v.step 1).coins .two).1.1 (.inl (r, 0, o))
  L u W v r b o := 1 * intoK ((alone Z).wire (left Z r b o) u W.toHand ((alone Z).before 1 ((alone Z).replies v)))
  R u W v k b o := intoK ((alone Z).wire (right Z k b o) u W.toHand ((alone Z).before 1 ((alone Z).replies v)))
  weight _ _ _ _ := congrArg _ (one_mul _)
  prods _ _ _ _ _ _ := by
    rw [Subsingleton.elim s 0]
    exact List.map_ofFn ..

/-- The dots of each ring. -/
def dots : (c : (G Z).Rg) → (s : Fin 1) → List ((alone Z).Dot c s)
  | .two, s => [dot Z s]
  | _, _ => []

theorem mem_lines {s} (p : Lane) : .place p ∈ (dot Z s).lines :=
  List.mem_flatMap.2 ⟨p.1, List.mem_finRange _, List.mem_flatMap.2 ⟨p.2.1, List.mem_finRange _, List.mem_ofFn.2 ⟨p.2.2, rfl⟩⟩⟩

theorem apart (c s) : ((dots Z c s).flatMap (·.lines)).Nodup := by
  cases c with
  | two =>
    have e : (dot Z s).lines = (List.finRange 3 ×ˢ List.finRange 256 ×ˢ List.finRange 2).map Line.place := by
      simp only [Program.Dot.lines, List.ofFn_eq_map, SProd.sprod, List.product, List.map_flatMap, List.map_map]
      rfl
    rw [dots, List.flatMap_singleton, e]
    exact ((List.nodup_finRange _).product ((List.nodup_finRange _).product (List.nodup_finRange _))).map fun _ _ => Line.place.inj
  | _ => exact List.nodup_nil

theorem framed : Framed (core Z) := ⟨rfl, rfl, rfl, fun h => absurd h not_nonempty_empty, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4000 in
theorem all (l) : l ∈ (alone Z).lines := by
  rw [show (alone Z).lines = _ from (framed Z).lines]
  exact mem_toList.2 (mem_univ l)

/-- The joined products of the dot, taken by choice from the claim that dots join. `dot_ok` fixes the list that they give. -/
def joined := (dotsJoin (G Z) (alone Z) (nodup_toList _) (all Z) (dots Z) (apart Z)).choose

/-- The program. -/
def program : (G Z).Program := { alone Z with joins := joined Z }

/-- Each list of salts names a request. -/
def parse (x : Fin Z.N → Digest) : Option (G Z).Request := some ⟨program Z, x, fun _ c => c.elim⟩
/-- The profile. -/
abbrev X : (G Z).Profile := profile (n := names Z.N) (parse Z) Z.N

theorem core_shape : (core Z).Shape (X Z) := by
  refine (framed Z).shape _ _ (by simp) ⟨fun p S φ _ h => ?_, fun c => c.elim⟩ (fun _ => .inl rfl)
    (fun p => ⟨⟨le_rfl, (framed Z).panel _, ⟨fun t ht => ?_, nofun⟩, (framed Z).checks _⟩, le_rfl⟩) le_rfl (fun c => c.elim)
    (fun s o u h => ?_) (fun h => absurd h not_nonempty_empty) (fun j hj => absurd hj (notMem_empty j)) fun ι => ι.2.elim
  · rcases h with h | ⟨_, h⟩ <;> cases h
    exact List.length_ofFn.le
  · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ht
    exact ⟨placed_drawn _ _ _, placed_drawn _ _ _, rfl⟩
  · cases s <;> cases h
    exact ⟨placed_held _ _ _ _ _, nofun⟩

theorem plain : (core Z).Plain (layout Z) := by
  have built {v A B} (g) : (core Z).Built (layout Z) v A B (drawn Z g) :=
    .family (G := G Z) (L := layout Z) (k := Z.bit) 0 _ fun a : Src => ⟨Z.bit.up (g a), Z.bit.up_mem _⟩
  refine ⟨⟨⟨fun a b h h' => Prod.ext h (funext fun p => h' p trivial), fun a m => ⟨(a.1, m), rfl, fun _ _ => rfl⟩⟩,
    fun p => ⟨fun t ht => ?_, nofun⟩, fun c => c.elim, fun j hj => absurd hj (notMem_empty j), fun ι => ι.2.elim,
    fun s o u h => ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun p ⟨S, φ, h⟩ => by cases h⟩
  · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ht
    exact ⟨built fun a => a.1 p.1 b p.2.2, built fun a => a.2 p.2.1 b p.2.2, rfl⟩
  · cases s <;> cases h
    exact ⟨.kept (G := G Z) (P := core Z) (p := o) trivial rfl, Z.bit_exact⟩

theorem lies {c l} (h : (alone Z).Lies c l) : c = .two ∧ ∃ p, l = .place p := by
  cases l with
  | place p =>
    cases c with
    | two => exact ⟨rfl, p, rfl⟩
    | _ => cases h.2
  | claim n => exact n.elim
  | coin b => exact absurd h.2 not_nonempty_empty
  | layer j i => exact absurd h.2.1 (notMem_empty j)
  | leaves j => exact absurd h.2 (notMem_empty j)

theorem independent : LinearIndependent (ZMod 2) fun k : Fin 256 => (powers 256).gen ^ k.val := by
  have d : (powers 256).dim = 256 := (powers 256).finrank.symm.trans (GaloisField.finrank 2 (by norm_num))
  have := (powers 256).basis.linearIndependent.comp (Fin.cast d.symm) (Fin.cast_injective _)
  simpa only [Function.comp_def, PowerBasis.basis_eq_pow, Fin.val_cast] using this

theorem separates : (alone Z).Separates := basesSeparate _ _ fun c a => by
  by_cases e : c = .two
  · subst e
    choose place hp using fun l : {l // (alone Z).Lies .two l ∧ (alone Z).pair l = a} => (lies Z l.2.1).2
    refine ⟨(algebraMap (ZMod 2) FieldK).range, fun l h _ => ?_, ?_⟩
    · obtain ⟨-, p, rfl⟩ := lies Z h
      rintro ι ⟨⟩
      refine ⟨one_mem _, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact ⟨v, (DFunLike.congr_fun (RingHom.ext_zmod (intoK.comp (ZMod.castHom (dvd_refl 2) FieldE)) (algebraMap _ _)) v).symm⟩
    · have := (independent_range independent).comp (fun l => (place l).2.1) fun l l' e => by
        have k : pair Z (.place (place l)) = pair Z (.place (place l')) := by
          rw [← hp, ← hp]
          exact l.2.2.trans l'.2.2.symm
        simp only [pair, Prod.mk.injEq, Sum.inl.injEq, true_and, and_true] at k
        exact Subtype.ext (by rw [hp, hp, Prod.ext k.1 (Prod.ext e k.2)])
      exact (funext fun l => (congrArg (scale Z .two) (hp l)).symm :
        ((fun k : Fin 256 => (powers 256).gen ^ k.val) ∘ fun l => (place l).2.1) = fun l => scale Z .two l.1) ▸ this
  · have : IsEmpty {l // (alone Z).Lies c l ∧ (alone Z).pair l = a} := ⟨fun l => e (lies Z l.2.1).1⟩
    exact ⟨⊤, fun l h => (e (lies Z h).1).elim, linearIndependent_empty_type⟩

theorem spec : (program Z).Joins ∧ ∀ u W v s, (program Z).products .two u W v s = (dot Z s).joined u W v := by
  obtain ⟨a, b⟩ := (dotsJoin (G Z) (alone Z) (nodup_toList _) (all Z) (dots Z) (apart Z)).choose_spec
  refine ⟨a, fun u W v s => (b .two u W v s).1.trans ?_⟩
  rw [Program.withDots, show Program.entries _ _ _ _ _ _ = [] from List.flatMap_eq_nil_iff.2 fun l hl => ?_]
  · exact List.flatMap_singleton ..
  · have n : ¬ (alone Z).Lies .two l := fun h => by
      obtain ⟨-, p, rfl⟩ := lies Z h
      exact of_decide_eq_true (List.mem_filter.1 hl).2 (List.mem_flatMap.2 ⟨_, List.mem_singleton_self _, mem_lines Z p⟩)
    erw [row_of_not_lies n]
    rfl

theorem eight (u W v s) : ((program Z).products .two u W v s).length = 8 := by
  rw [(spec Z).2, Program.Dot.joined, List.length_flatMap]
  simp only [List.length_ofFn]
  rfl

theorem many (u W v s) : ((alone Z).entries .two u W v s).length = 6144 := by
  refine (List.length_flatMap ..).trans ((sum_map_toList ..).trans ?_)
  refine (Fintype.sum_of_injective (Line.place (G := G Z)) (fun _ _ => Line.place.inj) (fun _ => 4) _ (fun l hl => ?_) fun p => ?_).symm.trans
    (by simp)
  · rw [row_of_not_lies fun h => hl (let ⟨p, e⟩ := (lies Z h).2; ⟨p, e.symm⟩)]
    rfl
  · exact ((congrArg List.length (own_dot (dot Z s) u W v p.1 p.2.1 p.2.2)).trans List.length_ofFn).symm

theorem shape : (program Z).Shape (X Z) :=
  { core_shape Z with
    blocks := fun c => by
      cases c
      exacts [⟨(by decide : 2 ≤ 6), (by decide : ∀ b ∈ [8, 2], 1 ≤ b ∧ b ≤ 8), fun _ => mem_univ _⟩,
        ⟨Nat.zero_le _, nofun, fun _ => mem_univ _⟩, ⟨Nat.zero_le _, nofun, fun _ => mem_univ _⟩]
    folds := fun c o W v s => by
      by_cases e : c = .two
      · subst e
        rw [if_pos (show (program Z).Folds .two from nofun), eight]
        exact fun i hi => ⟨i, ⟨show i < 16 by omega, rfl⟩, fun m hm => Option.some.inj hm.2⟩
      · rw [if_neg (show ¬ (program Z).Folds c from fun f => f (by cases c <;> first | rfl | exact absurd rfl e))]
        refine .inl (List.flatMap_eq_nil_iff.2 fun l _ => ?_)
        erw [row_of_not_lies (P := alone Z) fun h => e (lies Z h).1]
        rfl
    rings := nofun
    joins := (spec Z).1 }

theorem run_eq (h x named) : ∀ r, (program Z).run h x named r = (core Z).run h x named r
  | 0 => rfl
  | r + 1 => by
    funext p
    rw [run_succ, run_succ, run_eq h x named r]
    rfl

theorem good : (program Z).Good ((core Z).natural (layout Z) 0) (X Z) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ 0 (core_shape Z) (plain Z)
  refine ⟨shape Z, separates Z, fun _ _ _ c => c.elim, h₁, h₂, h₃, fun a b x named r => ?_, h₅, fun h => absurd h not_nonempty_empty⟩
  rw [run_eq, run_eq]
  exact h₄ a b x named r

/-- **A program with a dot that folds on joined products meets all rules,** for each corrupt set and each `C⁺`. Its rows hold 6,144
products, and the check lists the eight joined products of the specification in two levels. -/
theorem dot_ok : (G Z).Ok ∧ (∃ M, (X Z).Ok M) ∧ (∀ x, ∃ y, (X Z).parse x = some y ∧ y.prog = program Z) ∧
    (program Z).blocks .two = [8, 2] ∧ ∀ u W v s, ((program Z).entries .two u W v s).length = 6144 ∧
      (program Z).products .two u W v s = (dot Z s).joined u W v ∧ ((program Z).products .two u W v s).length = 8 := by
  refine ⟨Z.setting_ok _, ⟨fun _ => (core Z).natural (layout Z) 0, profile_ok _ _ _ (by have := Z.one; have := Z.many; omega)
    fun x y hy => ?_⟩, fun x => ⟨_, rfl, rfl⟩, rfl, fun u W v s => ⟨many Z u W v s, (spec Z).2 u W v s, eight Z u W v s⟩⟩
  cases hy
  exact ⟨good Z, (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩

/-- **Control: the two levels need the joined products.** With each product alone, the same program lacks the shape in each profile. -/
theorem alone_fails (Y : (G Z).Profile) : ¬ (alone Z).Shape Y := fun h => by
  have := h.folds .two none ⟨⟨fun _ => Classical.arbitrary _, fun _ _ => none, 0, 0⟩, fun _ => Classical.arbitrary _⟩ [] 0
  rw [if_pos (show (alone Z).Folds .two from nofun), Program.products_alone rfl, many] at this
  obtain ⟨n, ⟨a, b⟩, -⟩ := this 16 (by norm_num)
  obtain rfl := Option.some.inj b
  exact absurd a (Nat.lt_irrefl 16)

/-- A plan with any known streams. -/
def plan (known : (G Z).Table) : (G Z).Plan where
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
  lead := 0

set_option maxRecDepth 4000 in
theorem plan_fits (known) : (plan Z known).Fits (X Z) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))

/-- **An honest batch of this program passes.** All honest holders get a result but for chance `30 / 2²⁵⁶`, for any known streams. -/
theorem dot_passes (known : (G Z).Table) : mean ((real (X Z)).law ((plan Z known).run (X Z)))
    (fun r => ind (¬ ∀ j ∉ Z.corrupt, (r.2.2 j).isSome)) ≤ 2 * (15 / 2 ^ 256) := by
  have := Proof.Honest.passesAlways _ (Z.setting_ok _) _ _ (plan Z known) (good Z) (plan_fits Z known) fun t a => by
    rintro (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
    exacts [k trivial, not_nonempty_empty k]
  refine le_trans (mean_ind_mono _ fun r _ => mt fun b j hj => b j ⟨mem_univ _, hj⟩) (this.trans_eq ?_)
  unfold Program.nodeChance
  rw [Fintype.sum_eq_single Ring3.two fun c hc => by cases c <;> first | exact absurd rfl hc | exact (congrArg (· * _) Nat.cast_zero).trans (zero_mul _),
    show residues ((G Z).ring .two).Λ = 2 ^ 256 from residues_galoisField 2 256]
  exact congrArg₂ (· * ·) Nat.cast_ofNat (by norm_num)

end SeedEngine.Witness.Dotted
