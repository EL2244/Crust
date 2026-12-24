import SeedEngine.Witness.ProgramSetting
import SeedEngine.Proof.Moduli
import SeedEngine.Proof.PlainSeparates

/-! # The setting meets its premises, and framed programs have the layout that the rules ask for -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Setting

/-- A bound on the products of each form bounds those of each row. -/
theorem row_prods_le {G : Setting} (P : G.Program) (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) (m : ℕ)
    (hp : ∀ p S φ, (P.into (G.sort p) c).isSome → (P.role p = .kept S φ ∨ ∃ how, P.role p = .opened S φ how) →
      φ.prods.length ≤ m)
    (hc : ∀ n j φ, (P.into (G.claimSort n) c).isSome → P.claim n = some (j, φ) → φ.prods.length ≤ m)
    (hl : c = .two → P.Linked → 1 ≤ m) (l : G.Line) : (P.row c o W v l).prods.length ≤ m := by
  cases l with
  | place p =>
    simp only [Program.row]
    split
    · rename_i h1 h2
      simpa [Program.formRow] using hp p _ _ (by rw [h2]; rfl) (.inl h1)
    · rename_i h1 h2
      simpa [Program.formRow] using hp p _ _ (by rw [h2]; rfl) (.inr ⟨_, h1⟩)
    · exact Nat.zero_le _
  | claim a =>
    simp only [Program.row]
    split
    · rename_i h1 h2
      simpa [Program.formRow] using hc a _ _ (by rw [h2]; rfl) h1
    · exact Nat.zero_le _
  | coin b => cases c <;> exact Nat.zero_le _
  | leaves j => cases c <;> exact Nat.zero_le _
  | layer j i =>
    cases c with
    | two =>
      simp only [Program.row, Program.linkRow]
      split_ifs with h
      · exact hl rfl ⟨j, h.1⟩
      · exact Nat.zero_le _
    | odd => exact Nat.zero_le _
    | more r => exact Nat.zero_le _

theorem entries_le {G : Setting} (P : G.Program) (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) (s : G.σ) (m : ℕ)
    (h : ∀ l, (P.row c o W v l).prods.length ≤ m) : (P.entries c o W v s).length ≤ P.lines.length * m := by
  rw [Program.entries, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ m fun x hx => ?_).trans (by simp)
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (h l)

/-- The number of lines. -/
theorem card_line (G : Setting) : Fintype.card G.Line ≤
    Fintype.card G.Place + (Fintype.card G.Claim + (2 + Fintype.card G.H * (parts G.deep + 1))) := by
  let code : G.Line → G.Place ⊕ G.Claim ⊕ Bool ⊕ G.H × Option (Fin (parts G.deep))
    | .place p => .inl p
    | .claim c => .inr (.inl c)
    | .coin b => .inr (.inr (.inl b))
    | .layer j i => .inr (.inr (.inr (j, some i)))
    | .leaves j => .inr (.inr (.inr (j, none)))
  refine (Fintype.card_le_of_injective code fun a b h => ?_).trans_eq (by simp)
  cases a <;> cases b <;> simp_all [code]

namespace Sizes
variable (Z : Sizes) (n : Names)

/-- The setting meets the premises on sizes and rings. -/
theorem setting_ok : (Z.setting n).Ok where
  one := Z.one
  within := Z.within
  field := Field.toIsField FieldK
  char := inferInstanceAs (CharP FieldK 2)
  order := linkGenerator.choose_spec
  pointE _ := rfl
  slotE _ := rfl
  pointQ _ _ := rfl
  slotQ _ _ := rfl
  sizes _ := Proof.largeFits 9
  free _ d h := by
    have li := basisF.linearIndependent.comp (Fin.castLE (by norm_num : 9 ≤ 11)) (Fin.castLE_injective _)
    refine funext (Fintype.linearIndependent_iff.1 li d (Eq.trans (sum_congr rfl fun t _ => ?_) h))
    rw [Algebra.smul_def, mul_comm]
    rfl

/-- The sizes. -/
theorem setting_sizes : Fintype.card (Z.setting n).K.Λ = 2 ^ 256 ∧ Fintype.card ((Z.setting n).F ()).Λ = q ^ 11 ∧
    ((Z.setting n).modulus ()).sums = 9 ∧ Fintype.card (Z.setting n).Dg = 2 ^ 512 ∧ Fintype.card (Z.setting n).Mac = 2 ^ 256 ∧
    ∀ c, 2 ^ 252 ≤ residues ((Z.setting n).ring c).Λ := by
  refine ⟨?_, ?_, rfl, ?_, ?_, fun c => ?_⟩
  · exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 256 (by norm_num))
  · exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card q 11 (by norm_num))
  · refine Nat.card_eq_fintype_card.symm.trans ?_
    change Nat.card (Fin 512 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · refine Nat.card_eq_fintype_card.symm.trans ?_
    change Nat.card (Fin 256 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · cases c with
    | two => exact le_of_le_of_eq (Nat.pow_le_pow_right two_pos (by norm_num)) (residues_galoisField 2 256).symm
    | odd => exact le_of_le_of_eq (by norm_num) (residues_galoisField q 11).symm
    | more r => exact le_of_le_of_eq (Nat.pow_le_pow_right two_pos (by norm_num)) large.residues_eq.symm

theorem pairs_injective : Injective (Z.pairs n) := fun a b h => by
  cases a <;> cases b <;> simp_all [pairs]

/-- The leaves fit a tree of ten layers. -/
theorem position_injective (nums : Fintype.card n.Num ≤ 18) (digits : Fintype.card n.Digit ≤ 23) :
    Injective (Z.position n) := by
  let code : (Z.setting n).Leaf → n.Num × n.Digit ⊕ Fin 9 × Fin 23 ⊕ Fin 9 × Fin 43
    | .num l i => .inl (l, i)
    | .nu t i => .inr (.inl (t.2, i))
    | .quot t i => .inr (.inr (t.2, i))
  have le : Fintype.card (Z.setting n).Leaf ≤ Fintype.card (List.Vector Bool 10) := by
    refine (Fintype.card_le_of_injective code fun a b h => ?_).trans ?_
    · rcases a with _ | ⟨⟨⟨⟩, _⟩, _⟩ | ⟨⟨⟨⟩, _⟩, _⟩ <;> rcases b with _ | ⟨⟨⟨⟩, _⟩, _⟩ | ⟨⟨⟨⟩, _⟩, _⟩ <;> simp_all [code]
    · have := Nat.mul_le_mul nums digits
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_vector, Fintype.card_bool]
      omega
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le le
  exact epsilon_spec (p := fun g : (Z.setting n).Leaf → List.Vector Bool 10 => Injective g) ⟨e, e.injective⟩

variable {Z n} {P : (Z.setting n).Program}

/-- The forms of rows in the kinds `T` have at most `m` products. -/
def Few (P : (Z.setting n).Program) (T : Row4 → Prop) (m : ℕ) : Prop :=
  (∀ p S φ, T (n.sort p) → (P.role p = .kept S φ ∨ ∃ how, P.role p = .opened S φ how) → φ.prods.length ≤ m) ∧
  ∀ c j φ, T (n.claimSort c) → P.claim c = some (j, φ) → φ.prods.length ≤ m

theorem Framed.checks (hP : Framed P) (s : Row4) : P.Checks s := by
  unfold Program.Checks
  rw [hP.into]
  cases s
  exacts [⟨.two, rfl⟩, ⟨.odd (), rfl⟩, ⟨.odd (), rfl⟩, ⟨.more (), rfl⟩]

theorem many'' : 2 * Z.f + 1 ≤ #(univ : Finset (Fin Z.N)) := by simpa using Z.many

theorem many' : Z.f + 1 ≤ #(univ : Finset (Fin Z.N)) := le_trans (by omega) many''

theorem Framed.panel (hP : Framed P) {k : Kind _ _} (φ : (Z.setting n).Form k) : P.Panel univ φ :=
  ⟨hP.preparers ▸ Subset.rfl, many', fun _ => many''⟩

theorem Framed.separates (hP : Framed P) : P.Separates :=
  Proof.Plain.pairsSeparate _ P (fun _ _ _ _ _ h => Z.pairs_injective n (hP.pair ▸ h)) fun c l _ => by
    rw [hP.scale]
    exact isUnit_one

theorem leaves_spec {j : Fin Z.N} {x : List Bool} {l : (Z.setting n).Leaf} (h : leaves P j x = some l) :
    P.Uses j l ∧ (Z.position n l).toList = x := by
  unfold leaves at h
  split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec

theorem leaves_position (inj : Injective (Z.position n)) {j : Fin Z.N} {l : (Z.setting n).Leaf} (h : P.Uses j l) :
    leaves P j (Z.position n l).toList = some l := by
  have e : ∃ l', P.Uses j l' ∧ (Z.position n l').toList = (Z.position n l).toList := ⟨l, h, rfl⟩
  rw [leaves, dif_pos e]
  exact congrArg some (inj (List.Vector.toList_injective e.choose_spec.2))

theorem Framed.lines_le (hP : Framed P) (names : Fintype.card n.Place + Fintype.card n.Claim ≤ 2 ^ 14) :
    P.lines.length * 4 < 8 ^ 6 := by
  have a : Fintype.card (Z.setting n).Line ≤
    Fintype.card n.Place + (Fintype.card n.Claim + (2 + Fintype.card (Fin Z.N) * (parts 10 + 1))) := card_line (Z.setting n)
  have := Z.few
  rw [Fintype.card_fin, show parts 10 + 1 = 56 from rfl] at a
  rw [hP.lines, length_toList, card_univ]
  omega

theorem Framed.shape (hP : Framed P) (parse : n.Name → Option (Z.setting n).Request) (width : ℕ)
    (names : Fintype.card n.Place + Fintype.card n.Claim ≤ 2 ^ 14) (few : Few P (fun _ => True) 4)
    (blocks : ∀ c, P.blocks c = List.replicate 6 8 ∨
      (P.blocks c = [] ∧ (c = .two → ¬ P.Linked) ∧ Few P (fun s => (Z.ways n s c).isSome) 0))
    (places : ∀ p, P.Fitted p ∧ P.round p ≤ P.span) (depth : 1 ≤ P.depth)
    (claims : ∀ c j φ, P.claim c = some (j, φ) → φ.All fun w => P.Placed False w ∧ P.Known j w)
    (outputs : ∀ s o u, P.out s o = some u → P.Placed False u.wire ∧ ∀ j ∈ u.knows, P.Known j u.wire)
    (link : P.Linked → 1 ≤ P.tied ∧ P.tied + 4 ≤ P.depth ∧ Fintype.card n.Num ≤ 18 ∧ Fintype.card n.Digit ≤ 23)
    (dealers : ∀ j ∈ P.dealers, ∀ l ∈ P.numbers j,
      ∑ i, P.weight j l i < 2 ^ 23 ∧ ∀ i, P.Placed False (P.bit j l i) ∧ P.Known j (P.bit j l i))
    (sides : ∀ ι, P.Placed False (P.side ι))
    (late : ∀ p, P.depth < P.round p → P.round p ≤ P.span → P.Loose p := by exact fun _ a b => absurd b a.not_ge)
    (rings : ∀ R, P.rings = some R → R.Nonempty ∧ ∀ c, P.Tests c → c ∈ R := by exact nofun)
    (fair : P.Fair := by exact SeedEngine.Setting.Program.fair_first rfl rfl)
    (under : P.under = fun _ _ => True := by rfl) (alone : P.joins = fun _ _ => none := by rfl) :
    P.Shape (profile parse width) where
  joins := Program.joins_alone alone
  factors _ _ _ _ _ _ h := absurd (by rw [under]; trivial) h
  unused l _ b := absurd b (Program.dealing_all under l _)
  preparers := by
    rw [hP.preparers, hP.targets]
    exact ⟨Subset.rfl, many''⟩
  places := places
  depth := depth
  claims c j φ h := ⟨hP.preparers ▸ mem_univ _, claims c j φ h, hP.checks _⟩
  outputs := outputs
  link h := ⟨(link h).1, (link h).2.1, mem_univ _, fun _ => mem_univ _⟩
  dealers j hj := by
    have hl : P.Linked := ⟨j, hj⟩
    obtain ⟨-, -, nums, digits⟩ := link hl
    rw [hP.leafAt hl, hP.layers]
    refine ⟨hP.preparers ▸ mem_univ _, (card_le_univ _).trans (nums.trans (by norm_num)), le_rfl, dealers j hj,
      fun x l h => (leaves_spec h).1, fun l h => ⟨(Z.position n l).toList,
        ⟨(Z.position n l).toList_length, leaves_position (Z.position_injective n nums digits) h⟩, fun x hx => ?_⟩⟩
    exact (leaves_spec hx.2).2.symm
  sides := sides
  late := late
  fair := fair
  rings R e := ⟨(rings R e).1, subset_univ _, (rings R e).2⟩
  wide := by
    rw [hP.preparers, hP.wide]
    exact ⟨Subset.rfl, many''⟩
  narrow := by
    rw [hP.preparers, hP.narrow]
    exact ⟨Subset.rfl, many'⟩
  rowed _ _ _ := mem_univ _
  lines := by
    rw [hP.lines]
    exact ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks c := by
    rcases blocks c with h | ⟨h, -⟩ <;> rw [h]
    · exact ⟨le_rfl, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => mem_univ _⟩
    · exact ⟨Nat.zero_le _, fun b hb => absurd hb List.not_mem_nil, fun _ => mem_univ _⟩
  folds c o W v s := by
    rcases blocks c with h | ⟨h, two, flat⟩
    · have le := entries_le P c o W v s 4 (row_prods_le P c o W v 4 (fun p S φ _ => few.1 p S φ trivial)
        (fun a j φ _ => few.2 a j φ trivial) fun _ _ => by norm_num)
      have lt := hP.lines_le names
      rw [if_pos (show P.Folds c by rw [Program.Folds, h]; simp), h, hP.layout, Program.products_alone alone]
      intro i hi
      refine ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
      rw [List.prod_replicate]
      omega
    · have le := entries_le P c o W v s 0 (row_prods_le P c o W v 0 (fun p S φ e => flat.1 p S φ (hP.into ▸ e))
        (fun a j φ e => flat.2 a j φ (hP.into ▸ e)) fun e l => absurd l (two e))
      rw [if_neg (show ¬ P.Folds c from fun e => e h)]
      exact .inl (List.eq_nil_of_length_eq_zero (by omega))

/-- The premises on a profile, from those on its programs. -/
theorem profile_ok (parse : n.Name → Option (Z.setting n).Request) (width : ℕ) (M : (Z.setting n).Program → (Z.setting n).Matching)
    (two : 2 ≤ width) (good : ∀ x y, parse x = some y → y.prog.Good (M y.prog) (profile parse width) ∧ #y.fields ≤ width) :
    (profile parse width).Ok M :=
  ⟨good, two, ⟨.two, mem_univ _⟩, Subset.rfl⟩

end Sizes
end SeedEngine.Witness
