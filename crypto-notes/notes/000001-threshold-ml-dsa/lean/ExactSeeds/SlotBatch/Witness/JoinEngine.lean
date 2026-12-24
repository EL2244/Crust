import ExactSeeds.SlotBatch.Witness.Base
import ExactSeeds.SlotRuns.Statement.Completes
import ExactSeeds.Shares.Witness.Engine
/-! # An engine of runs among 25 holders on nine slots

All 25 holders are online and nine approve in a round of their own. Checks do not fold, and gates have the late mark. Top and
Fetch are packed, and so are Low and Release under lever (b).
Points, slots, digests and keys for covers are those of the setting for batches. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Module
open SlotRuns (Engine Rg Place)
open Shares.Witness (K degree node byPairs blocks lay panel first embE card_K panel_subset card_panel)

/-- The profile. A place of Low opens on a panel of nine, or on 17 senders if it is packed. -/
@[reducible] def profile (lever : Bool) : Profile := ⟨25, 8, 25, 25, 9, design, true, true, true, true, true,
  fun O k S => if lever then O ⊆ S ∨ 17 ≤ #S else panel 9 O k.val ⊆ S⟩
theorem profile_valid (lever : Bool) : (profile lever).Valid := by
  cases lever <;> refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun O k => ?_, by decide⟩
  · exact ⟨panel_subset _ _ _, fun _ _ _ _ h a b => lt_of_lt_of_le (card_panel (n := 9) (by change #O = 25 at h; omega) k).ge
      (card_le_card (subset_inter a b))⟩
  · refine ⟨.inl Subset.rfl, fun P hP P' hP' h a b => ?_⟩
    have big {S : Finset (Fin 25)} (c : O ⊆ S ∨ 17 ≤ #S) : 17 ≤ #S := c.elim (fun s => by
      have := card_le_card s; change #O = 25 at h; omega) id
    have := big a
    have := big b
    have := card_union_add_card_inter P P'
    have : #(P ∪ P') ≤ 25 := (card_le_univ _).trans_eq (Fintype.card_fin 25)
    change 8 < _
    omega

/-! ## Short verdicts and bundles -/

/-- The number of coordinates that Verdict keeps. -/
def kept (brief : Bool) : Rg → ℕ
  | .two => if brief then 160 else 256 | .short => if brief then 16 else 26 | .long => if brief then 7 else 11
theorem kept_le (brief : Bool) (c : Rg) : kept brief c ≤ degree c := by cases brief <;> cases c <;> decide
def basisK (c : Rg) : Basis (Fin (degree c)) c.V (K c) := finBasisOfFinrankEq _ _ (GaloisField.finrank _ (NeZero.ne _))
/-- The first coordinates along a basis. -/
def cut (brief : Bool) (c : Rg) : K c →+ (Fin (kept brief c) → c.V) :=
  Pi.addMonoidHom fun i => ((basisK c).coord (Fin.castLE (kept_le brief c) i)).toAddMonoidHom
theorem cut_onto (brief : Bool) (c : Rg) : Surjective (cut brief c) := fun v =>
  ⟨(basisK c).equivFun.symm (extend (Fin.castLE (kept_le brief c)) v 0), funext fun i =>
    (congrFun ((basisK c).equivFun.apply_symm_apply _) _).trans ((Fin.castLE_injective _).extend_apply ..)⟩
/-- The rank of a place among the places of its slot. -/
def rank {α σ : Type} (D : Finset α) (h : α → σ) (y : α) : ℕ := ({y' ∈ D | h y' = h y} : Finset α).toList.idxOf y
theorem rank_le {α σ : Type} [Fintype α] (D : Finset α) (h : α → σ) (y : α) : rank D h y ≤ Fintype.card α :=
  List.idxOf_le_length.trans ((length_toList _).trans_le (card_le_univ _))
theorem rank_inj {α σ : Type} {D : Finset α} {h : α → σ} {y y' : α} (hy : y ∈ D) (e : h y = h y')
    (r : rank D h y = rank D h y') : y = y' := by
  rw [rank, rank, ← e] at r
  exact (List.idxOf_inj (mem_toList.2 ((mem_filter (s := D) (p := fun y' => h y' = h y)).2 ⟨hy, rfl⟩))).1 r
/-- A bound on the bundles of a round. -/
def room (n : ℕ) : ℕ := ∑ c, Fintype.card (Fin n × Place design c) + 1
theorem rank_lt {n : ℕ} {σ : Type} (c : Rg) (D : Finset (Fin n × Place design c)) (h : _ → σ) (y) (w : ℕ) : rank D h y / w < room n :=
  Nat.lt_succ_of_le ((Nat.div_le_self ..).trans ((rank_le ..).trans
    (single_le_sum (f := fun c => Fintype.card (Fin n × Place design c)) (fun _ _ => Nat.zero_le _) (mem_univ c))))
/-- Eight bits or one residue share a slot of a bundle. -/
def lanes : Rg → ℕ | .two => 8 | _ => 1
theorem lanes_pos (c : Rg) : 0 < lanes c := by cases c <;> decide

variable (κ : Eight) (lever brief : Bool)
/-- The engine. All layouts are admitted, and each slot fills its bundles from the first. -/
def engine : Engine (profile lever) where
  plus := κ.plus
  E := SeedEngine.Witness.FieldE
  finE := Fintype.ofFinite _
  bit := algebraMap _ _
  prE := first
  ptsE := κ.wide.spotsE.points
  ptsP := (spots κ.wide false).points
  ptsQ := (spots κ.wide true).points
  Sl := Fin 9
  base := 0
  slotsE := κ.wide.spotsE.slots
  slotsP := (spots κ.wide false).slots
  slotsQ := (spots κ.wide true).slots
  K := K
  embE := embE
  embP := algebraMap Rg.short.V _
  embQ := algebraMap Rg.long.V _
  node := node
  Vd c := Fin (kept brief c) → c.V
  cut := cut brief
  Dg := SeedEngine.Witness.Digest
  Mac := Fin 256 → ZMod 2
  most := 2 ^ 16
  deep := 4
  room := room (2 ^ 16)
  Wt := (byPairs design).Wt
  wt := (byPairs design).wt
  wt' := (byPairs design).wt'
  weight := (byPairs design).weight
  left := (byPairs design).left
  right := (byPairs design).right
  admits _ := True
  laid := ⟨⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, trivial⟩⟩
  direct := lever
  blocks _ := blocks
  levels one := if one then 3 else 4
  lay _ _ c _ := lay design c
  tops O _ k := panel 9 O k
  lows O k := panel 9 O k
  bands O D k := panel 9 O #{i ∈ D | i < k}
  releases O i := panel 9 O i
  packs c x := Engine.Packable (profile lever) c x ∧ (c = .long → lever)
  family := covers
  wide := 8
  θ b := basisE (lane b)
  coordE b := (basisE.coord (lane b)).toAddMonoidHom
  pos c D h y := (⟨rank D h y / lanes c, rank_lt c D h y _⟩, rank D h y % lanes c)

theorem engine_spare : (engine κ lever brief).Spare := by
  refine ⟨rfl, (by decide : 2 * 8 + Fintype.card (Fin 9) ≤ 25), (by decide : Fintype.card (Fin 9) ≤ 8 + 1),
    fun B hB => ((mem_covers B).1 hB).1, fun A hA => ?_⟩
  have split := card_inter_add_card_sdiff A (Iio (12 : Fin 25))
  change 25 ≤ #A + 8 at hA
  obtain ⟨O, hO, e, k⟩ : ∃ O ⊆ A, #O = 9 ∧ (O ⊆ Iio (12 : Fin 25) ∨ Disjoint O (Iio (12 : Fin 25))) := by
    rcases (by omega : 9 ≤ #(A ∩ Iio (12 : Fin 25)) ∨ 9 ≤ #(A \ Iio (12 : Fin 25))) with k | k <;>
      obtain ⟨O, hO, e⟩ := exists_subset_card_eq k
    exacts [⟨O, hO.trans inter_subset_left, e, .inl (hO.trans inter_subset_right)⟩,
      ⟨O, hO.trans sdiff_subset, e, .inr (disjoint_of_subset_left hO sdiff_disjoint)⟩]
  exact ⟨O, hO, e, fun j hj => (mem_covers _).2 ⟨by rw [card_insert_of_notMem hj, e], O, subset_insert _ _, e, k⟩⟩
theorem panel_met {O : Finset (Fin 25)} (h : #O = 25) (k : ℕ) : (engine κ lever brief).Panel O (panel 9 O k) :=
  ⟨panel_subset _ _ _, (card_panel (n := 9) (by omega) k).ge⟩
theorem engine_valid : (engine κ lever brief).Valid where
  bits := Shares.Witness.first_bit
  nodes c := (Shares.Witness.exists_node c).choose_spec
  cut := cut_onto brief
  weights _ _ c d h _ := by
    have e (v : c.V) : (engine κ lever brief).emb c ((engine κ lever brief).up c v) = algebraMap c.V (K c) v :=
      RingHom.congr_fun (RingHom.ext_zmod (((engine κ lever brief).emb c).comp _) _) v
    simp only [e]
    exact (byPairs design).sound c d h
  joined := nofun
  folds := nofun
  tops _ _ k _ h _ := ⟨panel_met κ lever brief h k, nofun⟩
  lows O k h := ⟨panel_met κ lever brief h k, fun _ S _ c => by
    cases lever
    · rwa [if_neg fun p => nomatch p.2 rfl] at c
    · rw [if_pos ⟨trivial, fun _ => rfl⟩] at c
      exact .inr (by change 25 < #S + Fintype.card (Fin 9) at c; rw [Fintype.card_fin] at c; omega)⟩
  bands _ _ _ h := panel_met κ lever brief h _
  releases _ _ h := panel_met κ lever brief h _
  packs _ _ h := ⟨engine_spare κ lever brief, h.1⟩
  coords b hb b' hb' v := by
    show basisE.coord (lane b) (basisE (lane b') * algebraMap _ _ v) = _
    rw [mul_comm, ← Algebra.smul_def, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    simp only [lane, Fin.mk.injEq, Nat.mod_eq_of_lt (show b < 8 from hb), Nat.mod_eq_of_lt (show b' < 8 from hb'), eq_comm]
  pos c D h y hy := ⟨(Nat.mod_lt _ (lanes_pos c)).trans_eq (by cases c <;> rfl), fun y' _ e p => rank_inj hy e (by
    have a : rank D h y / lanes c = rank D h y' / lanes c := congrArg (·.1.val) p
    have b : rank D h y % lanes c = rank D h y' % lanes c := congrArg (·.2) p
    rw [← Nat.div_add_mod (rank D h y) (lanes c), a, b, Nat.div_add_mod])⟩
theorem engine_sized : (engine κ lever brief).Sized where
  two := (card_K .two).ge
  short := card_K .short
  long := card_K .long
  digest := by change Fintype.card (Fin 512 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  mac := by change Fintype.card (Fin 256 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  most := le_rfl
theorem card_kept (c : Rg) : Fintype.card ((engine κ lever brief).Vd c) = c.size ^ kept brief c := by
  change Fintype.card (Fin (kept brief c) → ZMod c.size) = _
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
/-- **The engine fits** each corrupt set within a set of eight, with whole and with short verdicts. -/
theorem engine_fits : (engine κ lever brief).Fits κ.C (Engine.least brief) :=
  ⟨profile_valid lever, engine_valid .., κ.within, by cases brief <;> norm_num [Engine.least], fun c => by
    rw [card_kept]
    cases brief <;> cases c <;> norm_num [Engine.least, kept]⟩
end ExactSeeds.SlotBatch.Witness.Join
