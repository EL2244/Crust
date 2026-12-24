import ExactSeeds.Prep.Witness.Room
import ExactSeeds.Specified.Witness.Without
import ExactSeeds.Specified.Witness.Coins
/-! # A batch that uses no value modulo 1021 leaves out this ring -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Classical Finset Function Batch Prep Prep.Design Prep.Witness
open SeedEngine (Setting)
open scoped BigOperators

variable {N : ℕ} {D : Design N}
/-- The program of an order with another way to read coins. -/
theorem program_reread (K : Codes D.setting) (y : D.Order) : program { y with frame := K.reread y.frame } = K.reread (program y) := rfl
/-- The same, without the ring of a modulus. -/
theorem program_without (K : Codes D.setting) (y : D.Order) (m) : program { y with frame := without (K.reread y.frame) m } =
    { without (program y) m with coins := K.coins, expand := K.expand } := rfl

variable (R : Room D) {y : D.Order} (two : D.large ≠ D.small) (none : ∀ s, D.mod s = D.small → D.count y.r s = 0)
include two none in
/-- **The order keeps the rules without the ring of the small modulus,** if it has no line modulo 1021. -/
theorem framed_without {X : D.setting.Profile} (h : (program (R.framed y)).Shape X) (used : X.used = univ) (pos : 0 < D.base.top)
    (rows : 384 * D.n + Fintype.card D.base.H * SeedEngine.parts D.base.deep + ∑ x, (D.prods y.r x).length < 8 ^ D.base.top) :
    (without (program (R.framed y)) D.small).Shape X := by
  have unused (c : Col D.n D.ι) (e : D.mod c.1 = D.small) : ¬ D.Used y.r c := fun u => by
    rw [Design.Used, none _ e] at u
    exact Nat.not_lt_zero _ u
  refine shape_without h used rfl (fun c => c.elim) (fun p c => ?_) (fun j _ l hl ι e k => if_neg fun a => ?_) ?_
    fun c _ o W v s => (if_pos (show (program (R.framed y)).Folds c from fun e => pos.ne' (List.replicate_eq_nil_iff _ |>.1 e))).mpr
      fun i hi => ?_
  · have small : p.ring ≠ .small := by
      rintro e
      cases p <;> try cases e
      rename_i u l i
      have : role (R.framed y) (.power u l i) = .idle := if_neg fun k => by
        have := none (.digit u) rfl
        exact Nat.not_lt_zero _ (k.1.trans_eq this)
      obtain ⟨_, _, c⟩ | ⟨_, _, _, c⟩ := c <;> exact nomatch this.symm.trans c
    change ∃ c, _ ∧ (Room.ways R p.ring c).isSome
    generalize p.ring = s at small
    cases s
    exacts [⟨.two, nofun, rfl⟩, ⟨.odd D.large, fun e => two (SeedEngine.Ring3.odd.inj e), congrArg Option.isSome (dif_pos rfl)⟩,
      absurd rfl small]
  · have m := ι.2.2.trans k
    rw [a] at m
    rcases l with c | x
    · exact unused c m (by by_contra u; simpa [owner, Room.framed, u] using (mem_filter.1 hl).2)
    · exact two m
  · rintro ⟨_, c | l, rfl⟩ k o w e
    · have : (program (R.framed y)).side ⟨_, .inl c, rfl⟩ = .public' D.base.base 0 := if_neg (unused c k)
      rw [this]
      exact SeedEngine.Proof.Plain.wire_public ..
    · exact absurd k two
  · have le := entries_le_sum (without (program (R.framed y)) D.small) c o W v s (Room.rowProducts y) fun l => by
      cases l with
      | place p => exact (place_without c o W v p).1.trans (Room.row_le R y c o W v _)
      | claim a => exact a.elim
      | coin b => cases c <;> exact Nat.zero_le _
      | leaves j => cases c <;> exact Nat.zero_le _
      | layer j i =>
        cases c
        · simp only [Setting.Program.row, Setting.Program.linkRow]
          split_ifs
          exacts [le_rfl, Nat.zero_le _]
        all_goals exact Nat.zero_le _
    rw [show (without (program (R.framed y)) D.small).lines = univ.toList from rfl, sum_map_toList] at le
    refine ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    exact (((hi.trans le).trans (Room.sum_rowProducts y)).trans_lt rows).trans_eq (List.prod_replicate ..).symm
theorem without_separates (m) : (without (program (R.framed y)) m).Separates :=
  SeedEngine.Proof.Plain.pairsSeparate _ _ (fun _ _ _ _ _ h => (Room.pairing R).injective (congrArg Prod.fst h)) fun _ _ _ => isUnit_one
end ExactSeeds.Joined.Specified.Witness
