import MoulinHelped.Counted.Witness.Cheaters
import MoulinHelped.Counted.Witness.Proof.LibraryRest
open Cost Shared.Gauss MoulinHelped.Approvals MoulinHelped.Counted.Witness
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinHelped.Counted.Cheaters.Witness
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped Cost.Val
open Cost.Data (code)
open MoulinHelped.OnBytes (Aim Question)
open MoulinHelped.Approvals (Report)
open MoulinHelped.Counted.Witness (Inj trioKit trio_on trio_hyps sampler tag)
variable {G : Setup}

theorem figure : Figure := by
  refine ⟨_, trioKit (2 ^ 64) (2 ^ 23) (2 ^ 64) 0 (2 ^ 60) {0} (2 ^ 39), sampler, rfl, rfl, rfl, rfl, rfl,
    by rw [trio_on, univ_inter]; rfl, rfl, ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, (card_le_univ _).trans ?_,
      ByteMove.Wit.plain_fail.trans_le (by positivity), ByteMove.Wit.plain_clash.trans ?_⟩, ⟨textSearch⟩,
    ⟨({0, 1} : Finset (Fin 3)), by decide, 0, fun e he => ?_⟩, fun _ h => trio_hyps (card_singleton _).le (by omega)⟩
  · rw [Fintype.card_fin]; show 3 ≤ _; norm_num
  · rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; norm_num
  · obtain rfl := List.mem_singleton.1 he
    exact ⟨by decide, by rw [trio_on]; exact subset_univ _⟩
theorem few : Few := by
  rintro G ok l ⟨ρ, h⟩
  have sub : l.foldr (· ∪ ·) ∅ ⊆ G.members ρ := by
    induction l with
    | nil => exact empty_subset _
    | cons e l ih => exact union_subset (h e List.mem_cons_self).2 (ih fun e' he => h e' (List.mem_cons_of_mem _ he))
  refine (card_le_card sub).trans ((card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => ?_) (ok.2 ρ).1.injOn).trans (by simp))
  exact mem_coe.2 (mem_Icc.2 (ok.1 j))

instance : Faithful (Finset (Party G)) := ⟨fun s t e => by
  have := congrArg List.toFinset (code_inj (α := List (Party G)) e)
  rwa [sort_toFinset, sort_toFinset] at this⟩
instance : Faithful KeyInfo := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by
  have := code_inj (α := ℕ × ℕ × ℕ × Key × Vec 6 Fq) e
  simp only [Prod.mk.injEq] at this; simp only [this]⟩
instance : Faithful Report := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by
  have := code_inj (α := Bytes × Bytes × Key × Vec 6 Fq × Bytes) e
  simp only [Prod.mk.injEq] at this; simp only [this]⟩
def rank : OperatorCall G → ℕ | .key .. => 0 | .approve .. => 1 | .vouch .. => 2 | .withdraw .. => 3 | .reshare .. => 4 | .restart _ => 5
theorem code_rank (w : OperatorCall G) : (code w).fst = Val.num (rank w) := by cases w <;> rfl
instance : Faithful (OperatorCall G) := ⟨fun x y e => by
  have r : rank x = rank y := num.inj ((code_rank x).symm.trans ((congrArg Val.fst e).trans (code_rank y)))
  replace e := congrArg Val.snd e
  cases x <;> cases y <;> first | (simp only [rank] at r; omega) | clear r
  · cases code_inj (α := Party G × Bytes) e; rfl
  · cases code_inj (α := Party G × File × Bytes) e; rfl
  · cases code_inj (α := Party G × Report) e; rfl
  · cases code_inj (α := Party G × Bytes) e; rfl
  · cases code_inj (α := Party G × Bool × File × Bytes × Bytes × ℕ) e; rfl
  · cases code_inj (α := Party G) e; rfl⟩
instance : Faithful (CorruptReply G) := ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ e => by
  cases code_inj (α := List (Party G × Bytes) × Finset (Party G) × KeyInfo × Bytes × Bytes × ℕ × Option (List ℕ × Bytes) × Bool × ℕ ×
    Finset (Party G) × Bool × List MoulinMajority.Twin) e
  rfl⟩
instance : Faithful (Question G) := ⟨fun ⟨⟨_, _⟩, _, _, _⟩ ⟨⟨_, _⟩, _, _, _⟩ e => by
  have := code_inj (α := List ℕ × Finset (Party G) × Bytes × (Party G → Bytes) × (Party G → Option Bytes)) e
  simp only [Prod.mk.injEq, List.reverse_inj] at this; simp only [this]⟩
instance : Faithful (Counted.BlockCall G) := ⟨call_inj⟩
theorem apart : Apart := fun _ =>
  ⟨⟨Faithful.inj, fun | .inl u => reply_inj u | .inr (.inl _) => Faithful.inj (α := Option Unit)
                      | .inr (.inr _) => Faithful.inj (α := Option (Question _)), Faithful.inj⟩,
    ⟨Faithful.inj, Faithful.inj⟩, Faithful.inj, Faithful.inj⟩
end MoulinHelped.Counted.Cheaters.Witness
