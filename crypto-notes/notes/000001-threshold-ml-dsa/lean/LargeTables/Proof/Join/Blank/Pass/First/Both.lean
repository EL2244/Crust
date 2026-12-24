import LargeTables.Proof.Join.Blank.Pass.First.Slots
import LargeTables.Proof.Join.Blank.Pass.First.Rows

/-! # The two first batches, on moved draws -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (gram)
open MoulinCores (sideSquares)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {X : F.Rules}

theorem both (ok : Setup F X C C') {L : F.Layout} (key : KeyOnly.Key) {μ b : Sums} {a a' : p.Party → F.setting.Priv}
    (h : ∀ j ∉ C', Masked C' key.2 j μ b (a j) (a' j)) {giv giv' piece shift} {f f' : F.setting.Func} {g y}
    (hs : (F.firstBatch.program L).Within shift) (hp : piece ∈ (F.firstBatch.program L).pieces.support)
    (hp' : (piece.1, moveBits (tested key.2) shift.2 piece.2) ∈ (F.firstBatch.program L).pieces.support)
    (e : f.made g = some ((F.firstBatch.program L).outs C' ((F.firstBatch.program L).last ((F.firstBatch.program L).start C' giv a piece shift)) y))
    (e' : f'.made g = some ((F.firstBatch.program L).outs C' ((F.firstBatch.program L).last ((F.firstBatch.program L).start C' giv' a'
      (piece.1, moveBits (tested key.2) shift.2 piece.2) shift)) y)) :
    Firsts key.2 (setKey C' key f g) (blanked C' f' g key.1.1) g ∧ Rows μ b (setKey C' key f g) (blanked C' f' g key.1.1) g := by
  have sane : (F.firstBatch.program L).Sane := sane_sketch ok.frame (o := .first) rfl L
  have w := begins_start sane C' giv a hp hs
  have w' := begins_start sane C' giv' a' hp' hs
  generalize hw : (F.firstBatch.program L).start C' giv a piece shift = v at e w
  generalize hw' : (F.firstBatch.program L).start C' giv' a' (piece.1, moveBits (tested key.2) shift.2 piece.2) shift = v' at e' w'
  have t₂ : v'.2 = turned (tested key.2) v.2 := by rw [← hw, ← hw']; exact sub_add_cancel _ _
  have same (t k) : v'.1 .bit (.keyIn t k) = v.1 .bit (.keyIn t k) := by rw [← hw, ← hw']; rfl
  have sameM : v'.1 .long .masks = v.1 .long .masks := by rw [← hw, ← hw']; rfl
  have src {ρ x} {u : F.setting.Vals} {feed} (r : (F.firstBatch.program L).role ρ x = .chosen feed) : ((F.firstBatch.program L).last u).1 ρ x = u.1 ρ x :=
    last_source (fun _ => by rw [r]; nofun) fun _ _ _ => by rw [r]; nofun
  have pk (t) : slotsAt f' g .long (.packed t) = slotsAt f g .long (.packed t) := funext fun z => by
    rw [slots_laned ok e ⟨_, rfl, rfl⟩ rfl (.inl rfl), slots_laned ok e' ⟨_, rfl, rfl⟩ rfl (.inl rfl), first_packed ok.frame w, first_packed ok.frame w']
    simp only [drawnAt, bitAt, same]
  have N : F.long.N = 2 ^ 64 := ok.frame.messages.sizes.2
  have num (i) : (numberAt v'.2 (F.maskAt i) : ℤ) = (numberAt v.2 (F.maskAt i) + tested key.2 i) % 2 ^ 64 := by rw [t₂, numberAt_mask]
  have cast (i) : ((numberAt v'.2 (F.maskAt i) : ℕ) : F.long.A) = (numberAt v.2 (F.maskAt i) : ℕ) + (tested key.2 i : F.long.A) := by
    have c : ((2 ^ 64 : ℤ) : F.long.A) = 0 := by
      have := ZMod.natCast_self F.long.N
      rw [← Int.cast_natCast] at this
      rwa [show (2 ^ 64 : ℤ) = (F.long.N : ℕ) by rw [N]; norm_num]
    rw [← Int.cast_natCast, num, Int.emod_def]
    rw [Int.cast_sub, Int.cast_mul, c, zero_mul, sub_zero, Int.cast_add, Int.cast_natCast]
  have blankSum (new) (h₁ : new .long .masks = none) (h₂ : new .long (.gram 0) = some 0) (h₃ : new .long .squares = some 0) :
      summed (reset new ((F.firstBatch.program L).last v')) = masksOf (fun i => (numberAt v'.2 (F.maskAt i) : ℕ)) (v.1 .long .masks) := by
    simp only [summed, reset, h₁, h₂, h₃, Option.getD_none, Option.getD_some, Pi.zero_apply, mul_zero, add_zero, first_masks ok.frame w', Pi.single_eq_same, sameM]
    rfl
  refine firsts_of ok (t := v.2) (t' := v'.2) ((update_self g _ _).trans (congrArg some (refill_outs ok.sets.2 e _)))
    ((update_self g _ _).trans (congrArg some (refill_outs ok.sets.2 e' _))) (fun t => ?_) ?_ (fun _ => rfl) (fun t l z => ?_)
    (fun k z => congrFun (first_maskBit ok.frame w k) z) (fun k z => congrFun (first_maskBit ok.frame w' k) z) (fun i => ?_) num (fun _ _ => ⟨rfl, rfl⟩) fun k z => ?_
  · have r : v'.1 .long (.r t) = v.1 .long (.r t) + fun z => F.long.inn fun l => (lifted key.2 (t, z, F.downL.lane l) : ℤ) := by
      rw [← hw, ← hw']
      exact (congrArg (· + shift.1 .long (.r t)) (row_long ok h t)).trans (add_right_comm ..)
    funext z
    simp only [reset, Option.getD_none, Option.getD_some, Pi.add_apply, src (ρ := .long) (x := .r t) rfl, r, pk]
    rw [packed_eq]; ring
  · rw [blankSum _ rfl rfl rfl]
    simp only [summed, reset, Option.getD_none, Option.getD_some, first_masks ok.frame w, Pi.single_eq_same, cast]
    exact masks_add (fun i => (numberAt v.2 (F.maskAt i) : ℕ)) _ (tested key.2)
  · have r : v'.1 .res (.r t l) = v.1 .res (.r t l) + fun z => ((lifted key.2 (t, z, l) : ℤ) : F.res.P) := by
      rw [← hw, ← hw']
      exact (congrArg (· + shift.1 .res (.r t l)) (row_res ok h t l)).trans (add_right_comm ..)
    simp only [reset, Option.getD_none, src (ρ := .res) (x := .r t l) rfl, r, Pi.add_apply, map_add, map_intCast]
  · rw [blankSum _ rfl rfl rfl, out_masksOf, ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [N]; exact MoulinCores.Circuits.number_lt _
  · have r : v'.1 .long (.m k) = v.1 .long (.m k) + fun _ => ((b k : F.long.P) - μ k) := by
      rw [← hw, ← hw']
      exact (congrArg (· + shift.1 .long (.m k)) (sum_long ok h k)).trans (add_right_comm ..)
    have r' : v'.1 .res (.m k) = v.1 .res (.m k) + fun _ => ((b k : F.res.P) - μ k) := by
      rw [← hw, ← hw']
      exact (congrArg (· + shift.1 .res (.m k)) (sum_res ok h k)).trans (add_right_comm ..)
    simp only [reset, Option.getD_none, src (ρ := .long) (x := .m k) rfl, src (ρ := .res) (x := .m k) rfl, r, r', Pi.add_apply, map_add, map_sub, map_natCast]
    constructor <;> ring

end LargeTables.Run.Blank
