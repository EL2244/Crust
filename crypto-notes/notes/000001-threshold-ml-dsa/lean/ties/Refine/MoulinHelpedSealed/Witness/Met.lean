import Refine.MoulinHelpedSealed.Witness.Zero
import MoulinHelped.Proof.ByteEncode
/-! # The premises can be met -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Common.Hop MoulinHelped.Witness MoulinHelped.Linking.Mch
open MoulinHelped.Fast.Witness (sizeD)
open MoulinHelped.Sessions (mine share)
set_option exponentiation.threshold 2100

theorem after_some {β γ : Type} {r : Result β} {f : β → Option γ} {w} (h : after r f = some w) : ∃ x, f x = some w := by
  unfold after at h; split at h
  exacts [⟨_, h⟩, nomatch h]
/-- A process that a first call puts on an empty machine holds a batch. -/
theorem opens_batch {N : Setting G V} {X i store p task period seed w s} (h : opens N X i store {} p task period seed = some w) (hs : w.2.procs p = some s) :
    ∃ x, s.stands = .batch x := by
  unfold opens at h
  dsimp only at h
  split at h
  swap; · cases h; cases hs
  obtain ⟨_ | x, h⟩ := after_some h
  · cases h
  obtain ⟨y, h⟩ := after_some h
  obtain ⟨⟨z, m⟩ | a, h⟩ := after_some h
  · dsimp only at h; split at h
    · cases h
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [update_self, Option.some.injEq] at hs
    exact ⟨z, hs ▸ rfl⟩
  · cases h; cases hs
theorem met_of (online : OnlinePart) (batch : BatchPart) : Met := fun wide => by
  obtain ⟨N, key, kept, suits, fits, h0, nm, -, home, drawn, sole, held, prot, -⟩ := zero wide
  let X : Refine.Helped.Tables := ⟨fun f => ofBytes f 0, Chain.table, Refine.Helped.Witness.scheme, 0, fun _ => Classical.arbitrary _, 0, 0⟩
  let o := table (G := big) X
  replace drawn := drawn o fun _ => rfl
  have mk : key ∈ kept.map (·.2.1) := let ⟨v, u⟩ := held ⟨1, by decide⟩ (by decide); List.mem_map.2 ⟨_, u, rfl⟩
  have admits (j) (hj : j ∈ big.members 0 \ big.corrupt) : Admits j (mine kept j) (.batch (big.members 0) key sizeD) := by
    obtain ⟨v, u⟩ := held j (mem_sdiff.1 hj).2
    refine ⟨big_tb_ok key home, rfl, (mem_sdiff.1 hj).1, ?_⟩
    simp only [share, State.share, Task.parties, (mem_sdiff.1 hj).1, if_true, Option.isSome_map]
    exact List.find?_isSome.2 ⟨(j, key, v), List.mem_map.2 ⟨_, u, if_pos rfl⟩, by simp⟩
  refine ⟨big, N, X, 1024, 1024, 3, suits, Refine.Helped.Witness.sized, fits, _, drawn, key, mk, prot true, by rw [h0]; decide, by rw [h0]; rfl,
    by rw [h0, big_on0, univ_inter]; rfl, ?_⟩
  let zero : Bytes := List.ofFn (0 : Dig)
  let parts : List Bytes := [text "moulin-h-1", [2], [4], zero, [3, 1, 2, 3], zero, [2, 1, 2], zero, text "sealed"]
  have named : N.task (kept.map (·.2.1)) parts = some (.batch (big.members 0) key sizeD) := by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mk, decide_eq_true (nm key)⟩ : ((kept.map (·.2.1)).find? (N.name · = zero)).isSome)
    cases sole k (List.mem_of_find?_eq_some e)
    have S : ((big.members 0).filter fun i => ([3, 1, 2, 3] : Bytes).tail.contains (.ofNat 256 (big.point i))) = big.members 0 := by
      rw [big_on0]; decide
    have U : (List.map (·.val) ([2, 1, 2] : Bytes).tail).toFinset = {1, 2} := by decide
    simp only [Setting.task, parts, e, h0, S, U, Option.bind_some]
    rw [if_pos ⟨trivial, by rw [big_on0, show (univ : Finset (Party big)).sort (· ≤ ·) = List.finRange 3 from Fin.sort_univ 3]; decide +kernel,
      by rw [show (({1, 2} : Finset ℕ).sort (· ≤ ·)) = [1, 2] by simp [Finset.sort_insert]]; decide +kernel⟩]
    rfl
  have short : (encode parts).length < 2 ^ 10 := by decide +kernel
  have dec : decodeParts (encode parts) = some parts := Byte.decode_encode _ (lt_of_lt_of_le short (by norm_num))
  rw [h0]
  refine ⟨encode parts, sizeD, ⟨⟨1, by decide⟩, by rw [big_on0]; simp only [Task.signers]; decide⟩,
    ⟨⟨2, by decide⟩, by rw [big_on0]; simp only [Task.signers, show Task.holders (.batch univ key sizeD : MoulinHelped.Task big) = univ from rfl]; decide⟩, fun j hj => ?_⟩
  let F : Fixed big Unit := ⟨N, X, fun x => x.law.support_nonempty.some, j, (mine kept j, fun _ => 0, 0)⟩
  have good := setup_good (N := N) _ _ (fixed_setup (N := N) o ▸ drawn) j
  have hF : F.Good := ⟨suits, Refine.Helped.Witness.sized, good.2.1, good.2.2⟩
  obtain ⟨R, hR, -⟩ := online _ _ F hF
  obtain ⟨B, hO, -⟩ := batch _ _ F hF R hR
  have pub : F.store.1.map (·.2.1) = kept.map (·.2.1) := by
    simp only [F, mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [Function.comp]; split_ifs <;> rfl
  have ord : Hop.eval F.octet (F.N.order (F.store.1.map (·.2.1)) (.open 0 (encode parts) 0 0)) =
      .start 0 (.batch (big.members 0) key sizeD) (2 ^ 65, 0) parts := by
    rw [pub]
    simp only [F, Setting.order, dec, Option.bind_some, named, Option.map_some]
    simp only [Hop.eval_bind, Hop.eval_pure]
    rw [if_pos ⟨rfl, rfl⟩, if_pos (show Task.slots _ = 0 from rfl), show ((0 : Fin (2 ^ 64)) : ℕ) + 2 ^ 64 * 2 = 2 ^ 65 by simp]
  obtain ⟨w, e₁, e₂, -, e₃⟩ := hO {} {} 0 (encode parts) 0 0 (short.trans (by norm_num)) ⟨rfl, fun _ => .none⟩
  rw [ord, Desk.step, if_pos ⟨rfl, admits j hj, pub ▸ named⟩] at e₂ e₃
  refine ⟨_, w.2, e₁.trans (congrArg some (Prod.ext e₂ rfl)), ?_⟩
  have at0 := e₃ 0
  simp only [Fixed.runs, Hop.eval_map, update_self] at at0
  generalize hs : w.2.procs 0 = q at at0
  cases at0 with
  | some u =>
    rename_i s
    obtain ⟨x, hx⟩ := opens_batch e₁ hs
    exact ⟨s, x, rfl, u.1, hx⟩
end Refine.MoulinHelpedSealed
