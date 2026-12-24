import Rime.Estimates.Repair.Proof.MoveWrapTwoStep
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind asks_via)
variable {G : Setting} {T : Signer G} [M : Caps]
def Low4 : Still.Call T ⊕ Spot G → Prop
  | .inr (.key _) => False
  | .inr (.pad m) => m < M.messages
  | .inr (.wrap _ _ j _ _) => j ≠ 0
  | _ => True
theorem quiet_low4 {y : Still.Call T ⊕ Spot G} (h : Quiet y) : Low4 y := by
  rcases y with x | c
  · trivial
  · cases c <;> trivial
theorem asks_streamOf4 {o : Sent G} (ho : o.m < M.messages) (j : Party G) : Asks Low4 (streamOf 4 o j : Mid T _) := by
  simp only [streamOf, le_refl, true_and, show 3 ≤ 4 by decide, if_true]
  exact asks_ite (fun _ => ⟨ho, fun _ => trivial⟩) fun _ =>
    asks_bind ⟨Nat.add_one_ne_zero _, fun _ => trivial⟩ fun _ => ⟨trivial, fun _ => trivial⟩
theorem asks_give4 {s : Over G} (hs : Small s) {n : ℕ} {h : Home G} {gid : Dig} {i q : Party G} {ek : G.W.kem.EK} {m k : ℕ}
    (hm : Honest q → m < M.messages) : Asks Low4 (give 4 s n h gid i q ek m k : Mid T _) := by
  unfold give
  refine asks_ite (fun _ => asks_bind ⟨trivial, fun _ => trivial⟩ fun c => ?_) fun _ => trivial
  dsimp only
  refine asks_ite (fun h5 => absurd h5.1 (by decide)) fun _ => asks_bind (asks_below _) fun _ => ?_
  exact asks_ite (fun hq => asks_bind (asks_streamOf4 (getD_small hs (hm hq.2)) _) fun _ => trivial)
    fun _ => asks_bind (asks_mono (fun _ => quiet_low4) (plain_quiet ..)) fun _ => trivial
theorem asks_offers4 {s : Over G} (hs : Small s) (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    Asks Low4 (offers 4 s k gid q dk b : Mid T _) := by
  simp only [offers, show 2 ≤ 4 by decide, if_true, show ¬ 5 ≤ 4 by decide, false_and, if_false]
  split
  next o e => exact asks_map _ (asks_streamOf4 (hs.sent o (List.mem_of_find?_eq_some e)) _)
  next => exact asks_map _ (asks_mono (fun _ => quiet_low4) (plain_quiet ..))
theorem asks_act4 (x : Call T) {s : Over G} (hs : Small s) : Asks Low4 (act 4 x s) := by
  cases x with
  | give n q ek =>
    unfold act; dsimp only
    split
    · refine asks_ite (fun _ => ?_) fun hq => asks_give4 hs fun h => (hq h).elim
      split
      · rename_i l y hl _
        have a := addGift_some hl hs.len
        exact asks_give4 (s := { s with gifts := l }) ⟨a.1, hs.sent⟩ fun _ => (idxOf_lt a.2).trans_le a.1
      · trivial
    · trivial
  | take k r q l =>
    unfold act; dsimp only
    refine asks_ite (fun _ => asks_checked_of (fun _ => quiet_low4) fun g s' hg => ?_) fun _ => trivial
    have hs' := hs.of hg
    split
    · refine asks_bind (asks_mono (fun _ => quiet_low4) (asks_pairOf ..)) fun e => ?_
      refine asks_bind (asks_mapM fun b => asks_offers4 (s := { s' with pairs := _, takes := _ }) ⟨hs'.len, hs'.sent⟩ _ _ _ _ b)
        fun _ => asks_bind (asks_below _) fun _ => asks_ite (fun _ => asks_map _ (asks_mono (fun _ => quiet_low4) (asks_cover ..)))
          fun _ => trivial
    · trivial
  | _ => exact asks_mono (fun _ => quiet_low4) (asks_act _ (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) s)
theorem asks_mhost4 (x : Call T) {s : Over G} (hs : Small s) : Asks Low4 (mhost 4 x s) := by
  unfold mhost
  by_cases h : s.lost = true
  · rw [if_pos h]; exact asks_map _ (asks_mono (fun _ => quiet_low4) (asks_refused' x))
  · rw [if_neg h]; exact asks_act4 x hs
end Rime.Estimates.Repair.Moves.Wrap
