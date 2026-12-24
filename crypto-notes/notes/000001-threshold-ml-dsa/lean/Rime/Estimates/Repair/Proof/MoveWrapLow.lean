import Rime.Estimates.Repair.Proof.MoveWrapLevel
import Rime.Estimates.Repair.Proof.MoveWrapSmall
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind asks_via)
variable {G : Setting} {T : Signer G} {β : Type} {lv : ℕ}
theorem asks_mono {c c' : Still.Call T ⊕ Spot G → Prop} (h : ∀ y, c y → c' y) {p : Mid T β} (hp : Asks c p) : Asks c' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨h z hp.1, fun b => ih b (hp.2 b)⟩
theorem asks_checked_of {c : Still.Call T ⊕ Spot G → Prop} (hq : ∀ y, Quiet y → c y) {s : Over G} {r : RecoveryData G} {no : β}
    {f : Dig → Over G → Mid T (β × Over G)} (hf : ∀ g s', Gifted s s' → Asks c (f g s')) : Asks c (checked lv s r no f) := by
  unfold checked
  refine asks_bind ?_ fun o => ?_
  · cases s.params with
    | none => trivial
    | some p => exact asks_mono hq (asks_text _ _)
  · rcases o with _ | g
    · trivial
    · exact asks_ite (fun _ => trivial) fun _ => hf _ _ ⟨rfl, rfl⟩
variable [M : Caps]
def Low3 : Still.Call T ⊕ Spot G → Prop
  | .inr (.key _) | .inr (.pad _) => False
  | .inr (.wrap m ..) => m < M.messages
  | _ => True
theorem quiet_low {y : Still.Call T ⊕ Spot G} (h : Quiet y) : Low3 y := by
  rcases y with x | c
  · trivial
  · cases c <;> trivial
theorem asks_streamOf3 {o : Sent G} (ho : o.m < M.messages) (j : Party G) : Asks Low3 (streamOf 3 o j : Mid T _) := by
  simp only [streamOf, show ¬ 4 ≤ 3 by decide, false_and, if_false, le_refl, if_true]
  exact asks_bind ⟨ho, fun _ => trivial⟩ fun _ => ⟨trivial, fun _ => trivial⟩
theorem getD_small {s : Over G} (hs : Small s) {m k : ℕ} {gid : Dig} {i q : Party G} {ct : G.W.kem.CT} {n : ℕ} (hm : m < M.messages) :
    ((s.sent.find? (·.m = m)).getD ⟨m, k, gid, i, q, ct, n⟩).m < M.messages := by
  rcases e : s.sent.find? (·.m = m) with _ | o
  · simp only [e, Option.getD_none]; exact hm
  · simp only [e, Option.getD_some]; exact hs.sent o (List.mem_of_find?_eq_some e)
theorem asks_give3 {s : Over G} (hs : Small s) {n : ℕ} {h : Home G} {gid : Dig} {i q : Party G} {ek : G.W.kem.EK} {m k : ℕ}
    (hm : Honest q → m < M.messages) : Asks Low3 (give 3 s n h gid i q ek m k : Mid T _) := by
  unfold give
  refine asks_ite (fun _ => asks_bind ⟨trivial, fun _ => trivial⟩ fun c => ?_) fun _ => trivial
  dsimp only
  refine asks_ite (fun h5 => absurd h5.1 (by decide)) fun _ => asks_bind (asks_below _) fun _ => ?_
  exact asks_ite (fun hq => asks_bind (asks_streamOf3 (getD_small hs (hm hq.2)) _) fun _ => trivial)
    fun _ => asks_bind (asks_mono (fun _ => quiet_low) (plain_quiet ..)) fun _ => trivial
theorem asks_offers3 {s : Over G} (hs : Small s) (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    Asks Low3 (offers 3 s k gid q dk b : Mid T _) := by
  simp only [offers, show 2 ≤ 3 by decide, if_true, show ¬ 5 ≤ 3 by decide, false_and, if_false]
  split
  next o e => exact asks_map _ (asks_streamOf3 (hs.sent o (List.mem_of_find?_eq_some e)) _)
  next => exact asks_map _ (asks_mono (fun _ => quiet_low) (plain_quiet ..))
theorem asks_act3 (x : Call T) {s : Over G} (hs : Small s) : Asks Low3 (act 3 x s) := by
  cases x with
  | give n q ek =>
    unfold act; dsimp only
    split
    · refine asks_ite (fun _ => ?_) fun hq => asks_give3 hs fun h => (hq h).elim
      split
      · rename_i l y hl _
        have a := addGift_some hl hs.len
        exact asks_give3 (s := { s with gifts := l }) ⟨a.1, hs.sent⟩ fun _ => (idxOf_lt a.2).trans_le a.1
      · trivial
    · trivial
  | take k r q l =>
    unfold act; dsimp only
    refine asks_ite (fun _ => asks_checked_of (fun _ => quiet_low) fun g s' hg => ?_) fun _ => trivial
    have hs' := hs.of hg
    split
    · refine asks_bind (asks_mono (fun _ => quiet_low) (asks_pairOf ..)) fun e => ?_
      refine asks_bind (asks_mapM fun b => asks_offers3 (s := { s' with pairs := _, takes := _ }) ⟨hs'.len, hs'.sent⟩ _ _ _ _ b)
        fun _ => asks_bind (asks_below _) fun _ => asks_ite (fun _ => asks_map _ (asks_mono (fun _ => quiet_low) (asks_cover ..)))
          fun _ => trivial
    · trivial
  | _ => exact asks_mono (fun _ => quiet_low) (asks_act _ (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) s)
end Rime.Estimates.Repair.Moves
