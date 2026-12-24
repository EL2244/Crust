import Refine.MoulinSealedBound.AdaptiveMoves.Witness.MoreStatement
import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Network
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Signs
import Refine.MoulinSealedBound.Moves.Filed.Runs
/-! # The code makes a key, moves it and signs, across falls -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Net Ready born handed bornParts hashAt Apart Chosen Unfailing Shifted six relaying acting Heard Shows spying)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals curve)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table Task)
open MoulinMajority.Adaptive.Sessions (types)
open Refine.Moulin (Tables)
open Moulin.Proof.Box (Ora Finds)
open MoulinMajority.ByteMove.Hand (Tri zeros)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {X : Tables} {e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x}

section
open MoulinMajority MoulinMajority.Sealed.OnBytes.Moves.Making.Seen
theorem move_short (U n j) (hn : n < 27) : Moves.Short (G := Tri) (moveAt U n j) := by
  by_cases lt : n < 20
  · exact Moves.Filed.batch_short U n j lt
  unfold moveAt
  rw [if_neg (by omega)]
  split_ifs with h
  · trivial
  have ag : 19 ≤ ageAt n ∧ ageAt n < 25 := by unfold ageAt; split_ifs <;> omega
  generalize ageAt n = m at ag
  rw [feedB, if_neg (by omega)]
  split_ifs
  · show List.length _ < _; decide +kernel
  have lt : m - 20 < 5 := by omega
  generalize m - 20 = k at lt
  show (replyW ..).length < _
  have a := formW_short (key := U.key) (U.BW k) (fun _ => []) lt
  have q := Moves.Filed.private_le (t := tB U.key) (FW U.key k) (U.BW k) (fun _ _ => []) j (fun _ _ => Nat.zero_le _) (by
    clear a
    interval_cases k <;> simp [FW, onlineRounds, Field.senders, Field.piece, formW_olds, formW_groups, Form.size, MoulinMajority.width])
  simp only [replyW, List.length_append, show ∀ x, (le 4 x).length = 4 from fun _ => by simp [le]]
  omega
end
theorem short_up {x : Given G} (s : Short x) : Short (G := G) (invFun upBidden (upBidden x)) := by rwa [leftInverse_invFun up_inj]
theorem sent_relaying (F) : ∀ (l : List (Party G × (Command (types G Unit) ⊕ Bid))) (n), (∀ m ∈ l, Short (invFun upBidden m.2)) → Sent (relaying T K F n l) fun _ => True
  | [], _, _ => trivial
  | x :: l, n, h => (sent_falls F n).bind fun _ _ => Sent.bind (P := fun _ => True) ⟨h x (.head _), fun _ _ => trivial⟩ fun _ _ =>
    (sent_relaying F l (n + 1) fun m u => h m (.tail _ u)).map fun _ _ => trivial
theorem Beside.keeps {w : World X.K G} {z : Config (onBytes T X.K G)} (b : Beside T X e w z) {i key v} (h : Keeps (asRead z) i key (· = v)) : (key, v) ∈ (kept (w.bench i)).map (·.2) := by
  obtain ⟨-, y, m, rfl, rfl⟩ := h
  obtain ⟨r, mr, rfl⟩ := List.mem_map.1 (show y ∈ (z.state i).2.named.map (·.2) from m)
  rw [(b.holds i).2.1]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨r, mr, rfl⟩, rfl⟩
theorem signs_holds : SignsAfterMove := fun wide => by
  obtain ⟨o, x, l, key, key', msg, msg', rid, σ, a, a', k, q, f₀, f₁, f₂, f₃, f₄, f₅, run⟩ := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Carry.tested (Q := fun m => Moves.Short (G := Tri) m.2)
    (MoulinMajority.Sealed.OnBytes.Moves.Making.Seen.whole_fits (fun _ => Moves.open_short) (fun t b n j p => Moves.feed_short t b n j p) move_short)
  let X : Tables := ⟨fun f => o (.inr (.inl f)), fun z => o (.inl z), MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Carry.kem, fun _ _ => 0, fun _ => Classical.arbitrary _, fun _ _ => 0, fun _ _ => 0⟩
  let e : (x : Spot six ⊕ More six) → Two Spot.Ans More.Ans x := fun x => o (.inr (.inr x))
  have eo : spared X e = o := funext fun z => by rcases z with z | z | z <;> rfl
  have old := Moves.Filed.suits wide
  have hT : Suits MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Carry.site six X.K := ⟨MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Carry.six_fit, old.laid.dense, old.context, old.sized, old.valid, wide⟩
  refine ⟨_, X, e, x, l, key, key', msg, msg', rid, σ, a, a', k, hT, f₀, f₁, f₂, f₃, f₄, f₅, fun F bears => ?_⟩
  obtain ⟨u, z, mz, hand, bad, mid, bu, ca, n, s₀, s₁, ran, k₀, k₁, ⟨w₂, w₆, said, fin⟩, ex, val, won⟩ := run F bears
  rw [← eo] at mz val won
  have sent : Sent (Prod.fst <$> (relaying MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Carry.site X.K F 0 l).serve (acting _ X.K) fun _ => none) fun _ => True :=
    (Sent.acting (sent_relaying F l 0 fun m v => by obtain ⟨y, s, rfl⟩ := q m v; exact short_up s) _).map fun _ _ => trivial
  obtain ⟨-, w, mw, b⟩ := drives sent (begins hT 0 0 x) mz n
  have spoke {i t r m y} (h : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Logged u z i t r m y) : Heard u i t r m y ∧ (i ∉ w.fallen → Spoke w i t r m y) :=
    let ⟨v, c, d, g, s⟩ := h
    ⟨⟨v, c, d, g⟩, fun up => let ⟨_, _, s⟩ := s fun c => up (b.fallen ▸ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.mem_fallen.2 c); ⟨_, _, v, b.log ▸ s, d, g⟩⟩
  refine ⟨u, w, mw, b.sound, b.log ▸ hand, fun i => (b.bad i).trans (bad i), fun i m c => ?_, b.log ▸ bu, b.log ▸ ca, b.log ▸ s₀, b.log ▸ s₁, b.log ▸ ran, fun i m => b.keeps (k₀ i (b.fallen ▸ m)),
    fun i m => b.keeps (k₁ i (b.fallen ▸ m)), ⟨w₂, w₆, fun i m => ⟨⟨(spoke (said i m).1).1, (spoke (said i m).2).1⟩, fun up => ⟨(spoke (said i m).1).2 up, (spoke (said i m).2).2 up⟩⟩, fin⟩,
    b.log ▸ ex, val, by rw [reads_forged _ w.read (asRead z) b.log b.records]; exact won⟩
  obtain ⟨p, hp, -, live, age⟩ := mid i m c
  have := (b.holds i).2.2.2 2
  rw [show (z.state i).2.procs 2 = some p from hp] at this
  generalize (w.bench i).procs 2 = s at this
  cases this with
  | some v => exact ⟨_, rfl, Prod.ext (v.2.1.trans age) (by_contra fun c => by rw [v.2.2 (by simpa using c)] at live; cases live)⟩
end Refine.MoulinSealedBound.AdaptiveMoves
