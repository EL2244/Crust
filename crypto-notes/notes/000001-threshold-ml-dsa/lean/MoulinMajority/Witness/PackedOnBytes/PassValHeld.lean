import MoulinMajority.Witness.Packed.True
import MoulinMajority.Witness.PackedOnBytes.Close
import MoulinMajority.Witness.PackedOnBytes.PassValCausal
import MoulinMajority.Witness.PackedOnBytes.PassValTrue
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at')
open MoulinMajority.Packed.Call (replyOf)

variable {key : KeyInfo} {T : Table Tri} {ν : Sit → Bytes} {f : Sit → ℕ} {rid : Dig}
attribute [local irreducible] stage

theorem gotAll_at {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 10) (given : Bool → Sit → Vals) (j : Sit) (d : Bool) (j' : Sit) :
    gotAll (tP key) (at' (tP key) n) given j d j' = MoulinMajority.placed (tP key) j (n + 1) (hubPiece (tP key) j (n + 1) given) d := by
  interval_cases n <;> rfl

theorem lane_handed (L : Lane key T) {m : ℕ} (hm : m + 1 ≤ 17) (j : Sit) (b : Bool) {e : ℕ}
    (he : e < gives (tP key) b (m + 1)) :
    (oF key T j).received b j (place (tP key) b (m + 1) + e) = due (tP key) (γL key T) (oF key T) (m + 1) b j e := by
  have hk := L.ok.packed
  have h2 : 2 ≤ m + 1 := by
    by_contra c
    obtain rfl : m = 0 := by omega
    simp [gives] at he
  show ((Wit.build (tP key) (rA (tP key)) T (dithP (tP key)) 17).2 j).received b j _ = _
  have ds := Wit.due_stage L.ok causal h2 hm (by simpa using L.goes m (by omega)) b j
  rw [Nat.add_sub_cancel] at ds
  rw [Wit.build_handed _ _ _ hk hm b j (by rw [place_succ (tP key) b (m + 1)]; omega), Wit.build_due _ _ _ hk b j he, ← ds]
  rfl

variable (g : Oracles)
theorem held_eq (L : Lane key T) (n : ℕ) (hn : n ≤ 17) (j : Sit) (b : Bool) (hj : j ∈ holders (tP key) b) (x : ℕ)
    (hx : x < place (tP key) b (n + 1)) :
    ((scriptOf key T ν f rid g).held j n b j x).1 = ((oF key T j).received b j x).1 ∧
    (b = true → x < (count (tP key) true).2 → ((scriptOf key T ν f rid g).held j n b j x).2 = ((oF key T j).received b j x).2) := by
  induction n generalizing x with
  | zero => simp [place, gives] at hx
  | succ n ih =>
    have hk := L.ok.packed
    show (((tP key).receives n ((scriptOf key T ν f rid g).held j n) ((scriptOf key T ν f rid g).mine n j).received) b j x).1 = _ ∧
      (b = true → x < (count (tP key) true).2 →
        (((tP key).receives n ((scriptOf key T ν f rid g).held j n) ((scriptOf key T ν f rid g).mine n j).received) b j x).2 = _)
    unfold Task.receives
    rw [if_neg hk]
    dsimp only
    have hps := place_succ (tP key) b (n + 1)
    split_ifs with hin
    · obtain ⟨h1, h2⟩ := hin
      have hlt : x - place (tP key) b (n + 1) < gives (tP key) b (n + 1) := by omega
      have hx' : x = place (tP key) b (n + 1) + (x - place (tP key) b (n + 1)) := by omega
      generalize x - place (tP key) b (n + 1) = e at hlt hx' ⊢
      have lo : 1 ≤ n := by
        by_contra c
        obtain rfl : n = 0 := by omega
        simp [gives] at hlt
      have hi : n + 1 ≤ 10 := by
        by_contra c; rw [gives_late (by omega)] at hlt; omega
      have hm : ((scriptOf key T ν f rid g).mine n j).received b j e =
          MoulinMajority.placed (tP key) j (n + 1) (hubPiece (tP key) j (n + 1) (due (tP key) (γL key T) (oF key T) (n + 1))) b e := by
        show gotAll (tP key) (at' (tP key) n) ((scriptOf key T ν f rid g).given n) j b j e = _
        rw [gotAll_at lo (by omega)]
        show MoulinMajority.placed (tP key) j (n + 1) (hubPiece (tP key) j (n + 1) (due (tP key) (γS key T ν f rid) (oF key T) (n + 1))) b e = _
        rw [dueS L hi]
      have off (q : Bool) (c : ℕ) (lt : e < c) (u : e ∉ MoulinMajority.gotAt (tP key) j (n + 1) (b, q, c)) :
          due (tP key) (γL key T) (oF key T) (n + 1) b j e = 0 :=
        ByteBlame.Road.Empty.gives_off L.ok _ _ hj q lt (fun h2 i _ => ⟨oF key T i, by rw [h2]; rfl⟩) u
      rw [hm, PkWit.placed, hx', lane_handed L (by omega) j b hlt]
      refine ⟨?_, fun hb hxc => ?_⟩
      · dsimp only
        split_ifs with u
        · rfl
        · rw [off false _ hlt u]; rfl
      · subst hb
        have c3 := (sizes Tri (tP key) L.ok).counts.2.2.1
        have p3 := place_three (t := tP key) (b := true)
        have h2 : n + 1 = 2 := by
          by_contra c
          have := place_le_of (t := tP key) (b := true) (show 3 ≤ n + 1 by omega)
          omega
        dsimp only
        rw [if_pos h2]
        split_ifs with u
        · rfl
        · rw [off true _ (by rw [h2, place_two] at hx'; omega) (fun m => u ⟨rfl, m⟩)]; rfl
    · have e2 : place (tP key) b (n + 1 + 1) = place (tP key) b (n + 2) := rfl
      exact ih (by omega) x (by rw [e2] at hx; by_contra c; exact hin ⟨by omega, hx⟩)

theorem keys_eq (hT : ∀ j, T j j = 0) {n : ℕ} (hn : 1 ≤ n) (j : Sit) :
    ((scriptOf key T ν f rid g).own n j).streams = (oF key T j).streams := by
  rw [oF, Wit.oOf, Wit.build_keys]
  funext i
  simp only [PkScript.own, Wit.own₀, Wit.honestT, show Tri.corrupt = ∅ from rfl, Finset.notMem_empty, or_self, if_false]
  by_cases e : i = j
  · subst e; simp [hT]; rfl
  · simp only [hn, true_and]; rw [if_pos e]; rfl
theorem poly_keys {o o' : PartyState Tri} (h : o.streams = o'.streams) (i : Sit) (b : Bool) : Packed.poly (tP key) i o b = Packed.poly (tP key) i o' b := by
  unfold Packed.poly; rw [h]
theorem cut_congr_at {m : ℕ × ℕ} {v w : Vals} {x : ℕ} (h1 : x < m.1 → (v x).1 = (w x).1) (h2 : x < m.2 → (v x).2 = (w x).2) :
    cut m v x = cut m w x := by
  simp only [cut]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with c
  exacts [h1 c, rfl, h2 c, rfl]
theorem points_eq (L : Lane key T) (hT : ∀ j, T j j = 0) {n : ℕ} (lo : 1 ≤ n) (hn : n ≤ 17) (j : Sit) (b : Bool) {x : ℕ}
    (hx : x < place (tP key) b (n + 1)) :
    Packed.points (tP key) j ((scriptOf key T ν f rid g).own n j) b x = Packed.points (tP key) j (oF key T j) b x := by
  have hk := keys_eq g (key := key) (T := T) (ν := ν) (f := f) (rid := rid) hT lo j
  unfold Packed.points
  split_ifs with hs
  · rw [poly_keys hk, hk]
    have H := held_eq g (key := key) (T := T) (ν := ν) (f := f) (rid := rid) L n hn j b hs x hx
    refine cut_congr_at (fun _ => ?_) (fun c => ?_)
    · simp only [Pi.add_apply, Prod.fst_add]
      exact congrArg (· + _) H.1
    · simp only [Pi.add_apply, Prod.snd_add]
      cases b
      · simp [count] at c
      · exact congrArg (· + _) (H.2 rfl c)
  · rfl
theorem body_eq (L : Lane key T) (hT : ∀ j, T j j = 0) {n : ℕ} (hn : n ≤ 17)
    (hg : Goes (tP key) (replyOf (stage key T ν f rid n)) n) (j : Sit) :
    (sentAt (tP key) (replyOf (stage key T ν f rid n)) j (n + 1)).body ((scriptOf key T ν f rid g).own n j) =
      (scriptOf key T ν f rid g).B n j := by
  show _ = (sentAt (tP key) (replyOf (stage key T ν f rid n)) j (n + 1)).body (oF key T j)
  rcases Nat.eq_zero_or_pos n with rfl | lo
  · rw [sentAt_one le_rfl]
  refine causal_pts L.ok _ j (n + 1) _ _ (by simpa using hg) (keys_eq g hT lo j) (fun h3 => ?_)
    fun b x hx => points_eq g L hT lo hn j b hx
  show (if 2 ≤ n then dithP (tP key) j else 0) = ((Wit.build (tP key) (rA (tP key)) T (dithP (tP key)) 17).2 j).dither
  rw [if_pos (by omega), Wit.build_dith]
end MoulinMajority.ByteMove.PkWit.Pass.Val
