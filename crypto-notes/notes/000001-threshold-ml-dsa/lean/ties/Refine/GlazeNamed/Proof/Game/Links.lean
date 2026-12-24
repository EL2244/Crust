import Refine.GlazeNamed.Proof.Game.Rounds
/-! # Lemmas for Pool2 to Pool6: lists and pads -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

theorem thirds_flatten {S : Finset (Party G.ρ)} {all : List Bytes} (n : all.length = 3 * S.card) (f : Party G.ρ → Bytes)
    (h : ∀ l j, At S l j → all[3 * l + 0]! ++ all[3 * l + 1]! ++ all[3 * l + 2]! = f j) : all.flatten = (across S f).flatten := by
  rw [← range_across h]
  have all' : ∀ m ≤ S.card, (all.take (3 * m)).flatten =
      ((List.range m).map fun l => all[3 * l + 0]! ++ all[3 * l + 1]! ++ all[3 * l + 2]!).flatten := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ← ih (by omega), Nat.mul_succ, List.take_add,
        List.drop_eq_getElem_cons (i := 3 * m) (by omega), List.drop_eq_getElem_cons (i := 3 * m + 1) (by omega),
        List.drop_eq_getElem_cons (i := 3 * m + 1 + 1) (by omega), List.take_succ_cons, List.take_succ_cons, List.take_succ_cons]
      simp [show 3 * m < all.length by omega, show 3 * m + 1 < all.length by omega, show 3 * m + 2 < all.length by omega]
  rw [← all' _ le_rfl, List.take_of_length_le n.le]
theorem putFours_length (x : List Four) : (putFours x).length = 24 * x.length := by
  unfold putFours
  induction x with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, putF_length]; simp; omega

theorem checkPad_each {H' : Hash} {pairs : List Bytes} {me : ℕ} {pool view : Bytes} : ∀ {set : List ℕ} {a pad : F3},
    set.foldlM (fun pad other => if other = me then some pad else
      (pairPad H' pairs[other]! pool view me other).map fun x => if me < other then pad + x else pad - x) a = some pad →
    ∀ j ∈ set, j ≠ me → ∃ x, pairPad H' pairs[j]! pool view me j = some x
  | [], _, _, _ => by simp
  | j :: set, a, pad, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    intro l hl n
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [if_neg n] at h1
      obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨x, hx⟩
    · exact checkPad_each h2 l hl n

end Refine.Glaze.Play
