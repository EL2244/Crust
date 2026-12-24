import Refine.OgiveGame.Proof.Game.Keep
import Refine.OgiveGame.Proof.Bytes.Sets
/-! # The pool that a party of three keeps is the model's -/
noncomputable section
namespace Refine.Ogive.Play.Three
open Classical Finset Function Common Common.Hop
open _root_.Ogive (Hash)
open _root_.Ogive.Three (Seats Named Sized)
variable {Y : Setup}

theorem piece_single (s : Y.Party → Pair) (v : Y.Party) : ∑ u ∈ univ.filter fun u : Y.Party => single (u.val + 1) = single (v.val + 1), s u = s v := by
  rw [show (univ.filter fun u : Y.Party => single (u.val + 1) = single (v.val + 1)) = {v} from ?_, sum_singleton]
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_singleton, single_inj (Nat.le_add_left 1 _) (Nat.le_add_left 1 _), Nat.add_right_cancel_iff, Fin.ext_iff]
theorem triple_eq (fit : Y.Fit) (a t) (s : Y.Party → Pair) (i : Y.Party) (S : Seats Y.Γ) (e : Fin 3) :
    (keepers a t s i).s.triple (seats S) (S (e + 2) + 1) = Ogive.Three.triple s S e := by
  show 3 • (∑ u ∈ _, s u) + (((List.range' 1 Y.N).filter _).map fun m => ∑ u ∈ univ.filter fun u : Y.Party => single (u.val + 1) = single m, s u).sum = _
  rw [piece_single, Ogive.Three.triple, show List.range' 1 Y.N = (List.finRange Y.N).map (·.val + 1) from
    List.ext_getElem (by simp) fun n _ _ => by simp [Nat.add_comm], List.filter_map, List.map_map]
  congr 1
  rw [show ((fun m => ∑ u ∈ univ.filter fun u : Y.Party => single (u.val + 1) = single m, s u) ∘ fun v : Fin Y.N => v.val + 1) = s from
    funext (piece_single s), ← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
  refine sum_congr (by ext v; simp [has_seats_party fit]) fun _ _ => rfl
theorem link_eq {W : World Y} (a t s) {i l : Y.Party} (h : i ≠ l) (pid : Hash) {G : Finset Y.Party} (e : G = {i, l}) :
    (keepers a t s i).s.link (W.K.φ W.g 0) (l + 1) (bits pid) = link (W.g (.inr (.inr (.pool G pid)))) pid G := by
  have := (W.K.reads W.g 0 W.drawn).2 (.pool G pid) i l h e
  rw [link, ← this, e, setOf_pair W.fit.small]; rfl
/-- The pool of Keep. -/
theorem pooled_is (W : World Y) {S : Seats Y.Γ} {J J' : ℕ} (z : Sized S J J') (pid toss : Hash) (named : Named Y.Γ) (p : Fin 3) :
    let s := (keepers W.a W.t W.s (S p)).s; let φ := W.K.φ W.g 0
    PoolIs W (S p) (pooled pid toss S p J [s.link φ (S (p + 1) + 1) (bits pid), s.link φ (S (p + 2) + 1) (bits pid)]
      [s.triple (seats S) (S (p + 2) + 1), s.triple (seats S) (S (p + 1) + 1)] (s.common φ (bits pid) (seats S))
      (upTo J' (kit W.g pid S named p))) pid ⟨S, p, toss, J, 0, J', 0, named⟩ := by
  intro s φ
  have inj := seated_injective z.1
  have one : ∀ p : Fin 3, p ≠ p + 1 ∧ p ≠ p + 2 ∧ p + 2 + 1 = p ∧ p + 2 + 2 = p + 1 := by decide
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨z.1, rfl, places_seats W.fit z.1, rfl, rfl⟩, ⟨rfl, rfl, Nat.zero_le _, z.2.2.2.2.1.trans z.2.2.2.2.2⟩, ?_, ?_,
    (W.K.reads W.g 0 W.drawn).2 (.common (univ.image S) pid), upTo_length .., z.2.2.2.2.2, rfl, fun m _ c => upTo_get _ c, rfl⟩
  · exact congrArg₂ (fun x y => [x, y]) (link_eq _ _ _ (inj.ne (one p).1) pid (group_three S p))
      (link_eq _ _ _ (inj.ne (one p).2.1) pid ((group_three S (p + 2)).trans (by rw [(one p).2.2.1, pair_comm])))
  · exact congrArg₂ (fun x y => [x, y]) (triple_eq W.fit _ _ _ _ S p) ((one p).2.2.2 ▸ triple_eq W.fit _ _ _ _ S (p + 2))
end Refine.Ogive.Play.Three
