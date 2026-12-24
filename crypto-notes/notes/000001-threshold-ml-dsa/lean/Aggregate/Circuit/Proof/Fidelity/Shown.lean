import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.ShownFold
import Aggregate.Circuit.Proof.Fidelity.ShownRead
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Inner.Proof.Events.Top
open Aggregate.Iop.MessageClaim

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.InnerGame Aggregate.Iop.Events Aggregate.Iop.FoldGame
open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (System β)} {d : Doms} {D : Compressed.DB (Cell sorts) sorts.Val}

theorem eqN_congr {E : Type} [Field E] {n : ℕ} {x y : ℕ → E} (h : ∀ i < n, x i = y i) (j : ℕ) :
    eqN n x j = eqN n y j :=
  prod_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem mm_of_point {E : Type} [Field E] {MU M Cz ln c : ℕ} {L L' : InnerClaims E} (h1 : ln + 2 ≤ MU)
    (h2 : 18 ≤ M) (h : (claim MU M Cz ln c L' 5).1 = (claim MU M Cz ln c L 5).1) (tab) :
    MM ln tab L'.zo L'.zc = MM ln tab L.zo L.zc := by
  have at' := fun x hx => congrFun h ⟨x, hx⟩
  simp only [claim, point, pad, rowOf, selOf, OfNat.ofNat_ne_zero,
    if_false, lt_irrefl] at at'
  have zo : ∀ i < ln, L'.zo i = L.zo i := fun i hi => by
    simpa [show i + 2 < MU by omega, hi] using at' (i + 2) (by omega)
  have zc : ∀ i < 20, L'.zc i = L.zc i := fun i hi => by
    by_cases a : i < 4
    · simpa [a, show i < 18 by omega, show i < M by omega] using at' (MU + i) (by omega)
    by_cases b : i < 6
    · simpa [show ¬ MU + M + (i - 4) < MU by omega, show i - 4 < 2 by omega,
        show 4 + (i - 4) = i by omega] using at' (MU + M + (i - 4)) (by omega)
    · simpa [show ¬ i - 2 < 4 by omega, show i - 2 < 18 by omega, show i - 2 < M by omega,
        show i - 2 + 2 = i by omega] using at' (MU + (i - 2)) (by omega)
  unfold MM MessageClaim.ext msgAt
  simp only [eqN_congr zo, eqN_congr zc]

theorem claim_same {p : Play β} {L L' : ℕ → InnerClaims E4} (hP : (foldOf p L').P = (foldOf p L).P)
    (hv : (foldOf p L').v = (foldOf p L).v) {c i : ℕ} (hc : c < p.y.pinned.k) (hi : i < 6) :
    claim p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz p.y.pinned.ln c (L' c) i =
      claim p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz p.y.pinned.ln c (L c) i := by
  have a := congrFun hP ⟨6 * c + i, show _ < 6 * p.y.pinned.k by omega⟩
  have b := congrFun hv ⟨6 * c + i, show _ < 6 * p.y.pinned.k by omega⟩
  simp only [Fold.P, Fold.v, show (6 * c + i) / 6 = c by omega, show (6 * c + i) % 6 = i by omega] at a b
  exact Prod.ext a b

theorem FoldShown.accepted {eA} (ok : Ok ys d) {p : Play β} {L} (hR : Ruled ys d eA D p)
    (hs : FoldShown ys d D p L)
    (hacc : ClaimFold.Holds ((foldOf p L).g fun c => (p.msgList c).map Subtype.val)
      (Fold.acc (unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6))) :
    (foldReader ys).Admits p.fold.start (foldOf p L) ∧ (foldGame (foldReader ys) (game ys d)).Accepted D
      ⟨p.fold, (List.range p.y.pinned.k).map p.msgList, p.call.word 0, fun _ => none⟩ := by
  have had : (foldReader ys).Admits p.fold.start (foldOf p L) :=
    ⟨hs.tag, List.mem_map_of_mem hR.system.1, hs.opening, by simp⟩
  have hf : (foldReader ys).fold p.fold.start = some (foldOf p L) :=
    fold_of_admits (fold_ok_game ok).keys had
  have hl := hs.other
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs.called
  obtain ⟨hQ, hlast⟩ := hs.last u hu
  have hptr : (foldGame (foldReader ys) (game ys d)).msgPtrs p.fold.start =
      (List.range p.y.pinned.k).map p.dg := by simp only [foldGame, if_neg hl, hf, Option.elim]
  have hroom : (foldGame (foldReader ys) (game ys d)).room p.fold.start = 2 ^ p.y.pinned.ln - 16 := by
    simp only [foldGame, if_neg hl, hf, Option.elim]
  refine ⟨had, ⟨linked_iff.2 hs.linked, (if_neg hl).mpr ⟨_, hf, hs.round.le⟩, ⟨by simp [hptr], ?_⟩,
    fun h => (hl h).elim, fun _ _ h => by cases h⟩, u, hu, (if_neg hl).mpr ⟨_, had, ?_, _, hlast, ?_⟩⟩
  · intro i ρ hi
    have hik : i < p.y.pinned.k := by
      by_contra h
      rw [List.getElem?_eq_none (by simpa using h)] at hi
      cases hi
    obtain rfl : p.msgList i = ρ := by simpa [hik] using hi
    obtain ⟨-, -, h1, h2, hlen, hd⟩ := hR.entries i hik
    obtain ⟨v, hv, hdv⟩ := Option.map_eq_some_iff.1 hd
    refine ⟨⟨hlen ▸ h1, by rw [hroom, hlen]; exact h2, fun h => (hl h).elim⟩, v, ?_, ?_⟩
    · rw [hs.salt]; exact hv
    · rw [hptr, List.getElem?_map, List.getElem?_range hik]; exact congrArg some hdv.symm
  · apply List.eq_nil_of_length_eq_zero
    rw [todo_length, hs.round, Nat.sub_self]
  · rw [g_congr (foldOf p L) (R' := fun c => (p.msgList c).map Subtype.val) fun c hc => by
      simp only [named, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]; rfl,
      ← hQ]
    exact hacc

end Aggregate.Iop.Fidelity.Shown
