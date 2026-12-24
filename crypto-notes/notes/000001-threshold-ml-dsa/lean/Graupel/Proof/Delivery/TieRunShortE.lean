import Graupel.Proof.Delivery.TieRunDefs
import Graupel.Proof.Delivery.TieRunShortA
import Graupel.Proof.Top.LiveFirst
open Common
/-! # Graupel: the values of the short program at fixed answers, and the same values in the run -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (g : (z : Oracle) → z.Ans) (h : (c : PrfCall) → c.Ans) (t : Task)
  (κ : Keys) (u : Party → Seed)

/-! ## The values, when g answers the random oracles and h the random functions -/
def sTid : Digest := F.hash (.task (F.hash (.sharing κ.table.toPublished T N)) t)
def sCommit (j : Party) : Digest × Digest :=
  g (.coinCommit (sTid F T N t κ) j (h ((j, j), .coins j (u j) .coinOpener ⟨sTid F T N t κ, 0, 0⟩)))
def sList : ByParty Digest := fun j => if j ∈ t.signers then some (sCommit F T N g h t κ u j).1 else none
def sCoin : Digest :=
  g (.coin (sTid F T N t κ) (sList F T N g h t κ u) (t.signers.sort.map fun j => (sCommit F T N g h t κ u j).2))
def sStreams (b : Fin 8) : Streams := g (.streams (g (.blockId (sCoin F T N g h t κ u) b)))
def sBlocks : List E.Block := List.ofFn fun b : Fin (t.extra + 1) => E.eval κ.table (sStreams F T N g h t κ u (b.castLE t.extra.2))
def sRid : Digest := F.hash (.blocks (F.hash (.batch (sTid F T N t κ) (sList F T N g h t κ u) (sCoin F T N g h t κ u)))
  ((sBlocks F T N g h t κ u).map fun b => F.hash (.block b)))
variable (co : Fin (T - 1) → RQ) (a : Attempt) (msg : Bytes)
def sShares : Party → Pair :=
  realShares F T N κ co t.signers (E.eval κ.table (sStreams F T N g h t κ u ⟨a.val / 7, by omega⟩)) a.position
    (fun j => h ((j, j), .coins j (u j) .wideNoise ⟨sRid F T N g h t κ u, a, 0⟩))
    fun j => h ((j, j), .coins j (u j) .narrowNoise ⟨sRid F T N g h t κ u, a, 0⟩)
def sPads : Party → Vec 6 Fq := padSum t.signers fun i j => h ((i, j), .pad i j .w ⟨sRid F T N g h t κ u, a, 0⟩)
def sW : Rounded := wClear t.signers κ.table.A (sShares F T N g h t κ u co a) (sPads F T N g h t κ u a)
def sChallenge (j : Fin 16) : Challenge :=
  sampleInBall (g (.H (take 48 (g (.H (rankedPoints κ.table.A (digestOf g κ.table.pk msg) (sW F T N g h t κ u co a) j))))))
/-- What the short program tests. -/
def shortEv : Prop := E.Right κ ∧ Good E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A (sStreams F T N g h t κ u)
  (sShares F T N g h t κ u co a) (sPads F T N g h t κ u a)
  ((firstGood (sChallenge F T N g h t κ u co a msg)).map fun j => (j, sChallenge F T N g h t κ u co a msg j))

theorem sure_ora (G : (c : Calls) → c.Ans) (z : Oracle) : Sure G (ora z) (· = G (.inr z)) := rfl
theorem sure_rf (G : (c : Calls) → c.Ans) (i j x) : Sure G (rf i j x) (· = G (.inl ((i, j), x))) := rfl
theorem sure_digest' (G : (c : Calls) → c.Ans) (pk msg) :
    Sure G (digest (fun x => ora (.H x)) pk msg) (· = digestOf (fun z => G (.inr z)) pk msg) := rfl
theorem sure_short (G : (c : Calls) → c.Ans) : Sure G (short F T N t msg a κ co u) fun b =>
    b = true → shortEv F T N (fun z => G (.inr z)) (fun c => G (.inl c)) t κ u co a msg := by
  unfold short
  dsimp only
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_rf ..) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_ora ..) ?_
  with_reducible refine Sure.next (sure_ora ..) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_ora ..) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_ora ..) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_rf ..) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_rf ..) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_each_eq fun _ => sure_rf ..) ?_
  with_reducible refine Sure.next (sure_digest' ..) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_ora ..) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => Sure.image (sure_ora ..)) (sure_pure.2 fun e => ?_)
  have := of_decide_eq_true e
  delta shortEv sChallenge sW sPads sShares sRid sBlocks sStreams sCoin sList sCommit sTid
  with_reducible exact this

/-! ## Pads -/
theorem padSum_cancel (S : Finset Party) (v : Party → Party → Vec 6 Fq) : ∑ j ∈ S, padSum S v j = 0 := by
  let f (i j : Party) : Vec 6 Fq := if i < j then v i j else 0
  have form (j : Party) (hj : j ∈ S) : padSum S v j = ∑ i ∈ S, (f j i - f i j) := by
    refine ((sum_subset (subset_univ S) fun i _ hi => by simp [hi]).symm.trans (sum_congr rfl fun i hi => ?_))
    rcases lt_trichotomy j i with l | rfl | l
    · simp only [f, l, l.ne', l.not_gt, hi, mem_erase, ne_eq, not_false_iff, and_self, if_true, if_false, sub_zero]
      rw [min_eq_left l.le, max_eq_right l.le]
    · simp
    · simp only [f, l, l.ne, l.not_gt, hi, mem_erase, ne_eq, not_false_iff, and_self, if_true, if_false, zero_sub]
      rw [min_eq_right l.le, max_eq_left l.le]
  rw [sum_congr rfl form]
  simp only [sum_sub_distrib]
  rw [sum_comm, sub_self]
theorem wClear_padSum (S : Finset Party) (A : Mat) (y : Party → Pair) (v : Party → Party → Vec 6 Fq) :
    wClear S A y (padSum S v) = ∑ j ∈ S, round14 (_root_.Common.image A (y j) + padSum S v j) := by
  refine sum_congr rfl fun j m => ?_
  split_ifs
  · rw [eq_neg_of_add_eq_zero_left ((add_sum_erase S (padSum S v) m).trans (padSum_cancel S v))]
  · rfl

/-! ## The same values in the run -/
variable {F T N g h t κ u co a msg} {C : Finset Party} (K : Party × Party → Key)
theorem prf_pair {i j : Party} (hi : i ∉ C) (hj : j ∉ C) (x : PrfInput) :
    (fixedPrims F C K h).prf (((dealtAt F T N κ co).state E T N i).secrets.keys j) x = h ((min i j, max i j), x) := by
  have out : ¬ ((keyPair (pairKey (min i j, max i j))).1 ∈ C ∨ (keyPair (pairKey (min i j, max i j))).2 ∈ C) := by
    rw [keyPair_pairKey]
    rcases le_total i j with l | l <;> simp [l, hi, hj]
  have e (c c' : Party × Party) (e : c = c') : @Eq x.Ans (h (c, x)) (h (c', x)) := by rw [e]
  exact (if_neg out).trans (e _ _ (keyPair_pairKey (min i j, max i j)))
theorem coin_eq {j : Party} (hj : j ∉ C) (s : Seed) (v : Use) (x : Context) :
    coin (fixedPrims F C K h) ((dealtAt F T N κ co).state E T N j).secrets s v x = h ((j, j), .coins j s v x) :=
  (prf_pair K hj hj _).trans (congrArg (fun c => (h (c, .coins j s v x) : v.Coins)) (by rw [min_self, max_self]))
variable (good : ∀ j ∈ t.signers, j ∉ C)
include good
theorem commitOf_eq {j : Party} (m : j ∈ t.signers) :
    commitOf (fixedPrims F C K h) T N g (dealtAt F T N κ co) t u j = sCommit F T N g h t κ u j := by
  rw [commitOf, openerOf, coin_eq K (good j m)]; rfl
theorem listOf_eq : listOf (fixedPrims F C K h) T N g (dealtAt F T N κ co) t u = sList F T N g h t κ u := funext fun j => by
  rw [listOf, sList]
  split_ifs with m
  · rw [commitOf_eq K good m]
  · rfl
theorem pieces_eq : (t.signers.sort.map fun j => (streamsOf t.signers (fun j o => g (.coinCommit (sTid F T N t κ) j o))
    (openersOf (fixedPrims F C K h) T N (dealtAt F T N κ co) t u) j).getD 0) =
      t.signers.sort.map fun j => (sCommit F T N g h t κ u j).2 := by
  refine List.map_congr_left fun j m => ?_
  have m := (mem_sort _).1 m
  rw [← commitOf_eq (co := co) K good m, streamsOf, if_pos m, openersOf, if_pos m]
  rfl
theorem blocksOf_eq : blocksOf g E (dealtAt F T N κ co).table t (tidOf (fixedPrims F C K h) (dealtAt F T N κ co) t)
    (listOf (fixedPrims F C K h) T N g (dealtAt F T N κ co) t u) (openersOf (fixedPrims F C K h) T N (dealtAt F T N κ co) t u) =
      sBlocks F T N g h t κ u := by
  rw [listOf_eq K good, show tidOf (fixedPrims F C K h) (dealtAt F T N κ co) t = sTid F T N t κ from rfl, blocksOf, pieces_eq K good]
  rfl
theorem batchId_eq : batchId (fixedPrims F C K h) g (dealtAt F T N κ co).table t (tidOf (fixedPrims F C K h) (dealtAt F T N κ co) t)
    (listOf (fixedPrims F C K h) T N g (dealtAt F T N κ co) t u) (openersOf (fixedPrims F C K h) T N (dealtAt F T N κ co) t u) =
      sRid F T N g h t κ u := by
  rw [listOf_eq K good, show tidOf (fixedPrims F C K h) (dealtAt F T N κ co) t = sTid F T N t κ from rfl, batchId, pieces_eq K good]
  rfl
theorem nonceShare_eq {j : Party} (m : j ∈ t.signers) :
    nonceShare (fixedPrims F C K h) ((dealtAt F T N κ co).state E T N j).secrets t.signers (u j) (sRid F T N g h t κ u) a
      (E.eval κ.table (sStreams F T N g h t κ u ⟨a.val / 7, by omega⟩)) = sShares F T N g h t κ u co a j := by
  have e : phaseShare ((dealtAt F T N κ co).state E T N j).secrets = phaseShare (dealt F T N κ co 0 j) := rfl
  delta nonceShare sShares realShares
  rw [coin_eq K (good j m), coin_eq K (good j m), e]
theorem padValue_eq {j : Party} (m : j ∈ t.signers) :
    padValue (fixedPrims F C K h) ((dealtAt F T N κ co).state E T N j).secrets t.signers .w ⟨sRid F T N g h t κ u, a, 0⟩ =
      sPads F T N g h t κ u a j := by
  have id : ((dealtAt F T N κ co).state E T N j).secrets.id = j := rfl
  delta padValue sPads padSum
  dsimp only
  rw [id]
  refine sum_congr (M := Vec 6 Fq) rfl fun i _ => ?_
  have e : (if i ∈ t.signers.erase j then (fixedPrims F C K h).prf (((dealtAt F T N κ co).state E T N j).secrets.keys i)
      (.pad (min j i) (max j i) .w ⟨sRid F T N g h t κ u, a, 0⟩) else 0 : Vec 6 Fq) =
      if i ∈ t.signers.erase j then h ((min j i, max j i), .pad (min j i) (max j i) .w ⟨sRid F T N g h t κ u, a, 0⟩) else 0 := by
    split_ifs with n
    · exact prf_pair K (good j m) (good i (mem_of_mem_erase n)) _
    · rfl
  exact congrArg (fun v : Vec 6 Fq => if j < i then v else -v) e
theorem maskedW_eq : ∑ j ∈ t.signers, maskedW (fixedPrims F C K h) ((dealtAt F T N κ co).state E T N j).secrets t.signers (u j)
    (sRid F T N g h t κ u) a (E.eval κ.table (sStreams F T N g h t κ u ⟨a.val / 7, by omega⟩)) = sW F T N g h t κ u co a := by
  rw [sW, sPads, wClear_padSum]
  refine sum_congr rfl fun j m => ?_
  rw [maskedW, nonceShare_eq K good m, padValue_eq K good m]
  rfl
end Graupel.Luck.Tie
