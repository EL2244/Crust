import Stateless.Steps.Statement.Game
import Stateless.Proof.Sessions.Tags
/-! # An evaluator's own values act as the true values

Steps 6 to 9 read the values of listed attempts alone. An evaluator reads of them `g`, `w₁`, the sum that it finds from a claim,
its own claims, the check of the other's tags and the openings of the pieces that it holds (`Like`). On true roundings and
true tags, the values that it forms (`ownValues`) agree with the true ones in all of these. -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common
open Stateless.Sessions

/-- The values `v'` of the evaluator `e`, with the other evaluator `W`, agree with `v` where `e` reads them. -/
structure Like (v' v : Values) (S : Session) (e W : Party) : Prop where
  g : ∀ i, S.Lists i → v'.g i.1 = v.g i.1
  w1 : ∀ i, S.Lists i → v'.w1 i = v.w1 i
  seen : ∀ i, S.Lists i → seen v' e i = seen v e i
  claim : ∀ i, S.Lists i → claimOf v' e W i = claimOf v e W i
  ok : ∀ i, S.Lists i → v'.ok W e i = v.ok W e i
  opens : ∀ i j, j ≠ e → v'.opens j i = v.opens j i

theorem upTo_iff {S : Session} {O O' : Item → Prop} (h : ∀ i, S.Lists i → (O' i ↔ O i)) (i : Item) : UpTo S O' i ↔ UpTo S O i :=
  and_congr_right fun _ => forall₃_congr fun _ _ hl => not_congr (h _ hl)

theorem lowerFailed_iff {S : Session} {O O' F F' : Item → Prop} (h : ∀ i, S.Lists i → (O' i ↔ O i))
    (h' : ∀ i, S.Lists i → (F' i ↔ F i)) (ν : Index) : LowerFailed S O' F' ν ↔ LowerFailed S O F ν :=
  forall₄_congr fun _ _ _ _ => or_congr
    (exists_congr fun _ => (and_congr_left' (upTo_iff h _)).trans (and_congr_right fun hu => and_congr (h _ hu.1) (h' _ hu.1)))
    (and_congr_left' (forall₂_congr fun _ hl => not_congr (h _ hl)))

namespace Like
variable {H : Bytes → Out} {A : Mat} {pk : PK} {t : Vec 6 Fq} {v' v : Values} {S : Session}

theorem chal {e W : Party} (h : Like v' v S e W) {i : Item} (hi : S.Lists i) : chal H pk v' S i = chal H pk v S i := by
  rw [Sessions.chal, h.w1 i hi]; rfl

section Second
variable (h : Like v' v S S.E₂ S.E₁) (ne : S.E₁ ≠ S.E₂)
include h
theorem send6 : send6 v' S = send6 v S := by
  funext i
  unfold Sessions.send6
  split_ifs with hi
  · rw [h.claim i hi]
  · rfl

theorem takes7 (m : Claims) : Takes7 H pk t v' S m ↔ Takes7 H pk t v S m :=
  forall₂_congr fun i hu => by rw [h.ok i hu.1, h.seen i hu.1, h.chal hu.1, h.w1 i hu.1]

theorem fails8 (m : Claims) (i : Item) (hi : S.Lists i) : Fails8 v' S m i ↔ Fails8 v S m i := by
  unfold Fails8; rw [h.seen i hi]

include ne in
theorem send8 (m : Claims) : send8 v' S m = send8 v S m := by
  funext i
  unfold Sessions.send8
  by_cases hu : UpTo S (Opens m) i ∧ Opens m i
  · simp only [if_pos hu, h.fails8 m i hu.1.1, lowerFailed_iff (fun _ _ => Iff.rfl) (h.fails8 m), h.claim i hu.1.1, resp8,
      h.seen i hu.1.1, h.opens i _ ne]
  · simp only [if_neg hu]
end Second

section First
variable (h : Like v' v S S.E₁ S.E₂)
include h
theorem takes6 (m : Claims) : Takes6 v' S m ↔ Takes6 v S m := forall₂_congr fun i hi => by rw [h.ok i hi]

theorem low6 (m : Claims) {i : Item} (hi : S.Lists i) : low6 v' S m i = low6 v S m i := by
  unfold Sessions.low6; rw [h.seen i hi]

theorem pass7 (m : Claims) (i : Item) (hi : S.Lists i) : Pass7 H pk t v' S m i ↔ Pass7 H pk t v S m i := by
  unfold Pass7; rw [h.chal hi, h.w1 i hi, h.low6 m hi]

theorem send7 (m : Claims) : send7 H pk t v' S m = send7 H pk t v S m := by
  funext i
  unfold Sessions.send7
  simp only [upTo_iff (h.pass7 m)]
  by_cases hu : UpTo S (Pass7 H pk t v S m) i
  · simp only [if_pos hu, h.pass7 m i hu.1, h.claim i hu.1, h.low6 m hu.1]
  · simp only [if_neg hu]

theorem fails9 (m : Finals) (i : Item) (hi : S.Lists i) : Fails9 v' S m i ↔ Fails9 v S m i := by
  unfold Fails9; rw [h.seen i hi]

theorem takes8 (m6 : Claims) (m8 : Finals) : Takes8 H pk t v' S m6 m8 ↔ Takes8 H pk t v S m6 m8 := by
  refine forall_congr' fun i => ?_
  rw [upTo_iff (h.pass7 m6)]
  refine forall_congr' fun hu => ?_
  rw [h.pass7 m6 i hu.1, h.ok i hu.1, h.fails9 m8 i hu.1, lowerFailed_iff (h.pass7 m6) (h.fails9 m8)]

theorem update_opens {α : Type} (f : Vec 5 (ZMod 8) × Vec 5 ℤ → α) (i : Item) (u : α) :
    update (fun j => f (v'.opens j i)) S.E₁ u = update (fun j => f (v.opens j i)) S.E₁ u := by
  funext j
  by_cases e : j = S.E₁
  · rw [e, update_self, update_self]
  · rw [update_of_ne e, update_of_ne e, h.opens i j e]

theorem sig9 (m6 : Claims) {i : Item} (hi : S.Lists i) : sig9 H A pk t v' S m6 i = sig9 H A pk t v S m6 i := by
  funext cl u m
  unfold Sessions.sig9
  rw [h.chal hi, h.w1 i hi, h.g i hi, h.low6 m6 hi, h.seen i hi, h.update_opens Prod.fst, h.update_opens Prod.snd]

theorem sound9 (m6 : Claims) (m8 : Finals) : Sound9 H A pk t v' S m6 m8 ↔ Sound9 H A pk t v S m6 m8 := by
  refine forall₅_congr fun i cl u m _ => ?_
  rw [upTo_iff (h.pass7 m6)]
  refine forall_congr' fun hu => ?_
  rw [h.pass7 m6 i hu.1, h.ok i hu.1, lowerFailed_iff (h.pass7 m6) (h.fails9 m8), h.sig9 m6 hu.1, h.seen i hu.1, h.chal hu.1,
    h.w1 i hu.1, h.g i hu.1, h.update_opens Prod.fst]

theorem send9 (m6 : Claims) (m8 : Finals) : send9 H A pk t v' S m6 m8 = send9 H A pk t v S m6 m8 := by
  funext i
  unfold Sessions.send9
  split
  · rename_i cl u m _
    by_cases hi : S.Lists i
    · have := congrFun₃ (h.sig9 (H := H) (A := A) (pk := pk) (t := t) m6 hi) cl u m
      unfold Sessions.sig9 at this
      simp only [this, upTo_iff (h.pass7 m6), h.pass7 m6 i hi, h.fails9 m8 i hi, lowerFailed_iff (h.pass7 m6) (h.fails9 m8)]
    · exact (if_neg fun c => hi c.1.1).trans (if_neg fun c => hi c.1.1).symm
  · rfl
end First
end Like

/-- The true total is the shift plus the four summands, if the key pieces add up to the key. -/
theorem total_true (H : Bytes → Out) (A : Mat) (s : Pair) (key : Party → KeyPiece) (F : Pieces) (κ : Party → Party → TagKey)
    (mu : Bytes) (hk : ∑ j, key j = (modq s.1, modq s.2)) (i : Item) :
    let v := trueValues H A s key F κ mu
    v.total i = polys 0 (fun k => ((shiftOf A (v.g i.1) k).val : Fq)) + ∑ j, v.part j i := by
  have h1 : ∑ j, (key j).1 = modq s.1 := by rw [← Prod.fst_sum, hk]
  have h2 : ∑ j, (key j).2 = modq s.2 := by rw [← Prod.snd_sum, hk]
  funext p k
  cases p <;> simp only [trueValues, trueView, viewOf, partOf, itemPart, keyPart, polys, Pi.add_apply, Finset.sum_apply,
    sum_add_distrib, zero_add, Pi.neg_apply, ← h1, ← h2, scale_sum, nsmul_eq_mul, mul_sum,
    sum_neg_distrib, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply, sub_eq_add_neg, add_assoc]

/-- On true roundings and tags, an evaluator's own values act as the true ones. -/
theorem like_own (H : Bytes → Out) (A : Mat) (pk : PK) (s : Pair) (key : Party → KeyPiece) (F : Pieces) (κ : Party → Party → TagKey)
    (x : Ctx) (o : Rounded) {W : Party} (hk : ∑ j, key j = (modq s.1, modq s.2)) (ne : W ≠ x.sess.party x.me)
    (hl : x.l = label (muOf H pk x.sess.S.msg)) (hg : ∀ i, x.sess.S.Lists i → x.g i.1 = gOf (F x.l i.1).1)
    (hw : ∀ i, x.sess.S.Lists i → o.w1 i = (trueView H A s F (muOf H pk x.sess.S.msg) i).1)
    (ht : ∀ i, x.sess.S.Lists i → x.tags i =
      itemTags (κ (x.sess.party x.me) W) x.l i (itemPart A ((F x.l i.1).1 W) ((F x.l i.1).2 i.2 W))) :
    Like (ownValues H A pk key F κ x o) (trueValues H A s key F κ (muOf H pk x.sess.S.msg)) x.sess.S (x.sess.party x.me) W := by
  refine ⟨fun i hi => (hg i hi).trans (by rw [hl]; rfl), hw, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hj => ?_⟩
  · funext cl p
    rw [seen, seen, total_true H A s key F κ _ hk, ← add_sum_erase _ _ (mem_univ (x.sess.party x.me))]
    simp only [ownValues, if_true, hw i hi, hg i hi, hl, trueValues, Pi.add_apply, Pi.zero_apply]
    abel
  · funext ps
    simp only [claimOf, ownValues, if_neg ne, hw i hi, ht i hi, hl]
    exact congrArg _ (expectedTag_true _ _ _ _ _ _ _ (key W) fun _ _ => rfl).symm
  · simp only [ownValues, hw i hi, hl]; rfl
  · simp only [ownValues, if_neg hj, hl]; rfl
end Stateless.Steps
