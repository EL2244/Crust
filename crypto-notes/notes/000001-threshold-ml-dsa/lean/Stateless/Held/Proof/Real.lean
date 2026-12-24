import Stateless.Held.Proof.Request
/-! # The real hook on two dealings with one share -/
noncomputable section
namespace Stateless.Held
open Classical Function Common Stateless.Steps
open Stateless.Sessions

section Steps
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (V : Values) (S : Session)
  (τ : Party → Party → Item → Finset Poly → Tag) (o : Party → Party → Item → Claim → Prop)
theorem send6_eq (e : τ S.E₂ S.E₁ = V.tag S.E₂ S.E₁) : send6 { V with tag := τ, ok := o } S = send6 V S := by
  funext i; simp only [send6, claimOf, e]
theorem takes6_eq (e : o S.E₂ S.E₁ = V.ok S.E₂ S.E₁) : Takes6 { V with tag := τ, ok := o } S = Takes6 V S := by
  funext m; simp only [Takes6, e]
theorem send7_eq (e : τ S.E₁ S.E₂ = V.tag S.E₁ S.E₂) : send7 H pk t { V with tag := τ, ok := o } S = send7 H pk t V S := by
  funext m i; simp only [send7, claimOf, e]; rfl
theorem takes7_eq (e : o S.E₁ S.E₂ = V.ok S.E₁ S.E₂) : Takes7 H pk t { V with tag := τ, ok := o } S = Takes7 H pk t V S := by
  funext m; simp only [Takes7, e]; rfl
theorem send8_eq (e : τ S.E₂ S.E₁ = V.tag S.E₂ S.E₁) : send8 { V with tag := τ, ok := o } S = send8 V S := by
  funext m i; simp only [send8, claimOf, e]; rfl
theorem takes8_eq (e : o S.E₂ S.E₁ = V.ok S.E₂ S.E₁) : Takes8 H pk t { V with tag := τ, ok := o } S = Takes8 H pk t V S := by
  funext m m'; simp only [Takes8, e]; rfl
theorem sound9_eq (e : o S.E₂ S.E₁ = V.ok S.E₂ S.E₁) :
    Sound9 H A pk t { V with tag := τ, ok := o } S = Sound9 H A pk t V S := by
  funext m m'; simp only [Sound9, e]; rfl
theorem send9_eq : send9 H A pk t { V with tag := τ, ok := o } S = send9 H A pk t V S := rfl
end Steps

variable {H : Bytes → Out} {A : Mat} {pk : PK} {key key' : Party → KeyPiece} {F F' : Pieces} {κ κ' : Party → Party → TagKey}
theorem part_eq {i : Party} (a : SameShare i key key' F F' κ κ') {j} (hj : j ≠ i) (mu c) :
    partOf A key F mu c j = partOf A key' F' mu c j := by
  funext x
  obtain ⟨e, -, f⟩ := a.1 j hj
  simp only [partOf, e, (f _ _).1, (f _ _).2]
theorem own_eq (x : Ctx) (o : Rounded) (a : SameShare (x.sess.party x.me) key key' F F' κ κ') :
    ownValues H A pk key' F' κ' x o = { ownValues H A pk key F κ x o with
      tag := (ownValues H A pk key' F' κ' x o).tag, ok := (ownValues H A pk key' F' κ' x o).ok } := by
  unfold ownValues
  simp only [Values.mk.injEq, true_and, and_true]
  refine ⟨funext fun i => ?_, funext₂ fun W i => ?_, funext₂ fun W i => ?_⟩
  · congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [part_eq a (Finset.ne_of_mem_erase hj)]
  · split
    · rfl
    · rw [part_eq a ‹_›]
  · split
    · rfl
    · obtain ⟨-, -, f⟩ := a.1 W ‹_›
      rw [(f _ _).1, (f _ _).2]
theorem tag_eq (x : Ctx) (o : Rounded) (a : SameShare (x.sess.party x.me) key key' F F' κ κ') (p) {W} (hW : W ≠ x.sess.party x.me) :
    (ownValues H A pk key' F' κ' x o).tag p W = (ownValues H A pk key F κ x o).tag p W := by
  simp only [ownValues, a.2 W hW]
theorem ok_eq (x : Ctx) (o : Rounded) (a : SameShare (x.sess.party x.me) key key' F F' κ κ') {p} (hp : p ≠ x.sess.party x.me) (W) :
    (ownValues H A pk key' F' κ' x o).ok p W = (ownValues H A pk key F κ x o).ok p W := by
  simp only [ownValues, (a.1 p hp).2.1]

theorem readsHeld : ReadsHeld := by
  intro P Z V H A pk t J held key key' F F' κ κ' d d' rq a hd l
  refine reply_eq rq fun y hD hy => ?_
  rw [← hy] at a hd
  refine ⟨rfl, rfl, rfl, hd, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext k i
    obtain ⟨-, -, f⟩ := a.1 j hj
    simp only [pieceIndex, Hook.real, (f _ _).1, (f _ _).2]
  · rintro rfl p hp W hW
    funext i
    obtain ⟨-, -, f⟩ := a.1 W hW
    simp only [Hook.real, (a.1 p hp).2.1, (f _ _).1, (f _ _).2]
  · rintro rfl g τ
    funext m o
    have w : rq.sess.S.E₁ ≠ rq.sess.party 2 := hD.2.2
    have e₁ := tag_eq (H := H) (A := A) (pk := pk) ⟨2, rq.sess, l, g, τ⟩ o a rq.sess.S.E₂ w
    have e₂ := ok_eq (H := H) (A := A) (pk := pk) ⟨2, rq.sess, l, g, τ⟩ o a w rq.sess.S.E₂
    simp only [Hook.real]
    rw [own_eq ⟨2, rq.sess, l, g, τ⟩ o a, send6_eq _ _ _ _ e₁]
  · rintro rfl g τ
    funext m o m6
    have w : rq.sess.S.E₂ ≠ rq.sess.party 1 := hD.2.2.symm
    have e₁ := tag_eq (H := H) (A := A) (pk := pk) ⟨1, rq.sess, l, g, τ⟩ o a rq.sess.S.E₁ w
    have e₂ := ok_eq (H := H) (A := A) (pk := pk) ⟨1, rq.sess, l, g, τ⟩ o a w rq.sess.S.E₁
    simp only [Hook.real]
    rw [own_eq ⟨1, rq.sess, l, g, τ⟩ o a, send7_eq _ _ _ _ _ _ _ e₁, takes6_eq _ _ _ _ e₂]
  · rintro rfl g τ
    funext m o m7
    have w : rq.sess.S.E₁ ≠ rq.sess.party 2 := hD.2.2
    have e₁ := tag_eq (H := H) (A := A) (pk := pk) ⟨2, rq.sess, l, g, τ⟩ o a rq.sess.S.E₂ w
    have e₂ := ok_eq (H := H) (A := A) (pk := pk) ⟨2, rq.sess, l, g, τ⟩ o a w rq.sess.S.E₂
    simp only [Hook.real]
    rw [own_eq ⟨2, rq.sess, l, g, τ⟩ o a, send8_eq _ _ _ _ e₁, takes7_eq _ _ _ _ _ _ _ e₂]
  · rintro rfl g τ
    funext m o m6 m8
    have w : rq.sess.S.E₂ ≠ rq.sess.party 1 := hD.2.2.symm
    have e₁ := tag_eq (H := H) (A := A) (pk := pk) ⟨1, rq.sess, l, g, τ⟩ o a rq.sess.S.E₁ w
    have e₂ := ok_eq (H := H) (A := A) (pk := pk) ⟨1, rq.sess, l, g, τ⟩ o a w rq.sess.S.E₁
    simp only [Hook.real]
    rw [own_eq ⟨1, rq.sess, l, g, τ⟩ o a, takes8_eq _ _ _ _ _ _ _ e₂,
      sound9_eq _ _ _ _ _ _ _ _ e₂]
    exact bind_congr fun _ => congrArg pure (congrFun₂ (send9_eq ..).symm _ _)

theorem playable : Playable := by
  intro P Z V H A pk t J n held k own τ rq hJ key F κ l
  refine readsHeld P Z V H A pk t J held key _ F _ κ _ (keyed J held) _ rq ?_ fun x hx => ?_
  · rw [hJ]
    refine ⟨fun j hj => ?_, fun W _ => ?_⟩
    · simp only [key, F, κ, blank, update_of_ne hj, implies_true, and_self]
    · funext p i r
      simp [keyTags, applyChi]
  · rw [hJ] at hx
    simp only [keyed, hx, if_true]
end Stateless.Held
