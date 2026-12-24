import Refine.SeedEngine.Statement.HonestShort
import Refine.SeedEngine.Proof.Honest.WideBase
import Refine.SeedEngine.Proof.Honest.Draw
import Refine.SeedEngine.Proof.Honest.BundlesCurve
import Refine.SeedEngine.Proof.Bundle
/-! # Points and slots modulo p, draws and picks -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Later
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Wide HonestDraw

section Apart
variable {t : keys.Terms} (h : Valid t) {i j s s' : ℕ}
include h
theorem apartS (hi : i < t.n.val) (hj : j < t.n.val) (ne : i ≠ j) : IsUnit (pointS i - pointS j) := by
  obtain ⟨π, -, e, -⟩ := slotsShort_holds t h
  have := π.apart ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using ne)
  rwa [e, e] at this
theorem slotS_apart (hs : s < t.slots.val) (hj : j < t.n.val) : IsUnit (slotS s - pointS j) := by
  obtain ⟨π, S, e, e'⟩ := slotsShort_holds t h
  have := S.slot ⟨s, hs⟩ ⟨j, hj⟩
  rwa [e, e'] at this
theorem slotsS_apart (hs : s < t.slots.val) (hs' : s' < t.slots.val) (ne : s ≠ s') : IsUnit (slotS s - slotS s') := by
  obtain ⟨π, S, e, e'⟩ := slotsShort_holds t h
  have := S.apart ⟨s, hs⟩ ⟨s', hs'⟩ (by simpa using ne)
  rwa [e', e'] at this
end Apart
/-- The map inP as a ring map. -/
def toT : Fs →+* P26 := AdjoinRoot.of _
theorem toT_inverse (y : Fs) : toT (Ring.inverse y) = Ring.inverse (toT y) := by
  by_cases h : y = 0
  · simp [h]
  · exact map_unit_inverse _ (Ne.isUnit h)
theorem inP_phi (a : Fs) (U j : ℕ) : inP (phi pointS a U j) = phi (fun j => inP (pointS j)) (inP a) U j := by
  show toT _ = phi (fun j => toT _) (toT _) U j
  simp only [phi, map_prod, map_mul, map_sub, toT_inverse]
theorem inP_weight (a : Fs) (U j : ℕ) : inP (weight pointS a U j) = weight (fun j => inP (pointS j)) (inP a) U j := by
  show toT _ = weight (fun j => toT _) (toT _) U j
  simp only [weight, map_prod, map_mul, map_sub, toT_inverse]
theorem unit_T {a b : Fs} (h : IsUnit (a - b)) : IsUnit (inP a - inP b) := map_sub toT a b ▸ h.map toT
theorem sum_lists {α M : Type} [AddCommMonoid M] (T : Finset ℕ) (l : List α) (g : ℕ → α → M) :
    ∑ j ∈ T, (l.map (g j)).sum = (l.map fun a => ∑ j ∈ T, g j a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
theorem holds_of {R : Type} [CommRing R] (A : Reading R) {wrap : List R → Vec} (back : ∀ l, A.lanes (wrap l) = l) {c s S d y} {Y : ℕ → ℕ → R} {v}
    (hy : ∀ j ∈ members S, y j = wrap ((List.range c).map (Y j))) (h : ∀ i < c, OnCurve A.point (A.slot s) S d (Y · i) (v i)) :
    A.Holds wrap c s S d y v :=
  ⟨fun j hj => by rw [hy j hj, back], shares_of A (fun j hj => by rw [hy j hj, back]) h⟩
theorem held {R : Type} [CommRing R] {A : Reading R} {wrap : List R → Vec} {c s S d y v} (h : A.Holds wrap c s S d y v) {j} (hj : j ∈ members S) :
    y j = wrap ((List.range c).map ((A.lanes (y j)).getD · 0)) := (h.1 j hj).trans (congrArg wrap (own_range (h.2.1 j hj)))
/-- A sharing of all lanes, with zeros past the last. -/
theorem each_lane {R : Type} [CommRing R] {A : Reading R} {s S d y} {V : List R} (h : A.Shares V.length s S d y (V.getD · 0)) (i : ℕ) :
    OnCurve A.point (A.slot s) S d (fun j => (A.lanes (y j)).getD i 0) (V.getD i 0) := by
  by_cases c : i < V.length
  · exact h.2 i c
  · exact (OnCurve.zero ..).congr (fun j hj => (List.getD_eq_default _ _ ((h.1 j hj).trans_le (not_lt.1 c))).symm)
      (List.getD_eq_default _ _ (not_lt.1 c)).symm

theorem drawShort_holds : DrawShort := by
  intro aes P setup seed k rid D x hv A w r a H G ho hD hs hH S hS X all On
  have ft : ∀ j < P.terms.n.val, (k j).terms = P.terms ∧ (k j).me.val = j := fun j hj => ⟨(A.fit j hj).2.1, (A.fit j hj).2.2.1⟩
  have cell : ∀ κ, cellAt aes P.terms.long κ G = cellAt aes P.terms.long κ H := fun κ => by rw [hH]; rfl
  have ovr : ∀ {R : Type} [AddCommMonoid R] (g : Bytes → R), overAll P.terms setup seed rid G g = all g := fun g => by rw [hH]; rfl
  have st : G.start = H.start ∧ G.family = H.family := by rw [hH]; exact ⟨rfl, rfl⟩
  have pts : ∀ j ∈ members S, (drawnOn aes P (k j) rid D (x j)).points w =
      total aes (k j) rid G (node P w) a.val (heldBits P w) id (phis P.terms G.slot.val j) ∧ (k j).terms.long = P.terms.long := fun j hj => by
    have := ft j (lt_of_member hS hj)
    exact ⟨by simp only [drawnOn, ho, G, hD, if_true, this.2], by rw [this.1]⟩
  have cur {R : Type} [CommRing R] (x : ℕ → R) (b : R) (hb : ∀ u < P.terms.n.val, IsUnit (b - x u)) (g : Bytes → R) :=
    ovr g ▸ over_curve A rid G x b hb hS g
  cases e : (node P w).ring <;> simp only []
  · exact holds_of _ (fun _ => rfl) (fun j hj => by rw [(pts j hj).1]; simp only [total, e, (pts j hj).2, st.1]; rfl)
      fun i _ => cur _ _ (fun u hu => slotE_apart hv hs hu) _
  · exact holds_of _ (fun _ => rfl) (fun j hj => by rw [(pts j hj).1]; simp only [total, e, (pts j hj).2, cell]; rfl)
      fun i _ => cur _ _ (fun u hu => slotQ_apart hv hs hu) _
  · exact holds_of _ (fun _ => rfl) (fun j hj => by rw [(pts j hj).1]; simp only [total, e, (pts j hj).2, st.1]; rfl)
      fun i _ => cur _ _ (fun u hu => slotE_apart hv hs hu) _
  · refine holds_of _ (fun _ => rfl) (fun j hj => ?_)
      fun i _ => cur _ _ (fun u hu => show IsUnit (toF _ - toF _) from map_sub toF _ _ ▸ (slotQ_apart hv hs hu).map toF) _
    rw [(pts j hj).1]
    simp only [total, e, (pts j hj).2, cell, phis, Draw.pointed.1, pieceF, X, Nat.add_assoc, id]
    rfl
  · refine ⟨holds_of _ (fun _ => rfl) (fun j hj => by rw [(pts j hj).1]; simp only [total, e, (pts j hj).2, cell]; rfl)
      fun i _ => cur _ _ (fun u hu => slotS_apart hv hs hu) _, fun j hj own => ?_⟩
    have own' : Owns G.family j := st.2 ▸ own
    have : (drawnOn aes P (k j) rid D (x j)).values w = total aes (k j) rid G (node P w) a.val 0 id 1 := by
      simp only [drawnOn, ho, G, hD, (ft j hj).2, true_and]
      exact if_pos own'
    rw [this]
    simp only [total, e, Pi.one_apply, (ft j hj).1, show (1 : Weights).s = 1 from rfl, one_mul, over_owned A hj rid _ own', ovr, cell]
    rfl
  · refine holds_of _ (fun _ => rfl) (fun j hj => ?_) fun i _ => cur _ _ (fun u hu => unit_T (slotS_apart hv hs hu)) _
    rw [(pts j hj).1]
    simp only [total, e, (pts j hj).2, cell, phis, inP_phi, X, Nat.add_assoc, id]
    rfl

theorem pickShares_holds : PickShares := by
  intro P x V u s S d w l p ho h hu
  refine holds_of _ (fun _ => rfl) (Y := fun j i => (l.val.flatMap fun a : Wire => ((x j).points a.val).ks).getD (u.getD i 0) 0) (fun j hj => ?_)
    fun i _ => OnCurve.flat _ (fun a ha => ⟨(h a ha).1, each_lane (h a ha)⟩) _
  simp only [formed, ho, linear, Function.update_self, hu j hj, Vec.ns]
  conv_lhs => rw [own_range (l := u) rfl, List.map_map]
  rfl

theorem alsoShares_holds : AlsoShares := by
  intro P p x e z slot S d s nd a ha Moves
  have at' (m' : Mem) : (Party.shows P p (e, z) m').points a.2.val = (m'.points a.1.val).add e := by
    have fold : ∀ (l : List (Wire × Wire)) (v : ℕ → Vec), (l.flatMap fun a => [a.1, a.2]).Nodup → a ∈ l →
        (l.foldl (fun v a => Function.update (Function.update v a.1.val .none) a.2.val ((v a.1.val).add e)) v) a.2.val = (v a.1.val).add e := by
      have keep : ∀ (l : List (Wire × Wire)) (v : ℕ → Vec) (w : Wire), w ∉ l.flatMap (fun a => [a.1, a.2]) →
          (l.foldl (fun v a => Function.update (Function.update v a.1.val .none) a.2.val ((v a.1.val).add e)) v) w.val = v w.val := by
        intro l
        induction l with
        | nil => intros; rfl
        | cons b l ih =>
          intro v w hw
          simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
          rw [List.foldl_cons, ih _ _ hw.2, Function.update_of_ne fun c => hw.1.2 (UScalar.eq_of_val_eq c),
            Function.update_of_ne fun c => hw.1.1 (UScalar.eq_of_val_eq c)]
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons b l ih =>
        intro v n h
        rw [List.flatMap_cons, List.nodup_append] at n
        rw [List.foldl_cons]
        rcases List.mem_cons.1 h with rfl | h
        · rw [keep _ _ _ fun c => n.2.2 a.2 (by simp) _ c rfl, Function.update_self]
        · have m : a.1 ∈ l.flatMap fun a => [a.1, a.2] := List.mem_flatMap.2 ⟨a, h, by simp⟩
          rw [ih _ n.2.1 h, Function.update_of_ne fun c => n.2.2 b.2 (by simp) _ m (UScalar.eq_of_val_eq c).symm,
            Function.update_of_ne fun c => n.2.2 b.1 (by simp) _ m (UScalar.eq_of_val_eq c).symm]
    rw [List.nodup_append] at nd
    have m : a.1 ∈ s.also.val.flatMap fun a => [a.1, a.2] := List.mem_flatMap.2 ⟨a, ha, by simp⟩
    have first : ∀ b ∈ s.mask.toList ++ s.out.toList, a.1.val ≠ b.val := fun b hb c => nd.2.2 b hb _ m (UScalar.eq_of_val_eq c).symm
    have pts : ∃ u : ℕ → Vec, u a.1.val = m'.points a.1.val ∧ (Party.shows P p (e, z) m').points = s.also.val.foldl
        (fun v a => Function.update (Function.update v a.1.val .none) a.2.val ((v a.1.val).add e)) u := by
      unfold Party.shows
      refine ⟨_, ?_, by dsimp only; split_ifs <;> rfl⟩
      split
      · rename_i b o em eo
        exact (Function.update_of_ne (first o (by simp [s, eo])) ..).trans (Function.update_of_ne (first b (by simp [s, em])) ..)
      · rfl
    obtain ⟨u, e1, e2⟩ := pts
    rw [e2, fold _ _ nd.2.1 ha, e1]
  have all {R : Type} [CommRing R] (A : Reading R) (wrap : List R → Vec) (back : ∀ l, A.lanes (wrap l) = l)
      (add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b)) : Moves A wrap := fun c μ v h he =>
    holds_of A back (Y := fun j i => (A.lanes ((x j).points a.1.val)).getD i 0 + (v i - μ i))
      (fun j hj => by rw [at', he]; conv_lhs => rw [held h hj, add, Bridge.zip_range])
      fun i hi => ((h.2.2 i hi).add (OnCurve.const ..)).congr (fun _ _ => rfl) (by ring)
  exact ⟨all _ _ (fun _ => rfl) fun _ _ => rfl, all _ _ (fun _ => rfl) fun _ _ => rfl, all _ _ (fun _ => rfl) fun _ _ => rfl⟩

end Refine.SeedEngine.Batch.Proof.Later
