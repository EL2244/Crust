import Gyre.Party.Proof.HonestStartDeal
/-! # An honest batch: the test of the dealings -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}

namespace Cast
variable (O K)
/-- The common part of the test, with the signatures σ on the headers, and the parcels of one member. -/
def body (σ : ℕ → Bytes) : Bytes := putParties K.L ++ K.L.flatMap fun j => (K.deal O j).header ++ σ j
def mine (i : ℕ) : Bytes := K.L.flatMap (K.parcel O · i)
def Heads (σ : ℕ → Bytes) : Prop :=
  ∀ j ∈ K.L, (σ j).length = sigBytes ∧ K.x.who.signed O j "gyre/header" (K.B.named O 14 j (K.deal O j).header) (σ j)
/-- The count of extracted values. -/
def size : ℕ := (K.B.len - 16) * (K.L.length - K.B.f)
end Cast
variable {σ : ℕ → Bytes}
theorem body_length (hK : K.Fine O) (hL : K.Linked O) (hσ : K.Heads O σ) :
    (K.body O σ).length = 1 + K.L.length * (1 + K.B.headerLen + sigBytes) := by
  rw [Cast.body, List.length_append, length_putParties, length_flat (s := K.B.headerLen + sigBytes) fun j hj => by
    rw [List.length_append, header_length hK hL hj, (hσ j hj).1]]
  ring
theorem mine_length (hK : K.Fine O) (hL : K.Linked O) {i : ℕ} (hi : i ∈ K.L) :
    (K.mine O i).length = (K.L.map (K.B.parcelLen · i)).sum := by
  rw [Cast.mine, List.length_flatMap, List.map_congr_left fun j hj => parcel_length hK hL hj hi]
theorem parties_listed (hK : K.Fine O) (c : Bytes) : parties (putParties K.L ++ c) 0 K.L = some K.L :=
  parties_putParties [] c (by have := hK.few; omega) hK.rise fun x hx => ⟨(hK.range x hx).1, by have := (hK.range x hx).2.1; omega, hx⟩
theorem head_at (hK : K.Fine O) (hL : K.Linked O) (hσ : K.Heads O σ) (c : Bytes) {k : ℕ} (hk : k < K.L.length) :
    cut (K.body O σ ++ c) (1 + K.L.length + k * (K.B.headerLen + sigBytes)) (K.B.headerLen + sigBytes) =
      (K.deal O K.L[k]).header ++ σ K.L[k] :=
  cut_block (fun j => (K.deal O j).header ++ σ j) _ c K.L (fun j hj => by rw [List.length_append, header_length hK hL hj, (hσ j hj).1]) hk
    (by rw [length_putParties])
theorem firstView_prefix (hK : K.Fine O) (hL : K.Linked O) (hσ : K.Heads O σ) (c : Bytes) :
    K.x.firstView O E K.B K.L.length (K.body O σ ++ c) = K.x.firstView O E K.B K.L.length (K.body O σ) := by
  have e (c : Bytes) : heads (K.body O σ ++ c) (1 + K.L.length) K.L.length K.B.headerLen (K.B.headerLen + sigBytes) =
      (List.range K.L.length).flatMap fun k => (K.deal O (K.L.getD k 0)).header := List.flatMap_congr fun k hk => by
    have hk := List.mem_range.1 hk
    rw [← cut_cut _ _ (K.B.headerLen + sigBytes) _ (by omega), head_at hK hL hσ c hk, List.getD_eq_getElem _ _ hk,
      List.take_left' (header_length hK hL (List.getElem_mem _))]
  have e' := e []
  rw [List.append_nil] at e'
  rw [Task.firstView, Task.firstView, e, e', List.take_append_of_le_length (by rw [body_length hK hL hσ]; nlinarith)]
theorem mapM_some_at {α β : Type} (g : α → Option β) (f : α → β) : ∀ l : List α, (∀ a ∈ l, g a = some (f a)) → l.mapM g = some (l.map f)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_some_at g f l fun b hb => h b (by simp [hb])]; rfl
theorem range_getD {α : Type} (l : List ℕ) (f : ℕ → α) : (List.range l.length).map (fun k => f (l.getD k 0)) = l.map f :=
  List.ext_getElem (by simp) fun k h1 h2 => by simp [List.getD_eq_getElem?_getD, show k < l.length by simpa using h1]
/-- A member passes the test and begins its program on its points. -/
theorem test_ok (hK : K.Fine O) (hL : K.Linked O) (hσ : K.Heads O σ) {i : ℕ} (hi : i ∈ K.L) {y : Member} (hy : K.Is O i y)
    (fit : K.x.kind = .sign → K.x.fit K.size ≠ 0) (id : Identity) :
    y.test O H E Ends (some id) (K.deal O i).header (K.deal O i).own [] (K.body O σ ++ K.mine O i ++ K.all.bytes) =
      .ok (y.enter O E Ends (some id) K.all (K.run O i (K.x.firstView O E K.B K.L.length (K.body O σ)) .stop false 0)
        (K.x.program H E K.size y.s1 (tape K.L (K.L.map (K.point O · i)) K.B.f))) := by
  generalize hb : K.body O σ ++ K.mine O i ++ K.all.bytes = b
  have sH : ∀ k (hk : k < K.L.length), y.signedHeader K.L b k = (K.deal O K.L[k]).header ++ σ K.L[k] := fun k hk => by
    rw [Member.signedHeader, hy.batch, ← hb, List.append_assoc]; exact head_at hK hL hσ _ hk
  have sT : ∀ k (hk : k < K.L.length), (y.signedHeader K.L b k).take K.B.headerLen = (K.deal O (K.L.getD k 0)).header := fun k hk => by
    rw [sH k hk, List.take_left' (header_length hK hL (List.getElem_mem _)), List.getD_eq_getElem _ _ hk]
  have sD : ∀ k (hk : k < K.L.length), (y.signedHeader K.L b k).drop K.B.headerLen = σ (K.L.getD k 0) := fun k hk => by
    rw [sH k hk, List.drop_left' (header_length hK hL (List.getElem_mem _)), List.getD_eq_getElem _ _ hk]
  have pa : ∀ k (hk : k < K.L.length), y.parcel K.L b k = K.parcel O (K.L.getD k 0) i := fun k hk => by
    rw [Member.parcel, Member.parcelAt, hy.batch, hy.me, ← hb, List.getD_eq_getElem _ _ hk]
    exact cut_flatMap_at (K.parcel O · i) _ _ K.L hk (by
      rw [body_length hK hL hσ, List.map_congr_left fun j hj => parcel_length hK hL (List.mem_of_mem_take hj) hi])
      (parcel_length hK hL (List.getElem_mem _) hi).symm
  have mem : ∀ k, k < K.L.length → K.L.getD k 0 ∈ K.L := fun k hk => by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  have wf : y.wellFormed O (K.deal O i).header b = some (K.L, K.all) := by
    have p : parties b 0 K.L = some K.L := by rw [← hb, Cast.body, List.append_assoc, List.append_assoc]; exact parties_listed hK _
    have r : request b (y.parcelAt K.L K.L.length) K.L K.B.f = some K.all := by
      rw [Member.parcelAt, hy.batch, hy.me, List.take_length, ← body_length hK hL hσ, ← mine_length hK hL hi, ← List.length_append, ← hb]
      exact request_all hK _
    simp only [Member.wellFormed, hy.batch, hy.task, hy.me, p, r, Option.bind_eq_bind, Option.bind_some]
    refine if_pos ⟨hK.many.2, hi, fit, fun k hk => ?_⟩
    simp only [sT k hk, sD k hk, pa k hk]
    refine ⟨?_, (hσ _ (mem k hk)).2⟩
    split_ifs with e
    · rw [e]
    · exact parcel_fits hK hL (mem k hk) hi (Ne.symm e)
  have keys : (K.L.mapIdx fun k l => if l = i then some (zeros 32) else K.B.unseal O false l i (O.linkKemSeed (K.link i))
      ((y.parcel K.L b k).take sealBytes) (cut (y.parcel K.L b k) sealBytes 64)) =
      K.L.map fun l => some (if l = i then zeros 32 else K.key O l i) := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have hk : k < K.L.length := by simpa using h2
    rw [List.getElem_mapIdx, List.getElem_map, pa k hk, List.getD_eq_getElem _ _ hk]
    split_ifs with e
    · rfl
    · exact parcel_unseal hK hL (List.getElem_mem _) hi (Ne.symm e)
  have pts : ((List.range K.L.length).mapM fun k => if K.L.getD k 0 = i then some (K.deal O i).own else K.B.receive O (K.L.getD k 0) i
      ((y.signedHeader K.L b k).take K.B.headerLen) (y.parcel K.L b k) ((K.got O i).getD k [])) = some (K.L.map (K.point O · i)) := by
    rw [← range_getD K.L (K.point O · i)]
    refine mapM_some_at _ _ _ fun k hk => ?_
    have hk := List.mem_range.1 hk
    rw [sT k hk, pa k hk]
    split_ifs with e
    · rw [e]; rfl
    · have : (K.got O i).getD k [] = K.key O (K.L.getD k 0) i := by
        rw [List.getD_eq_getElem _ _ hk] at e ⊢
        rw [List.getD_eq_getElem _ _ (by simpa [Cast.got] using hk)]
        simp [Cast.got, e]
      rw [this]; exact parcel_receive hK hL (mem k hk) hi (Ne.symm e)
  have ne : ¬ ([] : List Bytes).length = K.L.length := by have := List.length_pos_of_mem hi; simp; omega
  have fv : K.x.firstView O E K.B K.L.length b = K.x.firstView O E K.B K.L.length (K.body O σ) := by
    rw [← hb, List.append_assoc]; exact firstView_prefix hK hL hσ _
  have got : (K.L.map fun l => some (if l = i then zeros 32 else K.key O l i)).map (·.getD (zeros 32)) = K.got O i := by
    simp [Cast.got]
  simp only [Member.test, wf, if_neg ne, hy.me, hy.batch, hy.link, hL.none, List.not_mem_nil, decide_false, if_false, keys, got,
    ← List.map_prod_left_eq_zip, and_false, exists_false]
  rw [if_pos (by simp)]
  simp only [Member.begin, hy.me, hy.batch, hy.task, pts, fv, Option.elim_some]
  rfl
end Gyre.Party
