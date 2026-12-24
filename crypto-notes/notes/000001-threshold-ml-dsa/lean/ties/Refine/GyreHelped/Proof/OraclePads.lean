import Refine.GyreHelped.Proof.OracleMid
/-! # The pads that the streams of honest pairs give -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

attribute [-simp] List.ofFn_succ
variable {N : ℕ} {C : Finset (Fin N)} {A : Finset (Fin N)}

theorem joinParts_eq (h : Head) (t : Tail N) (c : ℕ) : joinParts h t c =
    if a : c < 640 then h ⟨c, a⟩ else if b : c - 640 < 2176 + 11 * N then t ⟨c - 640, b⟩ else 0 := by
  unfold joinParts
  split_ifs with a b
  · rw [List.getD_append _ _ _ _ (by rwa [List.length_ofFn]), List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn,
      List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega)]
/-- The two parts of the first values of `f`. -/
def blkOf (N : ℕ) (f : ℕ → Fq) : Blk N := (fun c => f c, fun c => f (640 + c))
theorem joinParts_blkOf (f : ℕ → Fq) {c : ℕ} (h : c < 2816 + 11 * N) : joinParts (blkOf N f).1 (blkOf N f).2 c = f c := by
  rw [joinParts_eq]
  split_ifs with a b
  · rfl
  · exact congrArg f (by show 640 + (c - 640) = c; omega)
  · omega
/-- The streams of pairs, as an additive map. -/
def streams (C : Finset (Fin N)) : (Hon C → Blk N) →+ Pairs N (ℕ → Fq) := AddMonoidHom.mk' streamOf fun u v => by
  funext a b c
  simp only [streamOf, Pi.add_apply]
  split_ifs
  · simp only [joinParts_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
  · simp
theorem streamOf_blkOf (f : Pairs N (ℕ → Fq)) {a b} (h : a < b ∧ a ∉ C ∧ b ∉ C) {c : ℕ} (hc : c < 2816 + 11 * N) :
    streamOf (fun x : Hon C => blkOf N (f x.1.1 x.1.2)) a b c = f a b c := by
  rw [streamOf, dif_pos h, joinParts_blkOf _ hc]

section
variable {Γ U : Type} [AddCommGroup Γ] [Fintype Γ] [AddCommGroup U] [Fintype U]
omit [Fintype Γ] in
theorem padsOf_congr {u v : Pairs N Γ} (h : ∀ a b, a < b ∧ a ∉ C ∧ b ∉ C → u a b = v a b) : padsOf (A \ C) u = padsOf (A \ C) v := by
  funext j
  simp only [padsOf_apply]
  split_ifs with hj
  · congr 1 <;> refine sum_congr rfl fun i hi => ?_ <;> split_ifs with c
    exacts [h _ _ ⟨c, (mem_sdiff.1 hj).2, (mem_sdiff.1 hi).2⟩, rfl, h _ _ ⟨c, (mem_sdiff.1 hi).2, (mem_sdiff.1 hj).2⟩, rfl]
  · rfl
theorem pads_law (hA : (A \ C).Nonempty) (f : U →+ Pairs N Γ)
    (onto : ∀ v : Pairs N Γ, ∃ u, ∀ a b, a < b ∧ a ∉ C ∧ b ∉ C → f u a b = v a b) :
    (unif U).map (fun u => padsOf (A \ C) (f u)) = Layer.fill (A \ C) 0 := by
  have : ((padsOf (A \ C)).comp f).range = Layer.zeroSum Γ (A \ C) := by
    rw [← padsOf_range hA]
    ext p
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨f u, rfl⟩
    · rintro ⟨v, rfl⟩; obtain ⟨u, hu⟩ := onto v; exact ⟨u, padsOf_congr hu⟩
  rw [← padsOf_law hA, Layer.map_unif_range _ _ (padsOf_range hA), ← Layer.map_unif_range _ _ this]; rfl
end

theorem pads_one (hA : (A \ C).Nonempty) : Sim (fun u p => p = padsOf (A \ C) (conv1 u))
    (sample (unif (Hon C → Blk N))) (sample (Layer.fill (A \ C) 0)) := by
  rw [← pads_law hA (AddMonoidHom.mk' conv1 fun u v => by funext a b c; exact congrFun (congrFun (congrFun ((streams C).map_add u v) a) b) c)
    fun v => ⟨fun x => blkOf N fun c => (ofFn (v x.1.1 x.1.2)).getD c 0, fun a b h => funext fun c =>
      (streamOf_blkOf (fun a b c => (ofFn (v a b)).getD c 0) h (by omega)).trans (getD_fin _ _)⟩]
  exact Sim.image _ _
theorem pads_two (hA : (A \ C).Nonempty) : Sim (fun u p => p = padsOf (A \ C) (conv2 u))
    (sample (unif (Hon C → Blk N))) (sample (Layer.fill (A \ C) 0)) := by
  rw [← pads_law hA (AddMonoidHom.mk' conv2 fun u v => by
      funext a b
      have := congrFun (congrFun ((streams C).map_add u v) a) b
      exact Prod.ext (funext fun c => congrFun this _) (funext fun c => congrFun this _))
    fun v => ⟨fun x => blkOf N fun c => (ofFn (v x.1.1 x.1.2).1 ++ ofFn (v x.1.1 x.1.2).2).getD c 0, fun a b h => Prod.ext
      (funext fun c => (streamOf_blkOf (fun a b c => (ofFn (v a b).1 ++ ofFn (v a b).2).getD c 0) h (by omega)).trans (getD_left _ _ _))
      (funext fun c => (streamOf_blkOf (fun a b c => (ofFn (v a b).1 ++ ofFn (v a b).2).getD c 0) h (by omega)).trans
        ((getD_right (n := 5 * 256) _ _ _).trans (getD_fin _ _)))⟩]
  exact Sim.image _ _
/-- Two families of messages of round 3 that agree on what is sent for the signers `S`. -/
def Agree (S : List (Fin N)) (p p' : Fin N → Third N) : Prop := ∀ j, (p j).1 = (p' j).1 ∧ ∀ i ∈ S, (p j).2 i = (p' j).2 i
/-- The part of a message of round 3 for the holders outside `S`. -/
def outside (S : List (Fin N)) (x : Third N) : Third N := (0, fun i => if i ∈ S then 0 else x.2 i)
theorem of_flat {S : List (Fin N)} {x : Third N} {v : ℕ → Fq} (h : ∀ c < 640 + 11 * S.length, v c = (Third.flat S x).getD c 0) :
    Third.of S v + outside S x = x := by
  refine Prod.ext (funext fun c => ?_) (funext fun i => ?_)
  · exact (add_zero _).trans ((h c (by omega)).trans (getD_left _ _ _))
  · simp only [Third.of, outside, elemsAt, Prod.snd_add, Pi.add_apply]
    split_ifs with c
    · have lt := List.idxOf_lt_length_of_mem c
      refine (add_zero _).trans ((congrArg elem (funext fun b => ?_)).trans (elem_coords _))
      rw [h _ (by omega), Third.flat, add_assoc, getD_right, flatF_get S x.2 ⟨_, lt⟩ b]
      simp
    · exact zero_add _
theorem pads_three (hA : (A \ C).Nonempty) {S : List (Fin N)} (nd : S.Nodup) :
    Sim (fun u p => Agree S p (padsOf (A \ C) (conv3 S u))) (sample (unif (Hon C → Blk N))) (sample (Layer.fill (A \ C) 0)) := by
  have len : S.length ≤ N := by simpa using nd.length_le_card
  let f : (Hon C → Blk N) × Pairs N (Third N) →+ Pairs N (Third N) :=
    AddMonoidHom.mk' (fun x a b => conv3 S x.1 a b + outside S (x.2 a b)) fun x y => by
      funext a b
      have e : streamOf (x.1 + y.1) a b = streamOf x.1 a b + streamOf y.1 a b := congrFun (congrFun ((streams C).map_add x.1 y.1) a) b
      refine Prod.ext (funext fun c => ?_) (funext fun i => ?_)
      · simp only [conv3, Third.of, outside, Prod.fst_add, Pi.add_apply, e, add_zero, Pi.zero_apply]
      · simp only [conv3, Third.of, outside, elemsAt, Prod.fst_add, Prod.snd_add, Pi.add_apply, e]
        split_ifs
        · simp only [add_zero]; exact elem_add _ _
        · simp only [zero_add]
  have law := pads_law hA f fun v => ⟨(fun x => blkOf N fun c => (Third.flat S (v x.1.1 x.1.2)).getD c 0, v), fun a b h =>
    of_flat fun c hc => streamOf_blkOf (fun a b c => (Third.flat S (v a b)).getD c 0) h (by omega)⟩
  unfold Sim
  rw [Env.law_sample, Env.law_sample, ← law]
  refine .of_joint ((unif _).map fun x => (x.1, padsOf (A \ C) (f x))) ?_ (by rw [PMF.map_comp]; rfl) fun c hc => ?_
  · rw [PMF.map_comp]
    exact ext_mean fun g => by rw [mean_map, mean_unif_prod]; exact mean_congr _ fun a _ => mean_const _ (g a)
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    intro j
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [padsOf_apply, f, AddMonoidHom.mk'_apply, outside, apply_ite Prod.fst, Prod.fst_sub, Prod.fst_sum, Prod.fst_add, add_zero]
    · simp only [padsOf_apply, f, AddMonoidHom.mk'_apply, outside, apply_ite Prod.snd, Prod.snd_sub, Prod.snd_sum, Prod.snd_add,
        ite_apply, Pi.sub_apply, Finset.sum_apply, Pi.add_apply, if_pos hi, add_zero]
theorem seed_law : (unif Head).map seedOf = unif F11 := by
  have add (x y : Head) : seedOf (x + y) = seedOf x + seedOf y := by unfold seedOf; rw [← elem_add]; rfl
  have onto : Surjective seedOf := fun y => ⟨fun c => if h : c.val < 11 then coords y ⟨c, h⟩ else 0, by
    unfold seedOf
    refine (congrArg elem (funext fun b => ?_)).trans (elem_coords y)
    exact dif_pos b.2⟩
  exact Layer.map_unif_onto (AddMonoidHom.mk' seedOf add) onto
end Refine.GyreHelped
