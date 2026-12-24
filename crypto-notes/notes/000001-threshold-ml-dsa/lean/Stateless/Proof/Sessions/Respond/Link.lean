import Stateless.Proof.Sessions.Respond.Steps
import Stateless.Proof.Sessions.Tags
/-! # The simulator's values agree with the true ones where a settled session reads them

The true values with the simulator's check (`simValues`) and the simulator's values from its tables (`listedValues`)
meet `Reads.Agree` on every session that passed step 5 and is covered. The link rests on one sum: the total of an attempt
is the sum of the four pieces' parts and the public shift, so the part of the lacking piece is the total less the shift and
the other three parts. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-! ## Polynomials -/

theorem low_polys (x : Vec 5 Fq) (y : Vec 6 Fq) : (polys x y).low = y := by
  funext k; simp only [Polys.low, polys]
  exact congrArg y (finProdFinEquiv.apply_symm_apply k)

theorem resp_polys (x : Vec 5 Fq) (y : Vec 6 Fq) : (polys x y).resp = x := by
  funext k; simp only [Polys.resp, polys]
  exact congrArg x (finProdFinEquiv.apply_symm_apply k)

theorem polys_add (x x' : Vec 5 Fq) (y y' : Vec 6 Fq) : polys (x + x') (y + y') = polys x y + polys x' y' := by
  funext p k; cases p <;> rfl

theorem polys_zero : polys 0 0 = 0 := by
  funext p k; cases p <;> rfl

theorem polys_sum {ι : Type} (s : Finset ι) (x : ι → Vec 5 Fq) (y : ι → Vec 6 Fq) :
    polys (∑ j ∈ s, x j) (∑ j ∈ s, y j) = ∑ j ∈ s, polys (x j) (y j) := by
  induction s using Finset.induction_on with
  | empty => simp [polys_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, sum_insert ha, polys_add, ih]

theorem polys_isRight {x : Vec 5 Fq} {y : Vec 6 Fq} {p : Poly} (hp : p.isRight) :
    ∃ q, p = .inr q ∧ polys x y p = fun k => y (finProdFinEquiv (q, k)) := by
  cases p with
  | inl q => simp at hp
  | inr q => exact ⟨q, rfl, rfl⟩

/-! ## The total is the sum of the parts and the shift -/

theorem sum_keyOf (n : Named) (J : Party) (s : Pair) : ∑ W, keyOf n J s W = (modq s.1, modq s.2) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J), keyOf, update_self,
    Finset.sum_congr rfl fun W hW => update_of_ne (Finset.ne_of_mem_erase hW) _ _, sub_add_cancel]

theorem total_eq_sum (H : Bytes → Out) (A : Mat) (s : Pair) (key : Party → KeyPiece) (F : Pieces)
    (κ : Party → Party → TagKey) (mu : Bytes) (i : Item) (hk : ∑ W, key W = (modq s.1, modq s.2)) :
    (trueValues H A s key F κ mu).total i = ∑ W, (trueValues H A s key F κ mu).part W i +
      polys 0 (fun k => ((shiftOf A (gOf (F (label mu) i.1).1) k).val : Fq)) := by
  simp only [trueValues, partOf, trueView, viewOf, itemPart, keyPart]
  generalize cOf H mu _ = c
  rw [Finset.sum_add_distrib, ← polys_sum, ← polys_sum, ← polys_add, ← polys_add]
  have h1 : ∑ W, (8 • scale c (key W).1 : Vec 5 Fq) = 8 • scale c (modq s.1) := by
    rw [← Finset.smul_sum, ← scale_sum, ← Prod.fst_sum, hk]
  have h2 : ∑ W, (-(16 • scale c (key W).2) : Vec 6 Fq) = -(16 • scale c (modq s.2)) := by
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum, ← scale_sum, ← Prod.snd_sum, hk]
  rw [h1, h2]
  refine congrArg₂ polys ?_ ?_
  · funext k; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, add_zero]
  · funext k; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring

/-! ## The fields of the two families of values -/
section Fields
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (key : Party → KeyPiece) (F : Pieces) (n : Named)
  (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag) (st : SimState) (mu : Bytes)

theorem sv_w1 (i : Item) : (simValues H A s J key F n U Hd mu).w1 i = (trueView H A s F mu i).1 := rfl
theorem sv_g (ν : Index) : (simValues H A s J key F n U Hd mu).g ν = gOf (F (label mu) ν).1 := rfl
theorem sv_total (i : Item) :
    (simValues H A s J key F n U Hd mu).total i = polys (trueView H A s F mu i).2.2 (trueView H A s F mu i).2.1 := rfl
theorem sv_part (W : Party) (i : Item) :
    (simValues H A s J key F n U Hd mu).part W i = partOf A key F mu (cOf H mu (trueView H A s F mu i).1) W i := rfl
theorem sv_opens (W : Party) (i : Item) : (simValues H A s J key F n U Hd mu).opens W i =
    (dither ((F (label mu) i.1).1 W), maskOf ((F (label mu) i.1).2 i.2 W)) := rfl
theorem sv_tag (P W : Party) (i : Item) (ps : Finset Poly) : (simValues H A s J key F n U Hd mu).tag P W i ps =
    expectedTag (n.tagKey P W) (label mu) i (cOf H mu (trueView H A s F mu i).1) ps
      ((simValues H A s J key F n U Hd mu).part W i) := rfl
theorem sv_ok (P W : Party) (i : Item) (cl : Claim) : (simValues H A s J key F n U Hd mu).ok P W i cl ↔
    if P = J then (∀ p ∈ cl.ps, cl.val p = (simValues H A s J key F n U Hd mu).part W i p) ∧
      cl.tag = heldSum U Hd W (label mu) i (cOf H mu ((simValues H A s J key F n U Hd mu).w1 i)) cl.ps
    else cl.tag = expectedTag (n.tagKey P W) (label mu) i (cOf H mu (trueView H A s F mu i).1) cl.ps cl.val := Iff.rfl

theorem lv_w1 (i : Item) : (listedValues H A J n U st mu).w1 i = (st.shown (label mu) i).elim 0 fun y => y.1.1 := rfl
theorem lv_g (ν : Index) : (listedValues H A J n U st mu).g ν = (st.g (label mu) ν).getD 0 := rfl
theorem lv_total (i : Item) : (listedValues H A J n U st mu).total i =
    (st.shown (label mu) i).elim 0 fun y => polys (y.2.1.getD 0) y.1.2 := rfl
theorem lv_part (W : Party) (i : Item) : (listedValues H A J n U st mu).part W i =
    if W = J then (listedValues H A J n U st mu).total i -
      polys 0 (fun k => ((shiftOf A ((listedValues H A J n U st mu).g i.1) k).val : Fq)) -
      ∑ j ∈ univ.erase J, partOf A n.key n.pieces mu (cOf H mu ((listedValues H A J n U st mu).w1 i)) j i
    else partOf A n.key n.pieces mu (cOf H mu ((listedValues H A J n U st mu).w1 i)) W i := rfl
theorem lv_opens (W : Party) (i : Item) : (listedValues H A J n U st mu).opens W i =
    if W = J then ((st.shown (label mu) i).bind fun y => y.2.2).elim 0 fun r => (r.1, maskOf r.2)
    else (dither ((n.pieces (label mu) i.1).1 W), maskOf ((n.pieces (label mu) i.1).2 i.2 W)) := rfl
theorem lv_tag (P W : Party) (i : Item) (ps : Finset Poly) : (listedValues H A J n U st mu).tag P W i ps =
    expectedTag (n.tagKey P W) (label mu) i (cOf H mu ((listedValues H A J n U st mu).w1 i)) ps
      ((listedValues H A J n U st mu).part W i) := rfl
theorem lv_ok (P W : Party) (i : Item) (cl : Claim) : (listedValues H A J n U st mu).ok P W i cl ↔
    if P = J then (∀ p ∈ cl.ps, cl.val p = (listedValues H A J n U st mu).part W i p) ∧
      cl.tag = ∑ p ∈ cl.ps, ((st.held (label mu) (maskAt i p)).getD 0 W p +
        ∑ k, (cOf H mu ((listedValues H A J n U st mu).w1 i) k : Fq) • U W p k)
    else cl.tag = expectedTag (n.tagKey P W) (label mu) i (cOf H mu ((listedValues H A J n U st mu).w1 i)) cl.ps cl.val :=
  Iff.rfl
end Fields

/-! ## The predicates of the reads on the true values -/
section Truth
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {key : Party → KeyPiece} {F : Pieces} {n : Named}
  {U : Party → Poly → Fin 256 → Tag} {Hd : Dig → Party → Item → Poly → Tag} {pk : PK} {S : Session}

theorem lowP_sim (i : Item) : Reads.LowP H pk (image A s) S (simValues H A s J key F n U Hd (muOf H pk S.msg)) i ↔
    LowPass H A s F (muOf H pk S.msg) i := by
  simp only [Reads.LowP, chal, sv_w1, sv_total, low_polys, LowPass]

theorem respP_sim (i : Item) : Reads.RespP (simValues H A s J key F n U Hd (muOf H pk S.msg)) i ↔
    RespPass H A s F (muOf H pk S.msg) i := by
  simp only [Reads.RespP, sv_total, resp_polys, RespPass]

theorem starP_sim (i : Item) : Reads.StarP H pk (image A s) S (simValues H A s J key F n U Hd (muOf H pk S.msg)) i ↔
    IsStar H A s F (muOf H pk S.msg) i := by
  simp only [Reads.StarP, lowP_sim, IsStar, NoneBefore, LowPass]

theorem signsP_sim (i : Item) : Reads.SignsP H pk (image A s) S (simValues H A s J key F n U Hd (muOf H pk S.msg)) i ↔
    Signs H A s F (muOf H pk S.msg) i := by
  simp only [Reads.SignsP, starP_sim, respP_sim, Signs, IsStar, Passes, RespPass, LowPass, and_assoc]

theorem lowerFailP_sim (ν : Index) :
    Reads.LowerFailP H pk (image A s) S (simValues H A s J key F n U Hd (muOf H pk S.msg)) ν ↔
      LowerFail H A s F (muOf H pk S.msg) ν := by
  simp only [Reads.LowerFailP, signsP_sim, LowerFail, NonceFails]

theorem factsP_sim : Reads.FactsP H pk (image A s) S (simValues H A s J key F n U Hd (muOf H pk S.msg)) ↔
    FactsTrue H A s pk F S := by
  simp only [Reads.FactsP, lowP_sim, signsP_sim, FactsTrue, NonceFails]

theorem trueFactP_sim (f : Fact) :
    Reads.TrueFactP H pk (image A s) S (simValues H A s J key F n U Hd (muOf H pk S.msg)) f ↔
      TrueFact H A s F (muOf H pk S.msg) f := by
  cases f <;> simp only [Reads.TrueFactP, TrueFact, lowP_sim, signsP_sim, NonceFails]

theorem okTrue_sim (mu : Bytes) : Reads.OkTrue (simValues H A s J key F n U Hd mu) J := by
  intro i W cl h
  rw [sv_ok, if_pos rfl] at h
  exact h.1
end Truth

/-! ## The simulator's values agree on a covered session -/
section Agree
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {U : Party → Poly → Fin 256 → Tag}
  {Hd : Dig → Party → Item → Poly → Tag} {pk : PK} {S : Session} {st : SimState} {L : Listed.State}

theorem shown_of_covered (hT : Tables H A s J (piecesOf n J own) Hd st L) (hC : Covered H pk Hd st L S) {i : Item}
    (hi : S.Lists i) :
    st.shown (label (muOf H pk S.msg)) i = some (trueShown H A s (piecesOf n J own) (muOf H pk S.msg) J i) := by
  rw [hT.2.2.1, ofFn_label_muOf, if_pos (hC.2 i hi)]

theorem g_of_covered (hT : Tables H A s J (piecesOf n J own) Hd st L) (hC : Covered H pk Hd st L S) {i : Item}
    (hi : S.Lists i) :
    st.g (label (muOf H pk S.msg)) i.1 = some (gOf (piecesOf n J own (label (muOf H pk S.msg)) i.1).1) := by
  obtain ⟨r, hr, -⟩ := hC.2 i hi
  rw [hT.2.1, ofFn_label_muOf, show L.nonces (muOf H pk S.msg, (i.1 : ℕ)) = some r from hr]; rfl

theorem piecesOf_fst_ne {W : Party} (hW : W ≠ J) (l : Dig) (ν : Index) :
    (piecesOf n J own l ν).1 W = (n.pieces l ν).1 W := by
  simp only [piecesOf]; exact update_of_ne hW _ _

theorem piecesOf_snd_ne {W : Party} (hW : W ≠ J) (l : Dig) (ν a : Index) :
    (piecesOf n J own l ν).2 a W = (n.pieces l ν).2 a W := by
  simp only [piecesOf]; exact update_of_ne hW _ _

theorem sub_of_eq_add {G : Type} [AddCommGroup G] {a b c d : G} (h : a = b + c + d) : b = a - d - c := by
  rw [h]; abel

theorem part_piecesOf {W : Party} (hW : W ≠ J) (mu : Bytes) (c : Fin 256 → ℤ) (i : Item) :
    partOf A (keyOf n J s) (piecesOf n J own) mu c W i = partOf A n.key n.pieces mu c W i := by
  simp only [partOf, piecesOf, keyOf, update_of_ne hW]

theorem agree_sim (hT : Tables H A s J (piecesOf n J own) Hd st L) (hC : Covered H pk Hd st L S) :
    Reads.Agree H pk (image A s) J S
      (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd (muOf H pk S.msg))
      (listedValues H A J n U st (muOf H pk S.msg)) := by
  set mu := muOf H pk S.msg with hmu
  set V := simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd mu
  set V' := listedValues H A J n U st mu
  have hsh : ∀ i, S.Lists i → st.shown (label mu) i = some (trueShown H A s (piecesOf n J own) mu J i) :=
    fun i hi => shown_of_covered hT hC hi
  have hw : ∀ i, S.Lists i → V'.w1 i = V.w1 i := fun i hi => by
    rw [lv_w1, hsh i hi, sv_w1]; rfl
  have hg : ∀ i, S.Lists i → V'.g i.1 = V.g i.1 := fun i hi => by
    rw [lv_g, g_of_covered hT hC hi, sv_g]; rfl
  have hknown : ∀ i, S.Lists i → ∀ W, W ≠ J → partOf A n.key n.pieces mu (cOf H mu (V'.w1 i)) W i = V.part W i :=
    fun i hi W hW => by rw [sv_part, hw i hi, ← part_piecesOf hW]; rfl
  have htot : ∀ i, S.Lists i → ∀ p, (p.isRight ∨ Reads.StarP H pk (image A s) S V i) → V'.total i p = V.total i p := by
    intro i hi p hp
    rw [lv_total, hsh i hi, sv_total]
    rcases hp with hp | hp
    · obtain ⟨q, rfl, -⟩ := polys_isRight (x := 0) (y := 0) hp
      rfl
    · rw [starP_sim, ← hmu] at hp
      simp only [Option.elim, trueShown]
      rw [if_pos hp]; rfl
  have hpart : ∀ i, S.Lists i → ∀ W p, (W ≠ J ∨ p.isRight ∨ Reads.StarP H pk (image A s) S V i) →
      V'.part W i p = V.part W i p := by
    intro i hi W p hp
    by_cases hW : W = J
    · subst W
      have hp' : p.isRight ∨ Reads.StarP H pk (image A s) S V i := hp.resolve_left (not_not.2 rfl)
      have hV : V.part J i = V.total i - polys 0 (fun k => ((shiftOf A (V.g i.1) k).val : Fq)) -
          ∑ j ∈ univ.erase J, V.part j i := by
        have e := total_eq_sum H A s (keyOf n J s) (piecesOf n J own) n.tagKey mu i (sum_keyOf n J s)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J)] at e
        exact sub_of_eq_add e
      rw [hV, lv_part, if_pos rfl, hg i hi]
      simp only [Pi.sub_apply, Finset.sum_apply]
      rw [htot i hi p hp', Finset.sum_congr rfl fun j hj => congrFun (hknown i hi j (Finset.ne_of_mem_erase hj)) p]
    · rw [lv_part, if_neg hW, hknown i hi W hW]
  refine ⟨hw, hg, htot, hpart, ?_, ?_, ?_⟩
  · intro i hi P W cl hW
    rw [lv_ok, sv_ok]
    split_ifs with hP
    · have hh : ∀ p, (st.held (label mu) (maskAt i p)).getD 0 W p = Hd (label mu) W (maskAt i p) p := fun p => by
        rw [show st.held (label mu) (maskAt i p) = some (hdAt Hd (label mu) (maskAt i p)) from
          hC.1 (maskAt i p) ⟨i, p, hi, rfl⟩, Option.getD_some]; rfl
      rw [hw i hi]
      simp only [hh]
      refine and_congr (forall_congr' fun p => forall_congr' fun _ => ?_) Iff.rfl
      rw [hpart i hi W p (Or.inl hW)]
    · rw [hw i hi]; rfl
  · intro i hi P W ps _ hps
    rw [lv_tag, sv_tag, hw i hi]
    simp only [expectedTag]
    exact Finset.sum_congr rfl fun p hp => by rw [hps p hp]; rfl
  · intro i hi W hW
    rw [lv_opens, sv_opens]
    by_cases hWJ : W = J
    · subst W
      rw [if_pos rfl, hsh i hi]
      have hS : Signs H A s (piecesOf n J own) mu i ∧ LowerFail H A s (piecesOf n J own) mu i.1 := by
        rcases hW with h | ⟨h1, h2⟩
        · exact absurd rfl h
        · exact ⟨(signsP_sim i).1 h1, (lowerFailP_sim i.1).1 h2⟩
      simp only [trueShown, Option.bind_some]
      rw [if_pos hS]; rfl
    · rw [if_neg hWJ, piecesOf_fst_ne hWJ, piecesOf_snd_ne hWJ]
end Agree
end Stateless.Sessions
