import Frm.LssMut
import Frm.QuoLss
namespace Frm.Quo
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O}
  {quo : List Pt → List Pt → Prop}

noncomputable def sysQ (S : Par Pt R K) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) : Step (Lss.RS Pt R Unit L X O Unit)
    (BH Pt L X O ⊕ QA Pt R L X O (DN Pt X ⊕ Empty)) (BB Unit O ⊕ Lss.EC Pt R L X O (Option (R → X) ⊕ Empty)) :=
  two (wrap (paH S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor)))
    (onAdv (take Unit S B quo) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor))
      (both (onAdv (dlN Unit S B.cor 0) (cH Pt 0) cA) tgA))
theorem sysQ_eq : (engine (L := L) S B quo ((deal S B.cor 0).on (const Pt 0))).sys.step = sysQ S B quo := by
  funext s q
  rcases q with q | (q | ((q | q) | q)) <;> rfl
/-- **The honest shares of a quorum have to determine the value.** If a sharing of v ≠ 0 vanishes on the rows of the honest
members H of a quorum V, delivery by V gives v on a source of zeros, and every simulator errs by 1. -/
theorem enough_needed {δ : Rat} (h0 : B.x0 = 0) {r : Req Pt L X O} {H V : List Pt} (ok : May K B r H) {i : Pt} (hi : i ∈ H)
    (hV : i ∈ V) (hs : V ⊆ r.W) (hq : quo r.W V) (hH : ∀ j ∈ V, B.cor j = false → j ∈ H) {e : Pt → R → O} {v : O} (hv : v ≠ 0)
    (hQ : S.Quorum (fun _ => false) (· = V)) (hW : ∀ j ∈ V, S.com j = S.com i) (hc : S.Code (S.com i) V e v)
    (he : ∀ j ∈ H, e j = fun _ => 0) {τ}
    (h : Realizes δ (engine (L := L) S B quo ((deal S B.cor B.x0).on (const Pt B.x0))) τ ((Late.qbox B quo).on (const Pt B.x0))) :
    1 ≤ δ := by
  obtain ⟨⟨ps, u, T⟩, a, run⟩ := all_ask (S := S) B.cor ok (onAdv (take Unit S B quo)
    (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor)) (both (onAdv (dlN Unit S B.cor 0) (cH Pt 0) cA) tgA))
  have tg : ∀ j ∈ V.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T := fun j m => by
    cases c : B.cor j with
    | true => exact .inl rfl
    | false => have := hH j (List.mem_filter.1 m).1 c; rw [he j this]; exact .inr (a j this).1
  have ts : B.cor i = false ∧ (r, e i) ∈ (ps i).own ∧ Tests S quo i r V e :=
    ⟨(ok.1 i hi).1, by rw [he i hi]; exact (a i hi).2, hV, hs, hq, v, hc⟩
  have fin : ((thenTest (askThen H r [(i, r, V, e)]) (.get i r) (isOther 0)).run (sysQ S B quo)
      ((fun _ => {}), (((fun _ => none, fun _ => none), ()), []))).E (fun x => ind x.1) = 1 := by
    rw [thenTest, askThen, E_run_bind, E_run_bind, sysQ, run]
    simp only [List.map_cons, List.map_nil, calls, E_ask, E_ret, two, onAdv, wrap, take, paH, onCall, who, E_map, E_run_map, if_pos ts,
      E_bothR, E_checkEach, eq_true tg, decide_true, if_true, put_self, value_eq hQ hW hc]
    simp [lookup, isOther, hv]
  refine Rat.le_trans (le_of_eq' ?_) (false_le_q h (askThen H r [(i, r, V, e)]) i r)
  rw [h0, E_out, sysQ_eq, ok.2.2.2.zero]
  exact ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans
    ((E_pure _ _).trans fin)))))).symm
/-- **Delivery by a quorum with at most f honest members realizes nothing** for Shamir shares of degree f. -/
theorem shamir_few {F : Type} [Field F] [Mod F X] [Mod F O] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → F}
    {bad : Nat → List Pt} {δ : Rat} (h0 : B.x0 = 0) (hu : ∀ i, inv i * pt i = 1)
    (hd : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {r : Req Pt L X O} {V : List Pt} {c : Nat} (hn : V.Nodup)
    (hW : ∀ j ∈ V, com j = c) (hl : deg c + 1 ≤ V.length) (hs : V ⊆ r.W) (hV : quo r.W V) (hq : B.Q r.W) (ha : B.adm r.G r.fn)
    (hr : Lin F r.G r.fn) {v : O} (hv : v ≠ 0) {i : Pt} (hi : i ∈ V) (hc : B.cor i = false)
    (few : (V.filter fun j => !B.cor j).length ≤ deg c) {τ}
    (h : Realizes δ (engine (L := L) (shamir com deg pt inv bad) B quo
      ((deal (shamir com deg pt inv bad) B.cor B.x0).on (const Pt B.x0))) τ ((Late.qbox B quo).on (const Pt B.x0))) : 1 ≤ δ :=
  have mem : ∀ j ∈ V, B.cor j = false → j ∈ V.filter fun j => !B.cor j := fun j m x => List.mem_filter.2 ⟨m, by simp [x]⟩
  enough_needed h0 ⟨fun j m => ⟨by simpa using (List.mem_filter.1 m).2, hs (List.mem_filter.1 m).1⟩, hq, ha, hr⟩ (mem i hi hc) hi hs hV
    mem hv (all_recover hd hn hW hl) (fun j m => (hW j m).trans (hW i hi).symm)
    (through_code _ (by rw [show (shamir com deg pt inv bad).com i = c from hW i hi]; exact few) _ v)
    (fun _ m => through_zero hu m v) h

end Frm.Quo
