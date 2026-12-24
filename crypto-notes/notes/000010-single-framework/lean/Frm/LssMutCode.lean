import Frm.LssMut
import Frm.LssParity
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O}

/-- The party tests its own opening share and the tags, and combines the list with comb. -/
noncomputable def trusting (B : BoxPar Pt X O) (comb : List Pt → (Pt → R → O) → O) (s : Pt → St Pt R Pb L X O) :
    Dlv Pt R L X O → Prog (LH Pt R L X O) (LB Pb R X) (Bool × (Pt → St Pt R Pb L X O))
  | (i, r, e) => if B.cor i = false ∧ (r, e i) ∈ (s i).own then
      (inR (checkEach (fun j => (r, e j)) (r.W.filter (· ≠ i)))).map fun b =>
        (b, if b then put s i { s i with got := (r, comb r.W e) :: (s i).got } else s)
    else .ret (false, s)
/-- **The MPC layer without the test that the opening shares fit one sharing.** -/
noncomputable def untested (S : Par Pt R K) (B : BoxPar Pt X O) (comb : List Pt → (Pt → R → O) → O) (Y : Src Pt Pb (R → X) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) :=
  (⟨_, fun _ => {}, paH S B, trusting B comb⟩ : Proto _ _ _ _ _ _).on (Y.par (tags B.cor (Msg Pt R L X O)))
theorem code_needed {δ : Rat} (h0 : B.x0 = 0) {r : Req Pt L X O} {H : List Pt} (ok : May K B r H) {i : Pt} (hi : i ∈ H)
    (hH : ∀ j ∈ r.W, B.cor j = false → j ∈ H) {comb} {e : Pt → R → O} (hv : comb r.W e ≠ 0) (he : ∀ j ∈ H, e j = fun _ => 0) {τ}
    (h : Realizes δ (untested (L := L) S B comb ((deal S B.cor B.x0).on (const Pt B.x0))) τ ((box B).on (const Pt B.x0))) : 1 ≤ δ := by
  let ad := onAdv (trusting (L := L) B comb) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor))
    (both (onAdv (dlN Unit S B.cor 0) (cH Pt 0) cA) tgA)
  obtain ⟨⟨ps, u, T⟩, a, run⟩ := all_ask (S := S) B.cor ok ad
  have tg : ∀ j ∈ r.W.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T := fun j m => by
    cases c : B.cor j with
    | true => exact .inl rfl
    | false =>
      have := hH j (List.mem_filter.1 m).1 c
      rw [he j this]; exact .inr (a j this).1
  have ts : B.cor i = false ∧ (r, e i) ∈ (ps i).own := ⟨(ok.1 i hi).1, by rw [he i hi]; exact (a i hi).2⟩
  have fin : ((thenTest (askThen H r [(i, r, e)]) (.get i r) (isOther 0)).run
      (two (wrap (paH S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor))) ad)
      ((fun _ => {}), (((fun _ => none, fun _ => none), ()), []))).E (fun x => ind x.1) = 1 := by
    rw [thenTest, askThen, E_run_bind, E_run_bind, run]
    simp only [List.map_cons, List.map_nil, calls, E_ask, E_ret, two, ad, onAdv, wrap, trusting, paH, onCall, who, E_map, E_run_map,
      if_pos ts, E_bothR, E_checkEach, eq_true tg, decide_true, if_true, put_self]
    simp [lookup, isOther, hv]
  have st : (untested (L := L) S B comb ((deal S B.cor 0).on (const Pt 0))).sys.step =
      two (wrap (paH S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor))) ad := by
    funext s q
    rcases q with q | (q | ((q | q) | q)) <;> rfl
  refine Rat.le_trans (le_of_eq' ?_) (false_le h (askThen H r [(i, r, e)]) i r)
  rw [h0, E_out, st, ok.2.2.2.zero]
  exact ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans
    ((E_pure _ _).trans fin)))))).symm

variable {F : Type} [Field F] [Mod F X] [Mod F O] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → F} {bad : Nat → List Pt}
theorem lag_ne {W : List Pt} (h : Points pt inv W) {j : Pt} (hj : j ∈ W) : lag pt inv W 0 j ≠ 0 := by
  have a := vanish_ne (l := W.filter (· ≠ j)) (z := 0) h.unit fun c _ e => by
    have := h.unit c; have := Field.zero_ne_one (α := F); grind
  have b := vanish_ne (l := W.filter (· ≠ j)) (z := pt j) h.unit fun c hc e =>
    have k := List.mem_filter.1 hc; (by simpa using k.2 : c ≠ j) (h.inj c k.1 j hj e)
  unfold lag; grind
/-- **Shamir openings in which the receiver interpolates the list without a test realize nothing**, in a set of any size with a
corrupt member j: an honest member gets a false value. -/
theorem shamir_untested {δ : Rat} (h0 : B.x0 = 0) {r : Req Pt L X O} (hp : Points pt inv r.W) (hq : B.Q r.W) (ha : B.adm r.G r.fn)
    (hr : Lin F r.G r.fn) {v : O} (hv : v ≠ 0) {i j : Pt} (hi : i ∈ r.W) (ci : B.cor i = false) (hj : j ∈ r.W) (cj : B.cor j = true) {τ}
    (h : Realizes δ (untested (L := L) (shamir com deg pt inv bad) B
      (fun W e => msum F W fun b => Mod.smul (lag pt inv W 0 b) (e b b))
      ((deal (shamir com deg pt inv bad) B.cor B.x0).on (const Pt B.x0))) τ ((box B).on (const Pt B.x0))) : 1 ≤ δ := by
  have mem : ∀ k ∈ r.W, B.cor k = false → k ∈ r.W.filter fun k => !B.cor k := fun k m x => List.mem_filter.2 ⟨m, by simp [x]⟩
  refine code_needed h0 ⟨fun k m => ⟨by simpa using (List.mem_filter.1 m).2, (List.mem_filter.1 m).1⟩, hq, ha, hr⟩ (mem i hi ci) mem
    (e := fun k _ => Mod.smul (if k = j then (1 : F) else 0) v) (fun z => ?_) (fun k m => funext fun _ => ?_) h
  · simp only [← Mod.mul_smul] at z
    rw [← ksum_smul, ksum_one hp.nodup hj fun c _ ne => by rw [if_neg ne]; grind, if_pos rfl, Semiring.mul_one] at z
    exact (Mac.free_field _ _ z).elim (lag_ne hp hj) hv
  · rw [if_neg fun e : k = j => by have := (List.mem_filter.1 m).2; simp [e, cj] at this, Mod.zero_smul]

end Frm.Lss
