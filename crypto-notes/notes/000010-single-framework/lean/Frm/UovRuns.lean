import Frm.UovMore
import Frm.RunLiveEx
namespace Frm.Oil
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Key Frm.Live Arith
variable {K Key Pk Sa Vn U V J Pt In A' C' : Type} [CommRing K] [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]

/-- Verify salt and vector, as delivered to the first party in rounds 2 and 3, under the public key. -/
noncomputable def check (S : Oil K Key Pk Sa Vn U V J) (m : In) :
    (Pk ⊕ List Pt) ⊕ Bool → List (List (Option (Sa × V))) → Prog (In × Sa) (J → K) Bool
  | .inl pk, [_, some a :: _, some b :: _] => S.vf pk m (a.1, b.2)
  | _, _ => .ret false
/-- **Signing with an oil space completes in three rounds**: for each allowed set W with an honest member, on each complete layer
for linear maps, the delivered values are a valid signature, except with the error of the layer and the probability that the key
has no system of full rank. -/
theorem oil_complete {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok) {col} (hc : S.Inv col) (P : Pol Pt) {Q : List Pt → Prop} {W : List Pt}
    (ok : P.ok W) (q : Q W) (nd : W.Nodup) (hon : ∃ i ∈ W, P.cor i = false) (hs : S.salt.mass = 1)
    {uY : List (J → K)} (hY : uY ≠ []) {n g : Nat} (lt : g < n) (m : In) {δ : Rat}
    {R : Res (BH Pt (Lab Nat In) (MX Sa (J → V) V Key) (Sa × V)) (BB (Pk ⊕ List Pt) (Sa × V)) A' C'} {ρ}
    (c : Complete δ (linBox K P.cor Q) (stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n) R ρ) :
    let H := W.filter fun i => !P.cor i
    S.gen.Pr (fun k => decide (∃ v, S.Full k (S.vin v))) ≤ Ev.pr (scheme ((S.mayo col).prog K) P uY R)
      (((ρ.left _ _).right _ _).absorb (honestRun (setup H W (some g)) true H none g m 2 (S.check m))) + δ := by
  intro H
  have ne : H ≠ [] := let ⟨i, a, b⟩ := hon; List.ne_nil_of_mem (a := i) (by simp [H, a, b])
  have o : ∀ k x, Opens ((S.mayo col).prog K) P (linBox K P.cor Q) g m (recs ((S.alg Pt In).pub k, k) (.inr W, x)) W H := fun k x =>
    ⟨rfl, lin_reads _ _, rfl, ok, q, fun i => by simp [H], nd.filter _, ne,
      fun _ => ⟨fun _ _ r => ((Mod.zero_add (K := K) _).trans (Lss.smul_zero (K := K) r)).symm, fun _ _ _ => rfl⟩, fun vs => by
        have := (S.mayo col).prog_lin K (mayo_ok h col) (Pt := Pt) g [(S.alg Pt In).pub k, .inr W] m vs
        match vs with
        | [] | [_] | _ :: _ :: _ => exact this⟩
  refine Rat.le_trans ?_ (std_complete (Γ := (S.mayo col).prog K) c rfl lt (fun k x _ _ => o k x)
    (((S.mayo col).shape K).depth g · m) (.inl rfl) (S.check m) _ Ev.test_id)
  obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil ne
  simp only [alg, E_bind, E_map]
  refine E_mono _ fun k => Classical.byCases (p := ∃ v, S.Full k (S.vin v)) (fun f => le_of_eq' ?_) fun f => ?_
  rotate_left
  · simp only [f, decide_false, ind_false]; exact E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  refine (congrArg ind (decide_eq_true f)).trans ?_
  refine Eq.trans (opened_verifies (Pt := Pt) h hc hs hY (0, 0, 0, k) f g W m []).symm (E_congr _ fun x => ?_)
  simp only [e, trace, Mayo.prog, hbind, HP.prog, two, List.nil_append, List.cons_append, Prog.bind, E_ask, delivered, rows, if_true,
    List.head?, List.tail, List.map_cons, check, join, id, alg]
end Frm.Oil
