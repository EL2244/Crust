import Frm.ConAlone
import Frm.ConBadReset
namespace Frm.Con
open Skel Skel.Dist Comp Classical Frm.Lss Lean.Grind Frm.Sig Arith
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [Field K] {pt : Pt → K} (hp : Points pt) {cor : Pt → Bool} {d : Nat}

theorem shamir_mass [Mod K X] {gen : Dist X} {pub : X → Y} {uX : List X} (hg : gen.mass = 1) (hX : uX ≠ []) :
    (linDeal gen pub uX (powers pt) (List.range d) fun _ => 1).mass = 1 :=
  mass_bind_supp hg fun _ _ => (Unif.map_mass _ _).trans (@prodF_mass _ _ (fun _ _ => propDecidable _) _ _ (fun _ => mass_unif hX) _)
include hp
theorem shamir_key [Mod K X] {gen : Dist X} {pub : X → Y} {uX : List X} {W : List Pt} (ho : (tOf cor (d + 1)).ok W) {k}
    (hk : (linDeal gen pub uX (powers pt) (List.range d) fun _ => 1).Supp k) :
    pub (msum K W fun i => smul (lagrange pt W i) (k.2 i)) = k.1 := by
  obtain ⟨x, -, hk⟩ := supp_bind hk
  obtain ⟨c, -, rfl⟩ := supp_map hk
  exact congrArg pub (shamir_sum (hp.weights cor d W ho).2 c x)

/-- **Two nonces on Shamir shares of degree d run**: each set of more than d parties signs, with Lagrange weights. -/
theorem twoNonce_runs_shamir [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (bind) {uY : List HY} {W : List Pt} (m : In)
    (hX : S.uX ≠ []) (hY : uY ≠ []) (hg : S.gen.mass = 1) (ho : (tOf cor (d + 1)).ok W) :
    ((run2 S bind (lagrange pt) (tOf cor (d + 1)) W m).out (real (twoNonce S bind (lagrange pt)) (tOf cor (d + 1))
      (linDeal S.gen S.φ S.uX (powers pt) (List.range d) fun _ => 1) uY).sys).Pr id = 1 :=
  twoNonce_runs S bind _ _ W m _ uY hX hY ho ho.1 (shamir_mass hg hX) fun _ hk => shamir_key hp ho hk

/-- **A reset breaks FROST2 for Schnorr signatures** over a finite field, d + 1 of N on Shamir shares, with the d parties of C
corrupt and separate inputs of H for the challenge and for the factor. -/
theorem Bad.reset_schnorr [FinT K] [Mod K Y] (g : Y) {C : List Pt} {i : Pt} (hn : (i :: C).Nodup) (hC : ∀ j, cor j = true ↔ j ∈ C)
    {m₁ m₂ m₃ m : In} (n : [m₁, m₂, m₃, m].Nodup) :
    let S : Sigma K K Y In ((Y × Y × In) ⊕ (Y × List Pt × In × (Pt → Y × Y))) K :=
      schnorr (unif (univ K)) (univ K) id g fun y r m => .inl (y, r, m)
    let b := fun y W m B => .inr (y, W, m, B)
    let P := tOf cor (C.length + 1)
    1 - 2 * (1 / (card K : Nat)) ≤ forge P true (fun y => S.vf (Pt := Pt) (.key y))
      (Bad.resettable (Bad.frost2 S b (lagrange pt)) P
        (linDeal S.gen S.φ S.uX (powers pt) (List.range C.length) fun _ => 1) (univ K))
      (Bad.thrice S b (lagrange pt) i C m₁ m₂ m₃ m) := by
  intro S b P
  have hu : univ K ≠ [] := fun e => by have := mem_univ (0 : K); rw [e] at this; cases this
  have ok : P.ok (i :: C) := ⟨hn, Nat.le_refl _⟩
  have hon : ∀ j, j ∉ C → P.cor j = false := fun j h => Bool.eq_false_iff.2 fun e => h ((hC j).1 e)
  refine Bad.reset_forges S _ b _ P _ hu hu (shamir_mass (mass_unif hu) hu) (fun k hk => (shamir_key hp ok hk).symm) ok
    (hon i (List.nodup_cons.1 hn).1) (fun j h => (hC j).2 h) (fun W o => byContradiction fun z => ?_) n
    (fun c => point_le (fun h => h = c) fun a b x y => x.trans y.symm)
    (fun _ _ _ _ _ h => by cases h; rfl) (fun _ _ _ _ _ h => by cases h; rfl) fun _ _ _ _ _ _ h => nomatch h
  have := Late.len_le (m := C) o.1 fun j hj => byContradiction fun e => z ⟨j, hj, hon j e⟩
  have := o.2; omega

end Frm.Con
