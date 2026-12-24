import Ml87.Glaze.Moulin.Proof.Engine.FormAlgTau
import Ml87.Glaze.Moulin.Proof.Engine.FormClaim
-- A copy of `Moulin.Proof.Engine.FormAlg`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {D : Scene G} {j : Party G} {a : Draws G} {m : Field G → O} {R : Slot G → O}

theorem map_add (D : Scene G) (w w' : Part G → O) : D.map (w + w') = D.map w + D.map w' :=
  funext (lineMap_add D w w')
theorem map_mul (D : Scene G) {u : O} (hu : In 128 u) (w : Part G → O) : D.map (u • w) = u • D.map w :=
  funext (lineMap_mul D hu w)
theorem tau_congr {y y' : Relation G → O} (h : ∀ l, Cong l.mod (y l) (y' l)) : tau y = tau y' := tau_cong h
theorem tau_eq (D : Scene G) (x : FirstDraws G) (hx : ∀ c, x.e (.cl c) = 0) (X zk : Fin 86 → O) (ym : Fin 3 → Fin 256 → ℤ)
    (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O) (u : Field G → O) (g mask : Fin 2 → O) (mw : Part G → O) (me : Relation G → O)
    (c : Coin3) :
    let γ := challenge c; let zl := γ • (g - own x) + mask
    tau (D.map (withLk mask (coverW (zk - γ • X) mw)) + withKo mask (coverE (zk - γ • X) me - γ • D.b (padded u 0))) =
      tau (D.map (withLk zl (coverW zk (mw + γ • x.w))) + withKo zl (coverE zk (me + γ • x.e)) -
        γ • D.b (fields (D.first (full x X ym cu gm) (padded u 0)) (koOwn D x g) (clOwn D x g ym gm))) :=
  tau_form D x X ym cu gm u g hx zk mask mw me c

theorem ko_eq (h : Read D j a m R) (g : Fin 2 → O) (r : Fin 1) :
    Cong QK (koOwn D (a.sec j) g r) (ko D R (cross R a.b + g) r) := ko_cong h g r
theorem third_eq (h : Read D j a m R) (g : Fin 2 → O) (u : Fin 192 → Cell → Fq) (pm : Fin 192 → O) :
    let x := a.sec j; let val := D.values (shares D x) R
    D.third j (fun p => D.J (x.w .sk) (fun r => keyed x g (.lk r)) p - ow D x p + near (pm p) (ow D x p + hm D u p)) =
      D.third j fun p => big D R (cross R a.b + g) p + wp D R p + near ((cr D R a.n + pm - cr D R (res D x)) p)
        (mixed D val (fun p c => u p c + val (.inr (p, c))) p - wp D R p) := third_form h g u pm
theorem proj_eq (D : Scene G) (a : Draws G) (ym : Fin 3 → Fin 256 → ℤ) : ym + D.proj (view D (a.sec j)) =
    ![D.proj (slot j a.n 0 0) 0 + ym 0 - D.proj (slot j (res D (a.sec j)) 0 0) 0, D.proj (slot j 0 a.b 0) 1 + ym 1,
      D.proj (slot j 0 0 a.c) 2 + ym 2] := proj_form D a ym
theorem held_eq (D : Scene G) (val : Var → Fq) (u : Fin 192 → Cell → Fq) (z : Fin 192 × Cell) :
    val (.inr z) - cell (mixed D val (fun p c => u p c + val (.inr (p, c))) z.1) z.2 = -cell (hm D u z.1) z.2 :=
  held_form D val u z
theorem In_Ξ (D : Scene G) (c : Fin 36) (ym : Fin 6 → O) (v : Slot G → O) (sk : O) (lk : Fin 1 → O) :
    In 128 (D.Ξ c ym v sk lk) := Engine.In_Ξ D c ym v sk lk
theorem claim_eq (h : Read D j a m R) (hl : Lanes D) (g : Fin 2 → O) (ym : Fin 3 → Fin 256 → ℤ) (cu : Fin 3 → Fin 8 → ℤ)
    (ga : Fin 24 → ℤ) (u : Fin 36 → O) (u' : Field G → O) :
    let x := a.sec j
    (∀ c, u' (.line (.cl c)) =
      pos (Relation.cl (G := G) c).mod (D.Ξ c (six ym) (view D x) (x.w .sk) (fun r => keyed x g (.lk r)) + u c)) →
    clOwn D x g ym (masks cu (fun l d => nth ga (8 * l + d)) u) =
      claim u' (const D R m (cross R a.b + g) (ym + D.proj (view D x)) (lanes D R (shares D x)
        (crL D R a.n + ga - crL D R (res D x)) (cu + fun (l : Fin 3) (d : Fin 8) => co (D.weigh l d (ow D x) 0) 0))) :=
  claim_form h hl g ym cu ga u u'
end Moulin.Engine.Hiding
