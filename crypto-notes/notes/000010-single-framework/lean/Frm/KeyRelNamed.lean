import Frm.KeyDeriveLin
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {Pt In X HX HY Tw : Type}

section bls
variable {K G Gt : Type} [CommRing K] [Mod K G] (g : G) (enc : G → Tw × In → HX) (τ : Tw → K)
/-- BLS under x + τ w, where the input of H is any function of the public key of x, the tweak and the message. -/
def blsNamed (x : K) (m : Tw × In) : Prog HX G (Option G) := .ask (enc (smul x g) m) fun h => .ret (some (smul (x + τ m.1) h))
noncomputable def blsNamedVf (pair : G → G → Gt) (y : G) (m : Tw × In) : Option G → Prog HX G Bool
  | some σ => .ask (enc y m) fun h => .ret (decide (pair σ g = pair h (y + smul (τ m.1) g)))
  | none => .ret false
def blsNamedShift (s : K) (y : G) (m : Tw × In) : Option G → Prog HX G (Option G)
  | some σ => .ask (enc y m) fun h => .ret (some (σ + smul (s * τ m.1) h))
  | none => .ret none
/-- **The input of H may name the tweak in place of the derived key**: the related-key game of BLS is EUF-CMA on pairs with this input. -/
theorem bls_named_le [Mod K Gt] (gen : Dist K) (pair : G → G → Gt)
    (hl : ∀ a b (r : K), pair (a + smul r b) g = pair a g + smul r (pair b g))
    (hp : ∀ (a : K) h, pair (smul a h) g = pair h (smul a g)) (uY : List G) (B) :
    cma { (Ev.bls (G₁ := G) gen g enc).alg with eval := blsNamed g enc τ } (blsNamedVf g enc τ pair) uY B ≤
      cma (Ev.bls gen g enc).alg (Ev.blsVf g enc pair) uY (convert (blsNamedShift enc τ 1) (blsNamedShift enc τ (-1)) B) := by
  refine cma_convert (Ev.bls gen g enc).alg _ _ _ uY (fun k m t F => ?_) (fun k m o t => ?_) B
  · simp only [blsNamed, Ev.Lev.alg, Ev.bls, HP.prog, E_run_bind, E_run_map, E_ask, E_ret, Option.map_some, blsNamedShift]
    rw [Ev.E_again t _ fun h r => F (some (smul k h + smul (1 * τ m.1) r.1), r.2)]
    simp only [Mod.add_smul, show 1 * τ m.1 = τ m.1 by grind]
  · cases o with
    | none => rfl
    | some σ =>
      simp only [blsNamedVf, Ev.Lev.alg, Ev.bls, Ev.blsVf, blsNamedShift, E_run_bind, E_ask, E_ret]
      rw [Ev.E_again t _ fun h r => ind (decide (pair (σ + smul (-1 * τ m.1) h) g = pair r.1 (smul k g)))]
      exact E_congr _ fun r => congrArg ind (decide_eq_decide.2 (by
        rw [← Mod.add_smul, ← hp, ← hp, Mod.add_smul, hl, hl, show -1 * τ m.1 = -τ m.1 by grind]
        exact ⟨fun e => by rw [e, Sig.add_neg], fun e => by rw [← e, Mac.mac_true]⟩))
/-- **If the input ignores the tweak**, one signature under w gives one under any other tweak w', also if the input names the key x g. -/
theorem bls_named_won (gen : Dist K) (hg : gen.mass = 1) (pair : G → G → Gt) (hp : ∀ (a : K) h, pair (smul a h) g = pair h (smul a g))
    {uY : List G} (hY : uY ≠ []) {w w' : Tw} (hw : w' ≠ w) (m : In) (he : ∀ y, enc y (w, m) = enc y (w', m)) :
    cma { (Ev.bls (G₁ := G) gen g enc).alg with eval := blsNamed g enc τ } (blsNamedVf g enc τ pair) uY
      (mover (w, m) (w', m) fun y => blsMove (enc y) (τ w' - τ w) (w, m) y) = 1 := by
  refine (cma_mover _ _ _ (fun h => hw (congrArg Prod.fst h)) _).trans ((E_congr _ fun x => ?_).trans hg)
  have a : ∀ h : G, smul (x + τ w) h + smul (τ w' - τ w) h = smul (x + τ w') h := fun h => by
    rw [← Mod.add_smul]; congr 1; grind
  have l : ∀ (e : HX) (h : G), look [(e, h)] e = some h := fun _ _ => if_pos rfl
  simp only [moves, blsNamed, blsNamedVf, Ev.Lev.alg, Ev.bls, E_run_bind, E_ask, E_ret, blsMove, ← he]
  rw [E_lazy_none rfl]
  simp only [E_lazy_some (l _ _), E_ret]
  refine (E_congr _ fun h => ?_).trans (mass_unif hY)
  show ind (decide (pair (smul (x + τ w) h + smul (τ w' - τ w) h) g = pair h (smul x g + smul (τ w') g))) = 1
  rw [a, hp, Mod.add_smul]; simp [ind]
end bls

section sigma
variable {K Y : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y (Tw × In) HX HY) (τ : Tw → X)
/-- The signature under x + τ w, where the input of H is any function of the public key of x, R, the tweak and the message. -/
def sigNamed (x : X) (m : Tw × In) : Prog HX HY (Y × X) := .coin (unif S.uX) fun k =>
  .ask (S.enc (S.φ x) (S.φ k) m) fun h => .ret (S.φ k, k + smul (S.chal h) (x + τ m.1))
noncomputable def sigNamedVf : Sig.Pub Pt Y → Tw × In → Y × X → Prog HX HY Bool
  | .key y, m, s => .ask (S.enc y s.1 m) fun h => .ret (decide (S.φ s.2 = s.1 + smul (S.chal h) (y + S.φ (τ m.1))))
  | _, _, _ => .ret false
def sigNamedShift (s : K) : Sig.Pub Pt Y → Tw × In → Y × X → Prog HX HY (Y × X)
  | .key y, m, o => .ask (S.enc y o.1 m) fun h => .ret (o.1, o.2 + smul (s * S.chal h) (τ m.1))
  | _, _, o => .ret o
/-- **The same for Fiat–Shamir signatures.** -/
theorem sigma_named_le (uY : List HY) (B) : cma { S.alg (Pt := Pt) with eval := sigNamed S τ } (sigNamedVf S τ) uY B ≤
    cma S.alg S.vf uY (convert (sigNamedShift S τ 1) (sigNamedShift S τ (-1)) B) := by
  refine cma_convert S.alg _ _ _ uY (fun x m t F => ?_) (fun x m o t => ?_) B
  · simp only [sigNamed, Sig.Sigma.alg, sigNamedShift, E_run_bind, E_ask, E_ret, E_coin]
    refine E_congr _ fun k => ?_
    rw [Ev.E_again t _ fun h r => F ((S.φ k, k + smul (S.chal h) x + smul (1 * S.chal r.1) (τ m.1)), r.2)]
    exact E_congr _ fun r => by rw [Mod.smul_add, Mod.add_assoc (K := K), show 1 * S.chal r.1 = S.chal r.1 by grind]
  · simp only [sigNamedVf, Sig.Sigma.alg, Sig.Sigma.vf, sigNamedShift, E_run_bind, E_ask, E_ret]
    rw [Ev.E_again t _ fun h r => ind (decide (S.φ (o.2 + smul (-1 * S.chal h) (τ m.1)) = o.1 + smul (S.chal r.1) (S.φ x)))]
    refine E_congr _ fun r => congrArg ind (decide_eq_decide.2 ?_)
    rw [Sig.derived_test S (S.φ x) _ _ (τ m.1), show -1 * S.chal r.1 = -S.chal r.1 by grind, Mac.mac_true]
/-- **If the input ignores the tweak**, one Fiat–Shamir signature under w gives one under any other tweak w'. -/
theorem sigma_named_won (hg : S.gen.mass = 1) (hu : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) {w w' : Tw} (hw : w' ≠ w) (m : In)
    (he : ∀ y r, S.enc y r (w, m) = S.enc y r (w', m)) :
    cma { S.alg (Pt := Pt) with eval := sigNamed S τ } (sigNamedVf S τ) uY
      (mover (w, m) (w', m) (sigMove S (sub K (τ w') (τ w)) (w, m))) = 1 := by
  refine (cma_mover _ _ _ (fun h => hw (congrArg Prod.fst h)) _).trans ((E_congr _ fun x => ?_).trans hg)
  have a : x + τ w + sub K (τ w') (τ w) = x + τ w' := by rw [Mod.add_assoc (K := K), add_sub']
  have l : ∀ (e : HX) (h : HY), look [(e, h)] e = some h := fun _ _ => if_pos rfl
  simp only [moves, sigNamed, sigNamedVf, Sig.Sigma.alg, sigMove, E_run_bind, E_ask, E_ret, E_coin, ← he]
  refine (E_congr _ fun k => ?_).trans (mass_unif hu)
  rw [E_lazy_none rfl]
  simp only [E_lazy_some (l _ _), E_ret]
  refine (E_congr _ fun h => ?_).trans (mass_unif hY)
  rw [Mod.add_assoc (K := K), ← Mod.smul_add, a, S.lin, Sig.phi_add]; simp [ind]
end sigma
end Frm.Key
