import Frm.EvVer
import Frm.KeyRelSeed
import Frm.ConOffKo
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {Pt Pb In X Out HX HY Tw : Type}

def passOn (fwd : In → Out → Prog HX HY Out) (_ : Unit) : HX ⊕ In → Prog (HX ⊕ In) (HY ⊕ Out) ((HY ⊕ Out) × Unit)
  | .inl x => (inL (call x)).map fun y => (.inl y, ())
  | .inr m => ((inR (call m)).bind fun o => inL (fwd m o)).map fun o => (.inr o, ())
/-- The answers of the signer pass through fwd, and the forgery through bwd. -/
def convert (fwd bwd : Pb → In → Out → Prog HX HY Out) (B : Adv Pb In Out HX HY) : Adv Pb In Out HX HY := fun p =>
  ((B p).via (passOn (fwd p)) ()).bind fun r =>
    (inL (bwd p r.1.1 r.1.2)).map fun o => (r.1.1, o)
theorem cma_convert (F : Alg X Pb In Out HX HY) (ev : X → In → Prog HX HY Out) (vf vf' : Pb → In → Out → Prog HX HY Bool) (uY : List HY)
    {fwd bwd} (h1 : ∀ k m t G, ((ev k m).run (lazy uY) t).E G = (((F.eval k m).bind (fwd (F.pub k) m)).run (lazy uY) t).E G)
    (h2 : ∀ k m o t, ((vf' (F.pub k) m o).run (lazy uY) t).E (fun r => ind r.1) =
      (((bwd (F.pub k) m o).bind (vf (F.pub k) m)).run (lazy uY) t).E fun r => ind r.1) (B) :
    cma { F with eval := ev } vf' uY B ≤ cma F vf uY (convert fwd bwd B) := by
  rw [cma_eq, cma_eq]
  refine E_mono _ fun k => ?_
  unfold convert
  simp only [E_run_bind, E_run_map, run_inL_sig]
  refine le2 rfl (Eq.trans (E_congr _ fun r => run_inL_sig F uY k r.2.1 _ r.2.2 _) <| E_run_via (passOn (fwd (F.pub k))) (wrap (signer F k) (lazy uY)) (B (F.pub k)) () ([], []) fun r =>
    ((bwd (F.pub k) r.1.1 r.1.2).run (lazy uY) r.2.2.2).E fun z =>
      if r.1.1 ∈ r.2.2.1 then 0 else ((vf (F.pub k) r.1.1 z.1).run (lazy uY) z.2).E fun x => ind x.1) ?_
  refine run_sim (fun s s' => s = s'.2) ?_ _ _ _ rfl _ _ ?_ ?_
  · rintro ⟨l, t⟩ ⟨⟨⟩, _⟩ q rfl f f' hf _
    rw [E_wrap, E_wrap]
    rcases q with y | m
    · simp only [passOn, signer, E_run_map, run_inL_sig, E_call]; exact E_mono _ fun r => hf _ _ _ rfl
    · simp only [passOn, signer, E_run_map, E_run_bind, h1, inR, call, E_ask, E_wrap, E_ret, run_inL_sig]
      exact E_mono _ fun r => E_mono _ fun r => hf _ _ _ rfl
  · rintro ⟨m, o⟩ ⟨l, t⟩ ⟨⟨⟩, _⟩ rfl
    dsimp only; split
    · exact E_nonneg _ fun _ => Rat.le_refl
    · rw [h2, E_run_bind]; exact Rat.le_refl
  · exact fun r => E_nonneg _ fun _ => by split; exact Rat.le_refl; exact E_nonneg _ fun _ => ind_nonneg _

section bls
variable {K G Gt : Type} [CommRing K] [Mod K G] (g : G) (enc : G → In → HX) (τ : Tw → K)
/-- The input of H for the pair of tweak and message. -/
def encD (y : G) (m : Tw × In) : HX := enc (y + smul (τ m.1) g) m.2
/-- Add s τ w H(..) to a signature for (w, m). -/
def blsShift (s : K) (y : G) (m : Tw × In) : Option G → Prog HX G (Option G)
  | some σ => .ask (encD g enc τ y m) fun h => .ret (some (σ + smul (s * τ m.1) h))
  | none => .ret none
/-- **The related-key game of BLS is EUF-CMA of BLS on pairs of tweak and message**, hashed as under the derived key. -/
theorem bls_related_le [Mod K Gt] (gen : Dist K) (pair : G → G → Gt)
    (hl : ∀ a b (r : K), pair (a + smul r b) g = pair a g + smul r (pair b g))
    (hp : ∀ (a : K) h, pair (smul a h) g = pair h (smul a g)) (uY : List G) (B) :
    cma (related K (Ev.bls gen g enc).alg τ) (relVf (Ev.blsVf g enc pair) fun w y => y + smul (τ w) g) uY B ≤
      cma (Ev.bls gen g (encD g enc τ)).alg (Ev.blsVf g (encD g enc τ) pair) uY
        (convert (blsShift g enc τ 1) (blsShift g enc τ (-1)) B) := by
  refine cma_convert (Ev.bls gen g (encD g enc τ)).alg _ _ _ uY (fun k m t F => ?_) (fun k m o t => ?_) B
  · simp only [related, Ev.Lev.alg, Ev.bls, HP.prog, E_run_bind, E_run_map, E_ask, E_ret, Option.map_some, blsShift]
    rw [Ev.E_again t _ fun h r => F (some (smul k h + smul (1 * τ m.1) r.1), r.2)]
    show (lazy uY t (enc (smul (k + τ m.1) g) m.2)).E (fun r => F (some (smul (k + τ m.1) r.1), r.2)) = _
    simp only [Mod.add_smul, encD, show 1 * τ m.1 = τ m.1 by grind]
  · cases o with
    | none => rfl
    | some σ =>
      simp only [relVf, Ev.Lev.alg, Ev.bls, Ev.blsVf, blsShift, E_run_bind, E_ask, E_ret]
      rw [Ev.E_again t _ fun h r => ind (decide (pair (σ + smul (-1 * τ m.1) h) g = pair r.1 (smul k g)))]
      exact E_congr _ fun r => congrArg ind (decide_eq_decide.2 (by
        rw [← Mod.add_smul, ← hp, ← hp, Mod.add_smul, hl, hl, show -1 * τ m.1 = -τ m.1 by grind]
        exact ⟨fun e => by rw [e, Sig.add_neg], fun e => by rw [← e, Mac.mac_true]⟩))
end bls

section sigma
variable {K Y : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY) (τ : Tw → X)
/-- Add s c τ w to the response of a signature for (w, m). -/
def sigShift (s : K) : Sig.Pub Pt Y → Tw × In → Y × X → Prog HX HY (Y × X)
  | .key y, m, o => .ask ((S.tweaked τ).enc y o.1 m) fun h => .ret (o.1, o.2 + smul (s * S.chal h) (τ m.1))
  | _, _, o => .ret o
/-- **The related-key game of a Fiat–Shamir signature is EUF-CMA of the tweaked scheme on pairs of tweak and message.** -/
theorem sigma_related_le (uY : List HY) (B) : cma (related K (S.alg (Pt := Pt)) τ) (S.vfD τ) uY B ≤
    cma (S.tweaked τ).alg (S.tweaked τ).vf uY (convert (sigShift S τ 1) (sigShift S τ (-1)) B) := by
  refine cma_convert (S.tweaked τ).alg _ _ _ uY (fun x m t F => ?_) (fun x m o t => ?_) B
  · simp only [related, Sig.Sigma.alg, Sig.Sigma.tweaked, sigShift, E_run_bind, E_ask, E_ret, E_coin]
    refine E_congr _ fun k => ?_
    rw [Ev.E_again t _ fun h r => F ((S.φ k, k + smul (S.chal h) x + smul (1 * S.chal r.1) (τ m.1)), r.2), Sig.phi_add]
    exact E_congr _ fun r => by rw [Mod.smul_add, Mod.add_assoc (K := K), show 1 * S.chal r.1 = S.chal r.1 by grind]
  · simp only [relVf, shiftKey, Sig.Sigma.alg, Sig.Sigma.vf, Sig.Sigma.tweaked, sigShift, E_run_bind, E_ask, E_ret]
    rw [Ev.E_again t _ fun h r => ind (decide (S.φ (o.2 + smul (-1 * S.chal h) (τ m.1)) = o.1 + smul (S.chal r.1) (S.φ x)))]
    refine E_congr _ fun r => congrArg ind (decide_eq_decide.2 ?_)
    rw [Sig.derived_test S (S.φ x) _ _ (τ m.1), show -1 * S.chal r.1 = -S.chal r.1 by grind, Mac.mac_true]
end sigma
end Frm.Key
