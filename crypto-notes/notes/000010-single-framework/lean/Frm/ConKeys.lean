import Frm.ConShamir
import Frm.ConInst
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Sig
open Frm.Mod (smul)
variable {K X Y In HX HY Pt N Im Rep Msg : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (L : LPrg Pt In N Im Rep Msg X Y HX HY) (P : Pol Pt)

abbrev LAsk (Pt In Rep HX : Type) := (Pt × LAct Pt In Rep) ⊕ (DA Pt ⊕ TA HX)
abbrev LAns (Pt In Im Msg Rep X Y HY : Type) := LA Im Msg ⊕ (Option (Y ⊕ X) ⊕ TC Pt In Rep HY)
/-- The parties on a dealer that also shows the adversary the image of each share (verification keys). -/
noncomputable def realKeys (D : Dist (Y × (Pt → X))) (uY : List HY) :
    Res (SH Pt In HX) (SB Y HY) (LAsk Pt In Rep HX ⊕ Pt) (LAns Pt In Im Msg Rep X Y HY ⊕ Option Y) :=
  { real L P D uY with adv := fun s q => match q with
    | .inl q => ((real L P D uY).adv s q).map fun r => (.inl r.1, r.2)
    | .inr i => .pure (.inr (s.2.1.1.map fun k => S.φ (k.2 i)), s) }
/-- Extends the simulator simC with keys: it computes the image of a share from the known part and the public key. -/
noncomputable def simKeys (μ : Pt → K) (DA' : Dist (Pt → X)) :
    Simu (LAsk Pt In Rep HX ⊕ Pt) (LAns Pt In Im Msg Rep X Y HY ⊕ Option Y) (MQ Pt In Rep (Pt → X) HX) (MC Pt In Im Msg Y Rep HY) where
  τ := Option (Pt → X)
  t0 := none
  step t q := match q, t with
    | .inl q, _ => ((simC P.cor DA' fun a j => a j).step t q).map fun r => (.inl r.1, r.2)
    | .inr i, some a => (inL (call .pub)).map fun c =>
        (.inr (match c with | .pub p => p.map fun y => S.φ (a i) + smul (μ i) y | _ => none), t)
    | .inr _, none => .ret (.inr none, t)

/-- **Verification keys add nothing to a linear split**: the parties realize the machine that shows the public key alone. -/
theorem keys_realizes (μ : Pt → K) {D : Dist (Y × (Pt → X))} {DA' : Dist (Pt → X)} (uY : List HY)
    (hs : Splits P.cor D (linSplit S.gen S.φ μ) DA' fun a j => a j) :
    Realizes 0 (realKeys S L P D uY) (simKeys S P μ DA') (execC L P (linSplit S.gen S.φ μ) uY) := by
  let Y := linSplit S.gen S.φ μ
  refine Le.of_sim (R := realKeys S L P D uY) (R' := (simKeys S P μ DA').on (execC L P Y uY)) (Rel Y)
    (fun f f' hf _ => ?_) (fun s s' q r f f' hf _ => hon_le L P D Y uY (DA' := DA') (vis := fun a j => a j) s s' q r f f' hf)
    fun s s' q r f f' hf _ => ?_
  · refine le2 ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans
      ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _))))))))
      ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))) ?_
    exact hf _ _ (.mk (fun _ => ([], {})) {} ([], []) (fun _ _ _ => Iff.rfl) fun _ => rfl)
  · obtain ⟨t, u⟩ := s'
    refine le2 rfl (E_wrap (simKeys S P μ DA').step (mA L P Y uY) t u q f') ?_
    rcases q with q | i
    · refine le2 (E_map _ ((real L P D uY).adv s q) f) ((E_run_map _ _ _ _ _).trans
        (s_adv L P Y uY (DA' := DA') (vis := fun a j => a j) t u.1 u.2 q fun r => f' (.inl r.1, r.2)).symm) ?_
      rcases q with ⟨i, x⟩ | d | z
      · exact act_le L P D Y uY s (t, u) i x r _ _ fun x => hf (.inl x)
      · exact deal_le L P D Y uY hs s (t, u) d r _ _ fun x => hf (.inl x)
      · obtain ⟨s, c, lo, ap, st⟩ := r
        exact le2 (r_low L P D uY s _ lo z _) ((s_adv L P Y uY _ c lo _ _).trans ((E_run_map _ _ _ _ _).trans (m_low L P Y uY c lo z _)))
          (E_mono _ fun r => hf _ _ _ (.mk s c _ ap st))
    · obtain ⟨s, c, lo, ap, st⟩ := r
      have keep := fun x => hf x _ _ (.mk s c lo ap st)
      obtain ⟨ck, cg, ca, cs⟩ := c
      cases ck with
      | none => exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
      | some k =>
        refine le2 (E_pure _ _) ((E_run_map _ _ _ _ _).trans ((m_call L P Y uY _ lo _ _).trans (E_ret _ _ _ _))) ?_
        exact le2 (congrArg (fun y => f (.inr (some y), _)) (S.lin (k.1 i) k.2 (μ i))) rfl (keep _)

/-- **Two nonces on Shamir shares with public verification keys.** -/
theorem twoNonce_keys (uY : List HY) (bind lam) (Z : Pt → Bool)
    (hs : ∀ (t : X) (G : X → Rat), (Dist.unif S.uX).E (fun z => G (z + t)) = (Dist.unif S.uX).E G) (pt γ : Pt → K) (C : List Pt)
    (hC : ∀ i, (more P Z).cor i = true → i ∈ C) (hγ : ∀ c ∈ C, ∀ x : X, Mod.smul (1 + γ c * pt c) x = 0) :
    Realizes 0 (realKeys S (twoNonce S bind lam) P
        (linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range C.length) fun _ => (1 : K)) uY)
      ((simKeys S P (fun i => ell γ C (pt i))
          ((coinsJ K S.uX (List.range C.length)).map (row (fun i j => pt i ^ (j + 1)) (List.range C.length)))).comp
        (simD (twoNonce S bind lam) P Z fun a j => a j))
      (twoNonceGame S bind lam (fun i => ell γ C (pt i)) (more P Z) uY) :=
  have h := shamir_splits (more P Z).cor S.gen S.φ hs pt γ C hC hγ
  ((keys_realizes S _ P _ uY ⟨h.law, fun a x j c => h.vis a x j (by simp [more, c])⟩).trans
    (drop_known _ uY P _ Z fun a x j z => h.vis a x j (by simp [more, z]))).mono (by decide +kernel)

end Frm.Con
