import Frm.DlStd
import Frm.DlMacInst
import Frm.ArrAdd
namespace Frm.Dl
open Skel.Dist Comp Lean.Grind Frm.Arr
variable {K Pb In Sl X O Out HX HY A C : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} (w : World a) (E : Env a K X O)
  (S : Src (Fin a.N) Pb X A C) (Z : Born S.init S.hon S.adv) (G : Gate a K In Sl X O E.pad)

/-- The dealer of values and masks, with coefficients uniform on the list u. -/
noncomputable def maskDealer (u : List (X × G.M)) :=
  letI := G.mod
  dealerG (sh a w E) (cor a w) (Lss.coins K (unif u) a.deg) (maskBorn S Z G.D fun y g x => (x, G.V.cov y g))
noncomputable def maskSim (u : List (X × G.M)) :=
  letI := G.mod
  simG (Fin a.N) (cor a w) (Lss.coins K (unif u) a.deg) Z.born
theorem maskDealer_realizes (hf : a.f ≤ a.deg) {u : List (X × G.M)} (hn : u.Nodup) (hm : ∀ x, x ∈ u) :
    Realizes 0 (maskDealer w E S Z G u) (maskSim w E S Z G u) (shMasks a w E S G) :=
  letI := G.mod
  dealerG_realizes (Sum.covered G.V S) (maskBorn S Z G.D fun y g x => (x, G.V.cov y g)) (fun _ => rfl) (hides a w E hf)
    (fair_unif (sh a w E) hn hm)
/-- **Conditional release on a dealer** of uniform Shamir sharings of values and masks in a finite module. -/
theorem gated_dealt {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} (hv : a.valid = true) (hg : a.form = .gated)
    (hΓ : Fits a K (Lin K) Γ) (hG : Steerable Γ G.kind 0 G.mask S) {u : List (X × G.M)} (hn : u.Nodup) (hm : ∀ x, x ∈ u) :
    (gatedOn a w E Γ uY G (maskDealer w E S Z G u) (maskSim w E S Z G u)).Ok 0 (ideal Γ (target a w) 0 uY S) :=
  gated_on hv hg hΓ G hG (maskDealer_realizes w E S Z G (Arr.secure hv).1 hn hm)

section
variable (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY) (u : List X)
/-- MAC openings on a dealer of keys, shares and MACs, with coefficients and values β uniform on u. -/
noncomputable def macsDealt (lam n : Nat) :=
  let D := Mac.dealLaw (Lss.coins K (unif u) a.deg) (Mac.betaLaw K (List.finRange a.N) (List.finRange a.N) u lam)
  formOn a w Γ uY (par a w K (Big a))
    ⟨_, _, Mac.engine (sh a w E) (par a w K (Big a)) lam n (Mac.dealer (sh a w E) (cor a w) (E.keys lam) D Z),
      (((Mac.dealSim (sh a w E) (cor a w) (E.keys lam) D Z.born).left _ _).right _ _).comp
        (Mac.sim (sh a w E) (cor a w) lam n (fun _ => none, none) A C)⟩
/-- **The system of the configuration on a dealer that does not depend on the corrupt set**: of shares, of shares with MACs, or of
shares of values and masks. -/
noncomputable def onDealer (G : a.form = .gated → Gate a K In Sl X O E.pad) (uM : ∀ h, List (X × (G h).M)) :=
  if h : a.form = .gated then gatedOn a w E Γ uY (G h) (maskDealer w E S Z (G h) (uM h)) (maskSim w E S Z (G h) (uM h))
  else match a.eng with
    | .macs lam n => macsDealt w E S Z Γ uY u lam n
    | _ => build a w E Γ uY S (dealerG (sh a w E) (cor a w) (Lss.coins K (unif u) a.deg) Z)
        (simG _ (cor a w) (Lss.coins K (unif u) a.deg) Z.born) G
variable {Γ uY u} (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ)
include hv in
theorem macs_spec {lam n : Nat} (he : a.eng = .macs lam n) : a.cls.vectorSpace = true ∧ target a w = pol a w ∧
    Mac.Sets (sh a w E) (Big a) := by
  have s := (Arr.secure hv).2
  have : a.Opens ∧ target a w = pol a w := by
    unfold target; cases e : a.form <;> rw [e] at s <;> first | exact ⟨s, rfl⟩ | exact ⟨s.1, rfl⟩ | (rw [he] at s; cases s.1)
  obtain ⟨k | k, t⟩ := this
  · rw [he] at k; cases k.1
  · exact ⟨k.2.1, t, Mac.shamir_sets (fun i j n _ => E.apart i j n) fun W h => ⟨h.1, 0, fun _ _ => rfl, Nat.le_trans k.2.2 h.2⟩⟩
include hv hΓ
/-- **A valid configuration on a dealer realizes the ideal execution**, with error 0, or n ε for MAC openings. -/
theorem arrangement_dealt (hn : u.Nodup) (hm : ∀ x, x ∈ u)
    (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam)
    (G : a.form = .gated → Gate a K In Sl X O E.pad) (hG : ∀ h, a.cls.masked = true → Steerable Γ (G h).kind 0 (G h).mask S)
    {uM : ∀ h, List (X × (G h).M)} (hM : ∀ h, (uM h).Nodup ∧ ∀ x, x ∈ uM h) :
    (onDealer w E S Z Γ uY u G uM).Ok (err a E 0) (ideal Γ (target a w) 0 uY S) := by
  unfold onDealer
  by_cases g : a.form = .gated
  · have s := (Arr.secure hv).2
    rw [g] at s
    rw [dif_pos g, show err a E 0 = 0 by simp only [err, s.1]]
    exact gated_dealt w E S Z _ hv g hΓ (hG g s.2.2.2) (hM g).1 (hM g).2
  rw [dif_neg g]
  split
  · next lam n e =>
    obtain ⟨v, t, q⟩ := macs_spec w E hv e
    rw [t, show err a E 0 = n * E.eps lam by simp only [err, e]]
    exact formOn_ok (B := par a w K (Big a)) hv hΓ rfl (reads a w _) (Mac.mac_dealer S _ (par a w K (Big a)) Z (fun _ => rfl)
      (hides a w E (Arr.secure hv).1) (fun _ _ h => h) (E.mac v).1 (hV _ _ e) ((E.mac v).2 lam).1 ((E.mac v).2 lam).2
      (fair_unif (sh a w E) hn hm) (Mac.flatB_unif (List.nodup_finRange _) List.mem_finRange
        (List.nodup_finRange _) List.mem_finRange hn hm lam) n q)
  · exact arrangement hv hΓ (dealt w E (Arr.secure hv).1 hn hm S Z) G hG
end

/-- **Forgery in a valid configuration on a dealer** is at most EUF-CMA success plus the error of MACs, if any, plus n ε.
Under conditional release no step after the first is a plain sum. -/
theorem dealt_cma {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} {ε : Rat} (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ)
    {F : Alg X Pb In Out HX HY} {D mk idx d sim} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Std.Shape Γ idx d)
    (ho : Std.OutSim Γ F D mk idx d uY sim ε) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u)
    (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam)
    (G : a.form = .gated → Gate a K In Sl X O E.pad)
    (hG : ∀ h, a.cls.masked = true → ∀ j, 2 ≤ j → (G h).kind j ≠ .sum)
    {uM : ∀ h, List (X × (G h).M)} (hM : ∀ h, (uM h).Nodup ∧ ∀ x, x ∈ uM h) (vf T) :
    let p := onDealer w E _ (stdBorn F.gen F.pub D mk n) Γ uY u G uM
    forge (target a w) Γ.once vf p.R T ≤
      cma F vf uY (Ev.toCma ((p.σ.comp (Std.simStd Γ (target a w) mk idx n sim)).absorb T)) + (err a E 0 + n * ε) :=
  Ev.realizes_cma _ _ vf F uY (Realizes.trans (arrangement_dealt w E _ _ hv hΓ hn hm hV G (fun h c => .inl (hG h c)) hM)
    (Std.sim_realizes _ 0 n hU hε hs ho)) T

end Frm.Dl
