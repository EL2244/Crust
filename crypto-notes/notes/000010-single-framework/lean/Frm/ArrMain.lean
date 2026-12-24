import Frm.ArrDef
import Frm.QuoLss
import Frm.SumMain
import Frm.PadsAll
import Frm.KeyAff
namespace Frm.Arr
open Skel Comp Lean.Grind
variable {K Pb In Sl X O HX HY A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O]

/-- A resource with its simulator. -/
structure Pack (H B A C : Type) : Type 1 where
  A' : Type
  C' : Type
  R : Res H B A' C'
  σ : Simu A' C' A C
def Pack.Ok {H B : Type} (p : Pack H B A C) (δ : Rat) (I : Res H B A C) : Prop := Realizes δ p.R p.σ I
/-- The corrupt and the resettable parties. -/
structure World (a : Arr) where
  bad : List (Fin a.N)
  res : List (Fin a.N)
  few : bad.length ≤ a.f
  few' : res.length ≤ a.e
/-- Points of the sharing, distributions of the keys of MACs and of pads. -/
structure Env (a : Arr) (K X O : Type) [CommRing K] [Mod K X] [Mod K O] where
  pt : Fin a.N → K
  inv : Fin a.N → K
  unit : ∀ i, inv i * pt i = 1
  apart : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1
  keys : Nat → Dist (Mac.Keys (Fin a.N) K)
  eps : Nat → Rat
  coins : Dist (Mac.Fix (Fin a.N) (Fin a.N) K X)
  pad : Dist O
  mac : a.cls.vectorSpace = true → Mac.Free K O ∧ ∀ lam, Mac.Guess (keys lam) lam (eps lam) ∧ 0 ≤ eps lam
  flat : a.cls.finiteValues = true → Sum.Flat K pad
/-- The program has the features that the configuration names, and opens maps of the class adm. -/
structure Fits (a : Arr) (K : Type) [CommRing K] [Mod K O] (adm : List Nat → ((Nat → X) → O) → Prop)
    (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) : Prop where
  once : Γ.once = a.cls.once
  depth : a.cls.depthOne = true → ∀ s p m v vs, Key.HP.All (· = none) (Γ.next s p m (v :: vs))
  maps : Key.Maps Γ adm
  echo : Γ.o0 = 0
theorem all_yields {α : Type} {p : α → Prop} {h : HP HX HY α} {o} (y : Sum.Yields h o) (k : Key.HP.All p h) : p o := by
  induction y with
  | ret a => exact k
  | ask z _ ih => exact ih (k z)
theorem Fits.local {a : Arr} {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} (h : Fits a K (Lin K) Γ) : Sum.Local Γ :=
  fun s p m vs φ y => (all_yields y (h.maps s p m vs) φ rfl).reads

/-- For a conditional release: how each step opens, the distribution of a masked value, and masks for the claims. -/
structure Gate (a : Arr) (K In Sl X O : Type) [CommRing K] [Mod K X] [Mod K O] (pad : Dist O) : Type 1 where
  kind : Nat → Sum.Kind
  mask : Dist O
  U : Type
  M : Type
  [mod : Mod K M]
  D : Dist U
  mass : D.mass = 1
  V : Sum.Cover K U M D pad
  bil : Sum.Bilinear (X := X) V
  at' : Sum.GReq (Fin a.N) (Lab Sl In) X O → Nat
  set : Nat → List (Fin a.N)
/-- No step after the first opens as a plain sum, or the steps that do are masked by values of the source. -/
def Steerable {Pt : Type} (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Sum.Kind) (x0 : X) (d : Dist O) (S : Src Pt Pb X A C) : Prop :=
  (∀ n, 2 ≤ n → kind n ≠ .sum) ∨ ∃ (X₀ U : Type) (D : Dist U) (emb : U → Nat → X₀ → X) (S₀ : Src Pt Pb X₀ A C),
    S = Sum.withMask S₀ D emb ∧ Nonempty (Sum.Masked Γ kind D emb x0 d)

variable (a : Arr) (w : World a) (E : Env a K X O)
noncomputable def cor : Fin a.N → Bool := fun i => decide (i ∈ w.bad)
def Big (W : List (Fin a.N)) : Prop := W.Nodup ∧ a.T ≤ W.length
noncomputable def pol : Pol (Fin a.N) := ⟨cor a w, Big a⟩
noncomputable def par (K : Type) [CommRing K] [Mod K X] [Mod K O] (Q : List (Fin a.N) → Prop) : BoxPar (Fin a.N) X O :=
  ⟨cor a w, Q, Lin K, 0⟩
noncomputable def sh : Lss.Par (Fin a.N) (Fin a.N) K := Lss.shamir (fun _ => 0) (fun _ => a.deg) E.pt E.inv fun _ => w.bad
/-- A session names its set among the holders, and the parties test that these are at most m. -/
def Among (H W : List (Fin a.N)) : Prop := W ⊆ H ∧ H.Nodup ∧ H.length ≤ a.m
noncomputable def late : Late.Par (Fin a.N) := ⟨Among a, Late.whole, fun i => decide (i ∈ w.res), true⟩
noncomputable def quo (v : Nat) : Late.Par (Fin a.N) := ⟨Among a, Quo.atLeast v, fun i => decide (i ∈ w.res), false⟩
/-- The policy of the ideal execution: under quorum delivery an input is approved once a quorum approved it. -/
noncomputable def target : Pol (Fin a.N) := match a.form with | .quorum v => Late.quorumPol (pol a w) (quo a w v) | _ => pol a w
def Plain {L : Type} (x : Sum.GReq (Fin a.N) L X O) : Prop := x.gate = false ∧ Big a x.r.W

variable (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY) (S : Src (Fin a.N) Pb X A C)
  (Y : Src (Fin a.N) Pb (Fin a.N → X) A' C') (τ : Simu A' C' (Lss.DN (Fin a.N) X ⊕ A) (Option (Fin a.N → X) ⊕ C))
/-- The MPC layer for verified openings: on the source of shares Y, or on a dealer of shares with MACs. -/
noncomputable def opener {L : Type} : Pack (BH (Fin a.N) L X O) (BB Pb O) (BN (Fin a.N) L X O ⊕ A)
    (BD (Fin a.N) L X O ⊕ C) := match a.eng with
  | .macs lam n => ⟨_, _, Mac.engine (sh a w E) (par a w K (Big a)) lam n
      (Mac.dealt (sh a w E) (cor a w) 0 (E.keys lam) E.coins S), Mac.dealerSim (sh a w E) (cor a w) lam n E.coins A C⟩
  | _ => ⟨_, _, Lss.engine (sh a w E) (par a w K (Big a)) Y, ((τ.left _ _).right _ _).comp (Lss.sim (sh a w E) (cor a w) A C)⟩
/-- Sums and a conditional release, on a source Y' of shares of values and masks. -/
noncomputable def gatedOn (G : Gate a K In Sl X O E.pad) {A' C' : Type} (Y' : Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C')
    (τ' : Simu A' C' (Lss.DN (Fin a.N) (X × G.M) ⊕ A) (Option (Fin a.N → X × G.M) ⊕ C)) :
    Pack (SH (Fin a.N) In HX) (SB Pb HY) (IA (Fin a.N) In Sl HX A) (IC (Fin a.N) Pb In O HY C) :=
  letI := G.mod
  ⟨_, _, Sum.schemeS Γ G.kind (pol a w) uY (Sum.gateEngineAll G.V G.at' (sh a w E) (Sum.coM (sh a w E)) (par a w K fun _ => False)
      (Sum.GateSets G.V G.at' (fun _ => 0) (fun _ => a.deg) G.set) Y'),
    Sum.simAll Γ G.kind (pol a w) (par a w K fun _ => False) (Sum.GateSets G.V G.at' (fun _ => 0) (fun _ => a.deg) G.set) G.mask
      ((((τ'.left _ _).right _ _).right _ _).comp (Sum.gateSimAll G.V G.at' (sh a w E) (Sum.coM (sh a w E)) (cor a w) A C))⟩
/-- The resource Sh for values and masks. -/
noncomputable def shMasks (G : Gate a K In Sl X O E.pad) :=
  letI := G.mod
  (Lss.deal (sh a w E) (cor a w) (0, G.V.m0)).on (Sum.covered G.V S)
noncomputable def gated (G : Gate a K In Sl X O E.pad) := gatedOn a w E Γ uY G (shMasks a w E S G) (Simu.id _ _)
/-- **The system that the configuration names**, with its simulator. -/
noncomputable def build (G : a.form = .gated → Gate a K In Sl X O E.pad) :
    Pack (SH (Fin a.N) In HX) (SB Pb HY) (IA (Fin a.N) In Sl HX A) (IC (Fin a.N) Pb In O HY C) :=
  if h : a.form = .gated then gated a w E Γ uY S (G h) else match a.form with
  | .late => ⟨_, _, Late.scheme Γ (pol a w) (late a w) uY (opener a w E S Y τ).R,
      Late.simOn Γ (pol a w) (late a w) (par a w K (Big a)) ((opener a w E S Y τ).σ.comp (Late.toQ _ _ X O A C))⟩
  | .quorum v => ⟨_, _, Late.scheme Γ (pol a w) (quo a w v) uY (Quo.engine (sh a w E) (par a w K (Big a)) (Quo.atLeast v) Y),
      Late.simOn Γ (pol a w) (quo a w v) (par a w K (Big a))
        (((τ.left _ _).right _ _).comp (Quo.sim (sh a w E) (cor a w) (Quo.atLeast v) A C))⟩
  | .sum => ⟨_, _, Sum.schemeS Γ Sum.first (pol a w) uY
        (Sum.padEngineAll (sh a w E) (Sum.coOf (sh a w E)) (par a w K fun _ => False) (Plain a) E.pad Y),
      Sum.simAll Γ Sum.first (pol a w) (par a w K fun _ => False) (Plain a) (.pure Γ.o0)
        ((((τ.left _ _).left _ _).right _ _).comp
          ((Sum.padShift K (cor a w) _ _ _ _).comp (Sum.padSim (sh a w E) (Sum.coOf (sh a w E)) (cor a w) E.pad A C)))⟩
  | _ => ⟨_, _, scheme Γ (pol a w) uY (opener a w E S Y τ).R,
      (((opener a w E S Y τ).σ.left HX HY).right _ _).comp (simRun Γ (pol a w) (par a w K (Big a)) A C)⟩
/-- The error: that of the source of shares, or of the deliveries under MACs. -/
def err (δ : Rat) : Rat := match a.eng with | .macs lam n => n * E.eps lam | .covers => 0 | _ => δ

theorem hides (h : a.f ≤ a.deg) : (sh a w E).Hides (cor a w) :=
  Lss.shamir_hides E.unit (fun _ => Nat.le_trans w.few h) fun _ hj => of_decide_eq_true hj
theorem reads (Q) : (par a w K Q : BoxPar _ X O).Reads := fun _ _ h => h.reads

theorem meets (q : List (Fin a.N) → List (Fin a.N) → Prop) (nm : Bool) {t : Nat} (hq : ∀ W V, Big a W → q W V → V.Nodup ∧ t ≤ V.length)
    (h : a.m + a.f + a.e < 2 * t) : Late.Meets Γ (pol a w) ⟨Among a, q, fun i => decide (i ∈ w.res), nm⟩ :=
  Late.meets_tested Γ _ _ (bad := w.bad) (res := w.res) (fun _ k => of_decide_eq_true k) (fun _ k => of_decide_eq_true k)
    (fun _ _ k => k) hq (by have := w.few; have := w.few'; omega)

variable {a w E Γ uY S Y τ} {δ : Rat}
theorem opener_ok {L : Type} (hY : Realizes δ Y τ ((Lss.deal (sh a w E) (cor a w) 0).on S)) (hf : a.f ≤ a.deg) (ho : a.Opens) :
    Realizes (err a E δ) (opener (L := L) a w E S Y τ).R (opener a w E S Y τ).σ ((box (par a w K (Big a))).on S) := by
  unfold opener err
  rcases ho with ⟨e, k⟩ | ⟨⟨lam, n, e⟩, v, k⟩ <;> rw [e]
  · refine Lss.lss_of _ (par a w K (Big a)) (hides a w E hf) (Lss.shamir_quorum (fun i j n _ => E.apart i j n) fun W h =>
      ⟨h.1, 0, fun _ _ => rfl, ?_⟩) (fun _ _ h => h) hY
    have c := honest_count (p := cor a w) (l := w.bad) h.1 fun _ k => of_decide_eq_true k
    have := h.2; have := w.few
    show a.deg + 1 ≤ (W.filter fun j => !cor a w j).length
    omega
  · exact Mac.dealer_realizes _ (par a w K (Big a)) (hides a w E hf) (Lss.shamir_quorum (fun i j n _ => E.apart i j n) fun W h =>
      ⟨h.1, 0, fun _ _ => rfl, by rw [List.filter_eq_self.2 fun _ _ => Bool.not_false]; exact Nat.le_trans k h.2⟩) (fun _ _ h => h)
      (E.mac v).1 ((E.mac v).2 lam).1 ((E.mac v).2 lam).2 n _ S

/-- **Conditional release on any source Y' of shares of values and masks.** -/
theorem gatedOn_ok (hf : a.f ≤ a.deg) (ho : a.cls.once = true) (hv : a.cls.finiteValues = true) (hΓ : Fits a K (Lin K) Γ)
    (G : Gate a K In Sl X O E.pad) (hG : Steerable Γ G.kind 0 G.mask S) {Y' : Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C'} {τ'}
    (hY : Realizes δ Y' τ' (shMasks a w E S G)) :
    (gatedOn a w E Γ uY G Y' τ').Ok δ (ideal Γ (pol a w) 0 uY S) := by
  letI := G.mod
  refine Sum.join Γ _ (pol a w) (hΓ.once.trans ho) hΓ.local (par a w K fun _ => False) rfl (reads a w _) _ uY _
    (((((hY.parL _).under _).under _).trans (Sum.shamir_gateAll G.V G.at' G.set (par a w K fun _ => False) E.unit
      (fun i j n _ => E.apart i j n) (fun _ => Nat.le_trans w.few hf) (fun _ k => of_decide_eq_true k) G.mass (E.flat hv)
      (fun _ h => h) (fun _ _ h => h) G.bil S)).mono (le_of_eq' (Rat.add_zero δ))) ?_
  rcases hG with k | ⟨_, _, _, _, S₀, rfl, ⟨M⟩⟩
  · exact Sum.steered_plain S uY Γ _ (pol a w) 0 k _
  · exact Sum.steered_masked M S₀ uY (pol a w)

/-- **The realization needs only the conditions of Secure.** -/
theorem arrangement_of_secure (hs : a.Secure) (hΓ : Fits a K (Lin K) Γ)
    (hY : Realizes δ Y τ ((Lss.deal (sh a w E) (cor a w) 0).on S))
    (G : a.form = .gated → Gate a K In Sl X O E.pad) (hG : ∀ h, a.cls.masked = true → Steerable Γ (G h).kind 0 (G h).mask S) :
    (build a w E Γ uY S Y τ G).Ok (err a E δ) (ideal Γ (target a w) 0 uY S) := by
  obtain ⟨few, hs⟩ := hs
  unfold build target
  by_cases ng : a.form = .gated
  · rw [dif_pos ng]
    simp only [ng] at hs ⊢
    rw [show err a E δ = 0 by simp only [err, hs.1]]
    exact gatedOn_ok few hs.2.1 hs.2.2.1 hΓ _ (hG ng hs.2.2.2) (Realizes.refl _)
  rw [dif_neg ng]
  cases e : a.form with
  | echo => rw [e] at hs; exact engine_ideal Γ (pol a w) (par a w K (Big a)) rfl (reads a w _) uY (opener_ok hY few hs)
  | late =>
    rw [e] at hs
    exact Late.late_engine Γ (pol a w) (late a w) (par a w K (Big a)) rfl (reads a w _) rfl (fun o =>
      meets a w Γ _ _ (fun W V ok q => by cases q; exact ok) (hs.2 (hΓ.once ▸ o)) o) uY S (opener_ok hY few hs.1)
  | sum =>
    rw [e] at hs
    rw [show err a E δ = δ by simp only [err, hs.1]]
    exact Sum.sum_once Γ (pol a w) (hΓ.once.trans hs.2.1) hΓ.local (par a w K fun _ => False) rfl (reads a w _) (Plain a) uY
      ((Realizes.serial _ ((hY.parL _).parL _) (Sum.padsAll_realizes _ _ (par a w K fun _ => False) (Plain a) E.pad (hides a w E few)
        (fun _ h => h.elim) (fun _ _ h => h) (Sum.shamir_sums (fun i j n _ => E.apart i j n) fun x h =>
          ⟨h.1, h.2.1, 0, fun _ _ => rfl, Nat.le_trans hs.2.2.2 h.2.2⟩) (E.flat hs.2.2.1) S)).mono (le_of_eq' (Rat.add_zero δ)))
  | quorum q =>
    rw [e] at hs
    rw [show err a E δ = δ by simp only [err, hs.1]]
    refine Late.quorum_engine Γ (pol a w) _ (quo a w q) (par a w K (Big a)) rfl (reads a w _)
      (fun o => meets a w Γ _ _ (fun W V _ h => ⟨h.1, h.2.2⟩) (hs.2.2 (hΓ.once ▸ o)) o)
      (Late.counts_quorum (pol a w) (quo a w q) _ rfl) uY S (Quo.quorum_lss_of _ (par a w K (Big a)) _ (hides a w E few)
        (Lss.shamir_quorum (fun i j n _ => E.apart i j n) fun V ⟨_, _, h⟩ => ⟨h.1, 0, fun _ _ => rfl, ?_⟩) (fun _ _ h => h) hY)
    have c := honest_count (p := cor a w) (l := w.bad) h.1 fun _ k => of_decide_eq_true k
    have := h.2.2; have := w.few; have := hs.2.1
    show a.deg + 1 ≤ (V.filter fun j => !cor a w j).length
    omega
  | gated => exact absurd e ng

/-- **A valid configuration realizes the ideal execution**, in each world within its numbers, for each program that fits, each
source S and each source Y of Shamir shares of S. -/
theorem arrangement (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ) (hY : Realizes δ Y τ ((Lss.deal (sh a w E) (cor a w) 0).on S))
    (G : a.form = .gated → Gate a K In Sl X O E.pad) (hG : ∀ h, a.cls.masked = true → Steerable Γ (G h).kind 0 (G h).mask S) :
    (build a w E Γ uY S Y τ G).Ok (err a E δ) (ideal Γ (target a w) 0 uY S) :=
  arrangement_of_secure (Arr.secure hv) hΓ hY G hG
/-- **Conditional release in a valid configuration**, on each source Y' of Shamir shares of values and masks. -/
theorem gated_on (hv : a.valid = true) (hg : a.form = .gated) (hΓ : Fits a K (Lin K) Γ) (G : Gate a K In Sl X O E.pad)
    (hG : Steerable Γ G.kind 0 G.mask S) {Y' : Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C'} {τ'}
    (hY : Realizes δ Y' τ' (shMasks a w E S G)) : (gatedOn a w E Γ uY G Y' τ').Ok δ (ideal Γ (target a w) 0 uY S) := by
  have s := Arr.secure hv
  simp only [Arr.Secure, target, hg] at s ⊢
  exact gatedOn_ok s.1 s.2.2.1 s.2.2.2.1 hΓ G hG hY

end Frm.Arr
