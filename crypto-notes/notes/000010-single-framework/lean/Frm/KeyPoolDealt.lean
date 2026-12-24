import Frm.KeyPoolMore
import Frm.DlLayers
import Frm.DlStd
import Frm.DlMacInst
import Frm.DlMacServe
import Frm.LssServeInst
import Frm.AdPadShamir
namespace Frm.Key
open Skel Skel.Dist Comp Lean.Grind Frm.Lss Frm.Std
open Frm.Dl (Born sham Few Big plain)
variable {Pt R Pb Pp In X O Out HX HY A C L J K : Type}

section source
variable {σ : Type} {ini : Dist σ} {hon : Step σ (Pt × Nat) (Option (Pb × (J → X)))} {adv : Step σ A C}
/-- Each record but the first is created with one value, the same under all keys. -/
def Common (Z : Born ini hon adv) : Prop :=
  ∀ s a r g v, (adv s a).Supp r → Z.born a r.1 = some (g + 1) → Z.val r.2 (g + 1) = some v → ∃ x, v = fun _ => x
theorem std_common (gen : Dist (J → X)) (pub : (J → X) → Pb) (D : Dist X) (mk : List Pt → Pb) (n : Nat) :
    Common (Dl.stdBorn gen pub (fun _ => D.map fun x _ => x) mk n) := fun s a r g v h e k => by
  cases a <;> dsimp only [stdSrc] at h
  · cases e
  · cases e
  · split at h
    · obtain ⟨y, hy, rfl⟩ := supp_map h
      obtain ⟨x, _, rfl⟩ := supp_map hy
      cases e
      exact ⟨x, by simpa only [Dl.stdBorn, put_self, Option.map_some, Option.some.injEq] using k.symm⟩
    · rw [supp_pure h] at e; cases e
  · cases e
theorem pre_common (F : Pre.Two X Pb Pp In Out HX HY) (D : Dist (Pp × X)) (x0 : X) (u : List J) (mk : List Pt → Pp → J → Pb) (n : Nat) :
    Common (Dl.preBorn (manyPre F D x0 u) mk n) := fun s a r g v h e k => by
  cases a <;> dsimp only [Pre.preSrc] at h
  · cases e
  · cases e
  · split at h
    · obtain ⟨y, hy, rfl⟩ := supp_map h
      obtain ⟨x, _, rfl⟩ := supp_map hy
      cases e
      exact ⟨x.2, by simpa only [Dl.preBorn, put_self, Option.map_some, Option.some.injEq] using k.symm⟩
    · rw [supp_pure h] at e; cases e
  · cases e
end source

section ring
variable [CommRing K] [Mod K X] [Mod K O]
omit [Mod K O] in
theorem row_const (S : Par Pt R K) (c : Nat) (x : X) (ρ : Nat → X) (k : R) :
    S.row c (fun _ : J => x) (fun t _ => ρ t) k = fun _ => S.row c x ρ k := by
  have : ∀ l : List Nat, msum K l (fun t => Mod.smul (S.mat c k t) fun _ : J => ρ t) =
      fun _ => msum K l fun t => Mod.smul (S.mat c k t) (ρ t) := fun l => by
    induction l with
    | nil => rfl
    | cons t l ih => rw [msum_cons, msum_cons, ih]; rfl
  unfold Par.row; rw [this]; rfl
omit [Mod K O] in
theorem shift_const (n : Nat) (a : Nat → K) (x : X) (ρ : Nat → X) :
    Dl.shift K n (fun t => Mod.smul (a t) fun _ : J => x) (fun t _ => ρ t) =
      fun t _ => Dl.shift K n (fun t => Mod.smul (a t) x) ρ t := funext fun t => by unfold Dl.shift; split <;> rfl
/-- The coefficients are uniform on us for the keys. For a slot they are uniform on xs, drawn once, and the same under all keys. -/
noncomputable def poolCoins (K : Type) [CommRing K] [Mod K X] (us : List (J → X)) (xs : List X) (f : Nat) : Nat → Dist (Nat → J → X)
  | 0 => coins K (unif us) f
  | _ + 1 => (coins K (unif xs) f).map fun ρ t _ => ρ t
/-- **The dealer of a pool**: a Shamir polynomial for each key, and one for each slot. -/
noncomputable def poolDealer (f : Nat) (pt inv : Pt → K) (cor : Pt → Bool) (us : List (J → X)) (xs : List X)
    {Y : Src Pt Pb (J → X) A C} (Z : Born Y.init Y.hon Y.adv) := Dl.dealerAt (sham f pt inv []) cor (poolCoins K us xs f) Z
omit [Mod K O] in
/-- **A slot is shared once**: for the coins of a slot, the share of a party is one share of its value, the same under all keys. -/
theorem pool_once (f : Nat) (pt inv : Pt → K) (us : List (J → X)) (xs : List X) (g : Nat) (ρ) (h : (poolCoins K us xs f (g + 1)).Supp ρ) :
    ∃ ρ', (coins K (unif xs) f).Supp ρ' ∧ ∀ x i k,
      plain (sham f pt inv []) (fun _ => x) ρ i k = fun _ => plain (sham f pt inv []) x ρ' i k := by
  obtain ⟨ρ', h', rfl⟩ := supp_map h
  exact ⟨ρ', h', fun x i k => by unfold plain; rw [row_const]; split <;> rfl⟩
variable {f : Nat} {pt inv : Pt → K} {bad : List Pt} {us : List (J → X)} {xs : List X} {Y : Src Pt Pb (J → X) A C}
omit [Mod K O] in
/-- **The dealer of a pool realizes the dealing** whose sharing of 1 vanishes on bad. -/
theorem pool_deals (un : us.Nodup) (um : ∀ x, x ∈ us) (xn : xs.Nodup) (xm : ∀ x, x ∈ xs) (Z : Born Y.init Y.hon Y.adv) (hZ : Common Z)
    {cor : Pt → Bool} (h : Few f pt inv bad cor) (x0 : J → X) :
    Realizes 0 (poolDealer f pt inv cor us xs Z) (Dl.simAt Pt cor (poolCoins K us xs f) Z.born) ((deal (sham f pt inv bad) cor x0).on Y) :=
  Dl.dealerAt_realizes (S := sham f pt inv bad) Y Z (fun _ => rfl) h.hides fun s a r g v hr e k G => match g, e, k with
    | 0, _, _ => Dl.coins_exact un um _ _ G
    | g + 1, e, k => by
      obtain ⟨x, rfl⟩ := hZ s a r g v hr e k
      simp only [poolCoins, E_map, shift_const]
      exact Dl.coins_exact xn xm _ _ _
/-- **Shamir openings among 2f + 1 parties on the dealer of a pool realize F_open.** -/
theorem pool_dealt (un : us.Nodup) (um : ∀ x, x ∈ us) (xn : xs.Nodup) (xm : ∀ x, x ∈ xs) (Z : Born Y.init Y.hon Y.adv) (hZ : Common Z)
    (B : BoxPar Pt (J → X) O) (h : Few f pt inv bad B.cor) (hQ : ∀ W, B.Q W → Big (2 * f + 1) W) (hL : Linear K B) :
    Realizes 0 (engine (L := L) (sham f pt inv []) B (poolDealer f pt inv B.cor us xs Z))
      ((((Dl.simAt Pt B.cor (poolCoins K us xs f) Z.born).left _ _).right _ _).comp (sim (sham f pt inv bad) B.cor A C)) ((box B).on Y) :=
  lss_of (sham f pt inv bad) B h.hides (h.quorum hQ) hL (pool_deals un um xn xm Z hZ h B.x0)
/-- The same layer serves. -/
theorem pool_dealt_serves (um : ∀ x, x ∈ us) (xm : ∀ x, x ∈ xs) (Z : Born Y.init Y.hon Y.adv)
    (B : BoxPar Pt (J → X) O) (h : Few f pt inv bad B.cor) (hQ : ∀ W, B.Q W → Big (2 * f + 1) W) (hL : Linear K B) (cap : Option Nat) :
    Realizes 0 ((Arr.fair B Late.whole cap).on Y) (Lss.relay (sham f pt inv []) B.cor (fun i r _ e => (i, r, e)) A C)
      (engine (L := L) (sham f pt inv []) B (poolDealer f pt inv B.cor us xs Z)) :=
  lss_serves (Dl.dealsAt B.cor B.x0 Y Z (fun _ => rfl) fun g => match g with
    | 0 => Dl.unif_coins_mass um f
    | _ + 1 => (Unif.map_mass _ _).trans (Dl.unif_coins_mass xm f)) (h.quorum hQ) hL cap
/-- **Schnorr with late R, one pool of nonces for many keys, each nonce shared once by a dealer.** -/
theorem pool_schnorr_dealt {Y : Type} [Mod K Y] (S : Sig.Sigma K X Y In HX HY) {u : List J} (hn : u.Nodup) (hu : ∀ j, j ∈ u) (j0 : J)
    (un : us.Nodup) (um : ∀ x, x ∈ us) (xn : xs.Nodup) (xm : ∀ x, x ∈ xs) (P : Pol Pt) (h : Few f pt inv bad P.cor) (n : Nat)
    {uY : List HY} (hY : uY ≠ []) (T) :
    let B : BoxPar Pt (J → X) (Y × X) := linBox K P.cor (Big (2 * f + 1))
    let Z := Dl.stdBorn (many (S.alg (Pt := Pt)) 0 u).gen (many S.alg 0 u).pub (fun _ => (unif S.uX).map fun x _ => x)
      (fun W _ => Sig.mkSlot W) n
    let σ := (((Dl.simAt Pt P.cor (poolCoins K us xs f) Z.born).left _ _).right _ _).comp (sim (sham f pt inv bad) P.cor _ _)
    forge P true (fun p m o => S.vf (p m.1) m.2 o)
        (scheme (pool (Sig.late S) j0) P uY (engine (sham f pt inv []) B (poolDealer f pt inv P.cor us xs Z))) T ≤
      lsum u fun j => cma S.alg S.vf uY (single S.alg 0 u j (Ev.toCma (Simu.absorb
        ((((σ.left HX HY).right _ _).comp (simRun (pool (Sig.late S) j0) P B _ _)).comp
          (simStd (pool (Sig.late S) j0) P (fun W _ => Sig.mkSlot W) some n (poolSim (Sig.simLate (K := K))))) T))) := by
  intro B Z σ
  have := (pool_schnorr S hn hu j0 P (Big (2 * f + 1)) n hY
    (pool_dealt un um xn xm Z (std_common _ _ _ _ _) B h (fun _ q => q) fun _ _ a => a) T).2
  rwa [Rat.add_zero] at this
end ring

section mac
variable [Field K] [Mod K X] [Mod K O]
/-- Coefficients and values β: uniform on us for the keys, and for a slot uniform on xs, drawn once, and the same under all keys. -/
noncomputable def poolLaw (K : Type) [Field K] [Mod K X] (all : List Pt) (us : List (J → X)) (xs : List X) (f lam : Nat) :
    Nat → Dist (Mac.Deal Pt Pt (J → X))
  | 0 => Mac.dealLaw (coins K (unif us) f) (Mac.betaLaw K all all us lam)
  | _ + 1 => (Mac.dealLaw (coins K (unif xs) f) (Mac.betaLaw K all all xs lam)).map fun d => (fun t _ => d.1 t, fun i j k t _ => d.2 i j k t)
omit [Mod K O] in
theorem match_const {S : Par Pt R K} {cor : Pt → Bool} {ω : Mac.Keys Pt K} {x : X} {d d' : Mac.Deal Pt R X} (h : Mac.Match S cor ω x d d') :
    Mac.Match S cor ω (fun _ : J => x) (fun t _ => d.1 t, fun i j k t _ => d.2 i j k t) (fun t _ => d'.1 t, fun i j k t _ => d'.2 i j k t) := by
  have z := fun k a => congrFun (row_const (J := J) S 0 0 d'.1 k) a
  refine ⟨fun k => funext fun a => ?_, fun i j k t => funext fun a => ?_⟩
  · exact (congrFun (row_const S 0 x d.1 k) a).trans ((h.1 k).trans (congrArg (· + Mod.smul (S.ell 0 k) x) (z k a)).symm)
  · refine (h.2 i j k t).trans ?_
    cases cor j
    · exact congrArg (fun y => d'.2 i j k t + Mod.smul (-ω j i t) (y + Mod.smul (S.ell 0 k) x)) (z k a).symm
    · rfl
variable {f lam : Nat} {pt : Pt → K} {all : List Pt} {uK : List K} {us : List (J → X)} {xs : List X} {Y : Src Pt Pb (J → X) A C}
/-- **MAC openings among f + 1 parties on the dealer of a pool**, with one polynomial and one set of MACs for each slot. -/
theorem pool_mac_dealt (n : Nat) (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j) (B : BoxPar Pt (J → X) O)
    (ha : all.Nodup) (hm : ∀ i, i ∈ all) (few : (all.filter B.cor).length ≤ f) (hQ : ∀ W, B.Q W → Big (f + 1) W) (hL : Linear K B)
    (hn : uK.Nodup) (hK : ∀ a, a ∈ uK) (un : us.Nodup) (um : ∀ x, x ∈ us) (xn : xs.Nodup) (xm : ∀ x, x ∈ xs)
    (Z : Born Y.init Y.hon Y.adv) (hZ : Common Z) :
    let S := sham f pt fun i => (pt i)⁻¹
    let D := poolLaw K all us xs f lam
    let M := Mac.engine (L := L) (S []) B lam n (Mac.dealerAt (S []) B.cor (Mac.keyLaw all uK lam) D Z)
    Realizes (n * ((uK.length : Rat)⁻¹) ^ lam) M
      ((((Mac.dealSimAt (S (all.filter B.cor)) B.cor (Mac.keyLaw all uK lam) D Z.born).left _ _).right _ _).comp
        (Mac.sim (S (all.filter B.cor)) B.cor lam n (fun _ => none, none) A C)) ((box B).on Y) ∧
    Realizes 0 ((Arr.fair B Late.whole (some n)).on Y)
      (Mac.relay (S (all.filter B.cor)) B.cor (Mac.fromHoldings (S []) B.cor) fun a => inR (call a)) M := by
  intro S D M
  have hS : (S (all.filter B.cor)).Hides B.cor :=
    shamir_hides (fun i => by have := Field.mul_inv_cancel (h0 i); grind) (fun _ => few) fun j x => List.mem_filter.2 ⟨hm j, x⟩
  have sets : Mac.Sets (S (all.filter B.cor)) B.Q := Mac.shamir_sets (fun i j e _ => ⟨(pt i - pt j)⁻¹, by
      have := Field.mul_inv_cancel (a := pt i - pt j) fun z => h1 i j e (by grind); grind⟩)
      fun W q => ⟨(hQ W q).1, 0, fun _ _ => rfl, (hQ W q).2⟩
  have ne := List.ne_nil_of_mem (hK 0)
  refine ⟨Mac.mac_dealerAt Y (S (all.filter B.cor)) B Z (fun _ => rfl) hS hL Mac.free_field (Mac.indep_unif hm ne lam)
    (Mac.guess_unif ha hm hn lam) (Rat.pow_nonneg (natInv_nonneg _)) (fun s a r g v hr e k ω hω φ φ' le => ?_) n sets,
    Mac.serves (Mac.givesAt (S := S (all.filter B.cor)) Z B.x0 (fun _ => rfl) hS (Mac.keyLaw_mass all ne lam) fun g => ?_) hS sets hL n⟩
  · match g, e, k with
    | 0, _, _ => exact Mac.deal_turn (S := S (all.filter B.cor)) (Dl.fair_unif (S (all.filter B.cor)) un um) (Mac.flatB_unif ha hm ha hm un um lam) hω v φ φ' le
    | g + 1, e, k =>
      obtain ⟨x, rfl⟩ := hZ s a r g v hr e k
      simp only [D, poolLaw, E_map]
      exact Mac.deal_turn (S := S (all.filter B.cor)) (Dl.fair_unif (S (all.filter B.cor)) xn xm) (Mac.flatB_unif ha hm ha hm xn xm lam) hω x _ _
        fun d d' m => le _ _ (match_const m)
  · cases g
    · exact Mac.dealLaw_mass all all (List.ne_nil_of_mem (um fun _ => 0)) f lam
    · exact (Unif.map_mass _ _).trans (Mac.dealLaw_mass all all (List.ne_nil_of_mem (xm 0)) f lam)
end mac

open Arith in
/-- The premises hold for any finite sets of keys and values, and for three parties, one of them corrupt, at the points 1, 2, 3 of Z_7. -/
theorem pool_dealt_met (J X : Type) [FinT J] [FinT X] :
    (∃ us : List (J → X), us.Nodup ∧ ∀ x, x ∈ us) ∧
    Few (K := Zp 7) 1 (fun i => [1, 2, 3].getD i.val 0) (fun i => [1, 4, 5].getD i.val 0) [0] (fun i : Fin 3 => i = 0) ∧ Big (2 * 1 + 1) ([0, 1, 2] : List (Fin 3)) :=
  ⟨⟨univ _, nodup_univ, mem_univ⟩, ⟨by decide, fun i j n => ⟨_, (by decide : ∀ i j : Fin 3, i ≠ j →
    (([1, 2, 3].getD i.val 0 - [1, 2, 3].getD j.val 0 : Zp 7) ^ 5 * ([1, 2, 3].getD i.val 0 - [1, 2, 3].getD j.val 0) = 1)) i j n⟩,
    by decide, by decide⟩, by decide, by decide⟩

end Frm.Key
