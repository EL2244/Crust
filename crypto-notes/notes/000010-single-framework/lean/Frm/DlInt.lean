import Frm.EvLat
import Frm.DlNear
import Frm.EvPaillier
import Frm.LssServeInst
namespace Frm.Dl
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Ev Frm.Std
variable {Pt K Pb X O L Nm In HX HY : Type}

/-- Replicated shares for the sets numbered below n. Only the sharing of 1 in the proofs reads t. -/
noncomputable abbrev rep (K : Type) [CommRing K] (n : Nat) (sets : Nat → List Pt) (t : Nat := 0) : Par Pt Nat K :=
  replicated K (fun _ => 0) (fun _ => n) (fun _ => sets) fun _ => t
/-- Each of the n sets has at most f parties, set t holds the corrupt parties, and sessions have at least 2f + 1 distinct parties. -/
structure Covers (n f : Nat) (sets : Nat → List Pt) (t : Nat) (cor : Pt → Bool) (Q : List Pt → Prop) : Prop where
  small : ∀ s, s < n → (sets s).length ≤ f
  bad : t < n ∧ ∀ j, cor j = true → j ∈ sets t
  big : ∀ W, Q W → W.Nodup ∧ 2 * f + 1 ≤ W.length
variable {n f t : Nat} {sets : Nat → List Pt}
/-- **Replicated sharing over any commutative ring** hides and recovers among 2f + 1 parties. -/
theorem Covers.spec [CommRing K] {cor Q} (h : Covers n f sets t cor Q) :
    (rep K n sets t).Hides cor ∧ (rep K n sets t).Quorum cor Q := by
  obtain ⟨ht, hb⟩ := h.bad
  refine ⟨replicated_hides (fun _ => ht) hb, replicated_quorum (fun _ => by omega) fun W w => ⟨0, fun _ _ => rfl, fun s hs => ?_⟩⟩
  refine Classical.byContradiction fun no => ?_
  have := Arr.count_in (p := fun i => decide (i ∈ W)) (l := sets t ++ sets s) (h.big W w).1 fun i k => by
    cases c : cor i
    · exact List.mem_append_right _ (Classical.byContradiction fun m => no ⟨i, of_decide_eq_true k, c, m⟩)
    · exact List.mem_append_left _ (hb i c)
  rw [List.filter_eq_self.2 fun _ k => _root_.decide_eq_true k, List.length_append] at this
  have := h.small t ht; have := h.small s hs; have := (h.big W w).2; omega
def subs : List Pt → List (List Pt) | [] => [[]] | a :: l => subs l ++ (subs l).map (a :: ·)
theorem filter_subs (p : Pt → Bool) : ∀ l, l.filter p ∈ subs l
  | [] => List.mem_singleton.2 rfl
  | a :: l => by
    cases c : p a <;> simp only [List.filter_cons, c, subs, if_true, Bool.false_eq_true, if_false]
    · exact List.mem_append_left _ (filter_subs p l)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, filter_subs p l, rfl⟩)
/-- One family of sets, the sets of at most f parties, serves each corrupt set of at most f parties. -/
theorem covers_all {all : List Pt} (ha : ∀ i, i ∈ all) (f : Nat) : ∃ n sets, ∀ cor : Pt → Bool, (all.filter cor).length ≤ f →
    ∃ t, Covers n f sets t cor fun W => W.Nodup ∧ 2 * f + 1 ≤ W.length := by
  let F := (subs all).filter fun l => decide (l.length ≤ f)
  refine ⟨F.length, fun s => F.getD s [], fun cor h => ?_⟩
  obtain ⟨t, ht, e⟩ := List.getElem_of_mem (List.mem_filter.2 ⟨filter_subs cor all, _root_.decide_eq_true h⟩ : _ ∈ F)
  refine ⟨t, fun s hs => ?_, ⟨ht, fun j c => ?_⟩, fun _ w => w⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
    exact _root_.of_decide_eq_true (List.mem_filter.1 (List.getElem_mem hs)).2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, e]; exact List.mem_filter.2 ⟨ha j, c⟩

section
variable [CommRing K] [Mod K X] [Mod K O]
/-- Openings on replicated shares of the key from a dealer with coins d, and their simulator. -/
noncomputable def repLayer (K : Type) [CommRing K] [Mod K X] [Mod K O] (L : Type) (n : Nat) (sets : Nat → List Pt) (B : BoxPar Pt X O)
    (d gen : Dist X) (pub : X → Pb) (mk : List Pt → Pb) :=
  engine (L := L) (rep K n sets) B (dealerG (rep K n sets) B.cor (coins K d (n - 1)) (stdBorn gen pub (fun _ => .pure B.x0) mk 0))
noncomputable def repSim (K : Type) [CommRing K] [Mod K X] (L O : Type) [Mod K O] (n : Nat) (sets : Nat → List Pt) (t : Nat)
    (cor : Pt → Bool) (d : Dist X) (pub : X → Pb) (mk : List Pt → Pb) :=
  (((simG Nat cor (coins K d (n - 1)) (stdBorn .zero pub (fun _ => .zero) mk 0).born).left _ _).right _ _).comp
    (sim (L := L) (X := X) (O := O) (rep K n sets t) cor (SA Pt) (Pb ⊕ Bool))
omit [CommRing K] [Mod K X] [Mod K O] in
theorem key_bounded {gen : Dist X} (pub : X → Pb) (D) (mk : List Pt → Pb) {V : X → Prop} (h : ∀ k, gen.Supp k → V k) :
    Bounded (stdBorn gen pub D mk 0) 1 V fun s : SSt Pt X => V s.k where
  init s hs := by obtain ⟨k, hk, rfl⟩ := supp_map hs; exact h k hk
  step s a r hr j := by
    cases a <;> dsimp only [stdSrc] at hr
    · rw [supp_pure hr]; exact j
    · rw [supp_pure hr]; exact j
    · rw [if_neg (by omega)] at hr; rw [supp_pure hr]; exact j
    · split at hr <;> (rw [supp_pure hr]; exact j)
  born s a r g x hr j e v := by
    cases a <;> dsimp only [stdSrc] at hr
    · cases e
    · rw [supp_pure hr] at v; cases e; cases v; exact ⟨Nat.one_pos, j⟩
    · rw [if_neg (by omega)] at hr; rw [supp_pure hr] at e; cases e
    · cases e
/-- **Openings on replicated shares of the key, from a dealer whose coins hide each key up to ε**, realize F_open among 2f + 1
parties with error (n − 1) ε, over any commutative ring. -/
theorem rep_realizes {B : BoxPar Pt X O} (h : Covers n f sets t B.cor B.Q) (hL : Linear K B) {d gen : Dist X} {ε : Rat} (hε : 0 ≤ ε)
    (hd : ∀ k, gen.Supp k → Slides K ε d k) (pub : X → Pb) (mk : List Pt → Pb) :
    Realizes ((n - 1 : Nat) * ε) (repLayer K L n sets B d gen pub mk) (repSim K L O n sets t B.cor d pub mk)
      ((box B).on (stdSrc gen pub (fun _ => .pure B.x0) mk 0)) := by
  have nr : ∀ k, gen.Supp k → Near (rep K n sets t) (coins K d (n - 1)) ((n - 1 : Nat) * ε) k := fun k hk =>
    coins_near hε _ _ fun j _ => by
      show Slides K ε d (Mod.smul (if j + 1 = t then (1 : K) else 0) k)
      split
      · rw [Mod.one_smul]; exact hd k hk
      · intro g _; rw [Mod.zero_smul, E_map]; simp only [madd_zero (K := K)]; grind
  have := lss_of (L := L) (rep K n sets t) B h.spec.1 h.spec.2 hL (dealer_near (x0 := B.x0) _ (stdBorn gen pub (fun _ => .pure B.x0) mk 0)
    (fun _ => rfl) h.spec.1 (Rat.mul_nonneg Rat.natCast_nonneg hε) (key_bounded pub _ mk nr))
  exact Le.mono this (le_of_eq' (by simp))
/-- The same layer serves, if the coins have mass 1. -/
theorem rep_serves {B : BoxPar Pt X O} (h : Covers n f sets t B.cor B.Q) (hL : Linear K B) {d : Dist X} (hd : d.mass = 1) (gen : Dist X)
    (pub : X → Pb) (mk : List Pt → Pb) (cap : Option Nat) :
    Realizes 0 ((Arr.fair B Late.whole cap).on (stdSrc gen pub (fun _ => .pure B.x0) mk 0))
      (relay (rep K n sets) B.cor (fun i r _ e => (i, r, e)) _ _) (repLayer K L n sets B d gen pub mk) :=
  lss_serves_dealer (S := rep K n sets) (h.spec (K := K)).2 hL cap _ _ (fun _ => rfl) (coins_mass hd _)
end

variable {P : Pol Pt} (h : Covers n f sets t P.cor P.ok) (once : Bool) (b c : Nat)
include h
/-- **RSA-FDH on replicated integer shares from a dealer** with coins uniform in [0, c), for keys with entries of size at most b:
a forgery is a forgery against RSA-FDH, up to 3 (n − 1) b / c. -/
theorem rsa_dealt (enc : Nat × Nat → In → HX) {gen : Dist (Int × Int × Int)} (hg : ∀ k, gen.Supp k → RsaKey k)
    (hb : ∀ k, gen.Supp k → k.1.natAbs ≤ b ∧ k.2.1.natAbs ≤ b ∧ k.2.2.natAbs ≤ b) (mk : List Pt → Nat × Nat) {uY : List Nat} (hY : uY ≠ []) (T) :
    let B : BoxPar Pt (Int × Int × Int) Units := linBox Int P.cor P.ok (0, 0, 0)
    let d := both (ival 0 c) (both (ival 0 c) (ival 0 c))
    let Γ := (rsa gen enc).prg (Nm := Nm) once 0
    forge P once (rsaVf enc) (scheme Γ P uY (repLayer Int _ n sets B d gen (fdh gen enc).pub mk)) T ≤ cma (fdh gen enc) (rsaVf enc) uY
      (toCma ((((((repSim Int _ Units n sets t P.cor d (fdh gen enc).pub mk).left HX Nat).right _ _).comp (simRun Γ P B _ _)).comp
        (simStd Γ P mk (fun _ => none) 0 (rsaSim enc))).absorb T)) + (n - 1 : Nat) * (3 * ((b : Rat) / c)) := by
  intro B d Γ
  have z := Ev.div_nn b c
  refine rsa_cma enc hg once P mk hY B rfl (fun _ _ x => x.reads) (rep_realizes (B := B) h (fun _ _ x => x) (by grind) (fun k hk => ?_) _ mk) T
  exact Close.mono ((slides_ival c b (hb k hk).1).both (by grind) ((slides_ival c b (hb k hk).2.1).both z (slides_ival c b (hb k hk).2.2)))
    (le_of_eq' (by grind))
/-- **Paillier decryption on the same shares** realizes the decryption oracle on approved units, up to 4 (n − 1) b / c. -/
theorem pai_dealt {gen : Dist (Int × Int × Int × Int)} (hg : ∀ k, gen.Supp k → PaiKey k)
    (hb : ∀ k, gen.Supp k → k.1.natAbs ≤ b ∧ k.2.1.natAbs ≤ b ∧ k.2.2.1.natAbs ≤ b ∧ k.2.2.2.natAbs ≤ b) (mk : List Pt → Nat)
    {uY : List HY} (hY : uY ≠ []) :
    let B : BoxPar Pt (Int × Int × Int × Int) Units := linBox Int P.cor P.ok (0, 0, 0, 0)
    let d := both (ival 0 c) (both (ival 0 c) (both (ival 0 c) (ival 0 c)))
    let Γ := (paillier gen).prg (Nm := Nm) (HX := HX) once 0
    let pub := fun k : Int × Int × Int × Int => k.2.1.toNat
    Realizes ((n - 1 : Nat) * (4 * ((b : Rat) / c))) (scheme Γ P uY (repLayer Int _ n sets B d gen pub mk))
      (((((repSim Int _ Units n sets t P.cor d pub mk).left HX HY).right _ _).comp (simRun Γ P B _ _)).comp
        (simStd Γ P mk (fun _ => none) 0 (paillier gen).sim)) ((paillier gen).alg.res P once uY) := by
  intro B d Γ pub
  have z := Ev.div_nn b c
  refine ((engine_ideal Γ P B rfl (fun _ _ x => x.reads) uY (rep_realizes (B := B) h (fun _ _ x => x) (by grind) (fun k hk => ?_) pub mk)).trans
    (pai_realizes hg once P mk hY)).mono (le_of_eq' (Rat.add_zero _))
  have k4 := hb k hk
  exact Close.mono ((slides_ival c b k4.1).both (by grind) ((slides_ival c b k4.2.1).both (by grind)
    ((slides_ival c b k4.2.2.1).both z (slides_ival c b k4.2.2.2)))) (le_of_eq' (by grind))
omit h
/-- Over the integers, the setting of a configuration has at most one party. -/
theorem env_int [Mod Int X] [Mod Int O] {a : Arr.Arr} (E : Arr.Env a Int X O) : a.N ≤ 1 := Nat.le_of_not_lt fun k => by
  have u : ∀ x y : Int, x * y = 1 → y = 1 ∨ y = -1 := fun x y e => by
    have := Nat.eq_one_of_mul_eq_one_left (show x.natAbs * y.natAbs = 1 by rw [← Int.natAbs_mul, e]; rfl); omega
  obtain ⟨w, hw⟩ := E.apart ⟨0, by omega⟩ ⟨1, k⟩ nofun
  have := u _ _ hw; have := u _ _ (E.unit ⟨0, by omega⟩); have := u _ _ (E.unit ⟨1, k⟩); omega

end Frm.Dl
