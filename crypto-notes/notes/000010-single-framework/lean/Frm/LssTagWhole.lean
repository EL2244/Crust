import Frm.LssTagMore
import Frm.LssTagServeInst
import Frm.MacCap
import Frm.DlInt
namespace Frm.Tag
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum Frm.Dl Frm.Ev Frm.Std

section whole
variable {Pt Z H B H' B' N D A C : Type}
/-- The index is the whole payload, and the tag is the dealt value itself, one of m + 1 numbers. -/
def whole (Z : Type) (m : Nat) : Code Z Z Unit Unit (Fin (m + 1)) := ⟨id, fun _ => (), fun _ _ => 0⟩
/-- Such tags from uniform values, and their simulator. -/
noncomputable abbrev values (Z : Type) (m : Nat) (cor : Pt → Bool) :=
  macs (Fin (m + 1)) (whole Z m) cor (unif (List.finRange (m + 1))) (.pure fun _ _ => ())
noncomputable abbrev simValues (m : Nat) (cor : Pt → Bool) (s : Shape Pt Z N D) (A C : Type) :=
  sim (Fin (m + 1)) (whole Z m) cor (unif (List.finRange (m + 1))) (.pure fun _ _ => ()) s A C
theorem sound_whole (m : Nat) (cor : Pt → Bool) :
    Sound (Fin (m + 1)) (whole Z m) cor (unif (List.finRange (m + 1))) (.pure fun _ _ => ()) ((m + 1 : Nat) : Rat)⁻¹ := by
  refine ⟨fun _ _ a _ => a, fun G => by simp only [E_pure], flat_unif _ (List.nodup_finRange _) List.mem_finRange,
    fun _ _ _ _ _ ne => absurd rfl ne, fun y => ?_⟩
  have := Rat.mul_le_mul_of_nonneg_left (Mac.point_le (List.nodup_finRange (m + 1)) y) (natInv_nonneg (m + 1))
  rw [Rat.mul_one] at this
  simp only [Pr, E_unif, List.length_finRange]
  exact this
/-- **Uniform values for each sender, receiver, whole message and number replace ideal tags**, whatever the messages are, with
error n / (m + 1) for n deliveries. -/
theorem whole_le (m : Nat) (cor : Pt → Bool) {π : Proto H' B' N D (H ⊕ TgH Pt Z) (B ⊕ Bool)} {s : Shape Pt Z N D} (hπ : Fits π s)
    (Y : Res H B A C) (n : Nat) :
    LeB (s.cost _) n (n * ((m + 1 : Nat) : Rat)⁻¹) ((withMacs cor π s).on (Y.par (values Z m cor)))
      ((simValues m cor s A C).on (π.on (Y.par (tags cor Z)))) :=
  macs_le (sound_whole m cor) (natInv_nonneg _) hπ Y n
end whole

section rep
variable {Pt K Pb X O L : Type} [CommRing K] [Mod K X] [Mod K O] {J f t : Nat} {sets : Nat → List Pt}
theorem parties_all {R : Type} (S : Par Pt R K) (B : BoxPar Pt X O) :
    parties (Pb := Pb) (L := L) S B = partiesV S B fun _ => True := by
  unfold partiesV parties; congr 1; funext s q; simp only [paV, paN, if_true]
/-- Openings on J replicated shares of the key, with tags from dealt values. -/
noncomputable def repOpens (K : Type) [CommRing K] [Mod K X] [Mod K O] (L : Type) (m J : Nat) (sets : Nat → List Pt)
    (B : BoxPar Pt X O) (d gen : Dist X) (pub : X → Pb) (mk : List Pt → Pb) :=
  (withMacs B.cor (parties (L := L) (rep K J sets) B) (openShape Pt Nat L X O)).on
    ((dealerG (rep K J sets) B.cor (coins K d (J - 1)) (stdBorn gen pub (fun _ => .pure B.x0) mk 0)).par (values _ m B.cor))
variable {B : BoxPar Pt X O} (h : Covers J f sets t B.cor B.Q) (hL : Linear K B) {d : Dist X} (m : Nat)
include h hL
/-- **Openings on replicated shares from dealt values alone** realize F_open among 2f + 1 parties over any commutative ring and
for any target, with error n / (m + 1) + (J − 1) ε for n deliveries. -/
theorem rep_tags {gen : Dist X} {ε : Rat} (hε : 0 ≤ ε) (hd : ∀ k, gen.Supp k → Slides K ε d k) (pub : X → Pb) (mk : List Pt → Pb)
    (n : Nat) :
    LeB ((openShape Pt Nat L X O).cost _) n (n * ((m + 1 : Nat) : Rat)⁻¹ + (J - 1 : Nat) * ε) (repOpens K L m J sets B d gen pub mk)
      ((simValues m B.cor (openShape Pt Nat L X O) _ _).on ((repSim K L O J sets t B.cor d pub mk).on
        ((box B).on (stdSrc gen pub (fun _ => .pure B.x0) mk 0)))) :=
  (whole_le m B.cor (parties_all (rep K J sets) B ▸ fits_open _ B _) _ n).trans (Le.simu _ (rep_realizes h hL hε hd pub mk))
/-- The same layer serves, if the coins have mass 1. -/
theorem rep_tags_serve (hd : d.mass = 1) (gen : Dist X) (pub : X → Pb) (mk : List Pt → Pb) (cap : Option Nat) :
    Realizes 0 ((Arr.fair B Late.whole cap).on (stdSrc gen pub (fun _ => .pure B.x0) mk 0))
      ((relay (rep K J sets) B.cor (fun i r _ e => (i, r, e)) _ _).comp
        (bring (Fin (m + 1)) (whole _ m) B.cor (openShape Pt Nat L X O) _ _))
      (repOpens K L m J sets B d gen pub mk) := by
  have a := rep_serves (L := L) h hL hd gen pub mk cap
  unfold repOpens; unfold repLayer engine at a
  rw [parties_all] at a ⊢
  exact (a.trans (macs_serve (mass_pure _) (mass_unif (List.ne_nil_of_mem (List.mem_finRange 0))) (fits_open _ B _) _
    (refuses_open _ B _ _))).mono (le_of_eq' (Rat.add_zero 0))
end rep

section rsa
variable {Pt Nm In HX : Type} {J f t : Nat} {sets : Nat → List Pt} {P : Pol Pt}
/-- **RSA-FDH from dealt values alone**, on a layer that stops after n deliveries: a forgery is a forgery against RSA-FDH, up to
n / (m + 1) + 3 (J − 1) b / c. -/
theorem rsa_tags (h : Covers J f sets t P.cor P.ok) (once : Bool) (b c m n : Nat) (enc : Nat × Nat → In → HX)
    {gen : Dist (Int × Int × Int)} (hg : ∀ k, gen.Supp k → RsaKey k)
    (hb : ∀ k, gen.Supp k → k.1.natAbs ≤ b ∧ k.2.1.natAbs ≤ b ∧ k.2.2.natAbs ≤ b) (mk : List Pt → Nat × Nat) {uY : List Nat}
    (hY : uY ≠ []) (T) :
    let B : BoxPar Pt (Int × Int × Int) Units := linBox Int P.cor P.ok (0, 0, 0)
    let d := both (ival 0 c) (both (ival 0 c) (ival 0 c))
    let Γ := (rsa gen enc).prg (Nm := Nm) once 0
    let s := openShape Pt Nat (Lab (Nm × List Pt) In) (Int × Int × Int) Units
    forge P once (rsaVf enc) (scheme Γ P uY (capped (s.cost _) n (repOpens Int _ m J sets B d gen (fdh gen enc).pub mk))) T ≤
      cma (fdh gen enc) (rsaVf enc) uY (toCma (((((((simValues m P.cor s _ _).comp
        (repSim Int _ Units J sets t P.cor d (fdh gen enc).pub mk)).left HX Nat).right _ _).comp (simRun Γ P B _ _)).comp
        (simStd Γ P mk (fun _ => none) 0 (rsaSim enc))).absorb T)) +
      (n * ((m + 1 : Nat) : Rat)⁻¹ + (J - 1 : Nat) * (3 * ((b : Rat) / c))) := by
  intro B d Γ s
  have z := Ev.div_nn b c
  refine rsa_cma enc hg once P mk hY B rfl (fun _ _ x => x.reads) (Le.trans0 (leB_capped.1
    (rep_tags (B := B) h (fun _ _ x => x) m (by grind) (fun k hk => ?_) _ mk n)) (comp_le _ _ _)) T
  exact Close.mono ((slides_ival c b (hb k hk).1).both (by grind) ((slides_ival c b (hb k hk).2.1).both z (slides_ival c b (hb k hk).2.2)))
    (le_of_eq' (by grind))
/-- **Paillier decryption on the same layer** realizes the decryption oracle on approved units, up to
n / (m + 1) + 4 (J − 1) b / c. -/
theorem pai_tags {HY : Type} (h : Covers J f sets t P.cor P.ok) (once : Bool) (b c m n : Nat) {gen : Dist (Int × Int × Int × Int)}
    (hg : ∀ k, gen.Supp k → PaiKey k)
    (hb : ∀ k, gen.Supp k → k.1.natAbs ≤ b ∧ k.2.1.natAbs ≤ b ∧ k.2.2.1.natAbs ≤ b ∧ k.2.2.2.natAbs ≤ b) (mk : List Pt → Nat)
    {uY : List HY} (hY : uY ≠ []) :
    let B : BoxPar Pt (Int × Int × Int × Int) Units := linBox Int P.cor P.ok (0, 0, 0, 0)
    let d := both (ival 0 c) (both (ival 0 c) (both (ival 0 c) (ival 0 c)))
    let Γ := (paillier gen).prg (Nm := Nm) (HX := HX) once 0
    let pub := fun k : Int × Int × Int × Int => k.2.1.toNat
    let s := openShape Pt Nat (Lab (Nm × List Pt) Nat) (Int × Int × Int × Int) Units
    Realizes (n * ((m + 1 : Nat) : Rat)⁻¹ + (J - 1 : Nat) * (4 * ((b : Rat) / c)))
      (scheme Γ P uY (capped (s.cost _) n (repOpens Int _ m J sets B d gen pub mk)))
      ((((((simValues m P.cor s _ _).comp (repSim Int _ Units J sets t P.cor d pub mk)).left HX HY).right _ _).comp
        (simRun Γ P B _ _)).comp (simStd Γ P mk (fun _ => none) 0 (paillier gen).sim)) ((paillier gen).alg.res P once uY) := by
  intro B d Γ pub s
  have z := Ev.div_nn b c
  refine ((engine_ideal Γ P B rfl (fun _ _ x => x.reads) uY (Le.trans0 (leB_capped.1
    (rep_tags (B := B) h (fun _ _ x => x) m (by grind) (fun k hk => ?_) pub mk n)) (comp_le _ _ _))).trans
    (pai_realizes hg once P mk hY)).mono (le_of_eq' (Rat.add_zero _))
  have k4 := hb k hk
  exact Close.mono ((slides_ival c b k4.1).both (by grind) ((slides_ival c b k4.2.1).both (by grind)
    ((slides_ival c b k4.2.2.1).both z (slides_ival c b k4.2.2.2)))) (le_of_eq' (by grind))
end rsa

section last
variable {Pt F Pb L X O A C : Type} {lam f : Nat} {all : List Pt} {uK : List F}
theorem fits_last {K R : Type} [CommRing K] [Mod K X] [Mod K O] (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat) (V : Req Pt L X O → Prop) :
    Fits (Mac.partiesV (Pb := Pb) S B lam n V) (macShape Pt R L X O) :=
  ⟨fun t q => by
    refine Asks.map ?_ _
    cases q with
    | info i g => exact (asks_inL (fun _ => nofun) _).map _
    | opn i r =>
      simp only [Mac.onCall]; split
      · exact (asks_inL (fun _ => nofun) _).bind fun x => by
          split; exact ((asks_call nofun).bind fun _ => asks_call nofun).inR.map _; trivial
      · trivial
    | get i r => trivial,
   fun t q => by
    show Asks _ (Mac.paV S B lam V t q)
    unfold Mac.paV Mac.paN
    split
    · split
      · exact fun b => b.elim
      · split
        · trivial
        · refine Asks.map ((asks_inL (fun _ => nofun) _).bind fun α => ?_) _
          split
          · exact (asks_check _ fun j m _ _ e => by cases e; exact ⟨nofun, m, rfl⟩).inR.map _
          · trivial
    · trivial⟩
/-- **MAC openings with an unchecked last opening from uniform dealt values alone** have error 2 n |K|^(-lam) for n deliveries. -/
theorem lastMac_ordinary [Field F] [Mod F X] [Mod F O] {w : List (Fin lam → Pt → O)} {pt : Pt → F} (B : BoxPar Pt X O) {u : List X} {Y : Src Pt Pb X A C}
    (Z : Born Y.init Y.hon Y.adv) (h : Full F all uK w) (j₀ : Pt) (n : Nat) (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j)
    (last : L → Prop) (few : (all.filter B.cor).length ≤ f) (hL : Linear F B) (hu : u.Nodup) (hx : ∀ x, x ∈ u) :
    let S := shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => all.filter B.cor
    let V := fun r : Req Pt L X O => ¬ last r.lab ∧ r.W.Nodup ∧ f + 1 ≤ r.W.length
    LeB ((macShape Pt Pt L X O).cost _) n (n * ((uK.length : Rat)⁻¹) ^ lam + n * ((uK.length : Rat)⁻¹) ^ lam)
      ((withMacs B.cor (Mac.partiesV (shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []) B lam n V)
        (macShape Pt Pt L X O)).on ((Mac.shamirDealer f lam pt B.cor all uK u Z).par
          (macs F (macCode F lam L X) B.cor (unif w) (Mac.keyLaw all uK lam))))
      ((sim F (macCode F lam L X) B.cor (unif w) (Mac.keyLaw all uK lam) (macShape Pt Pt L X O) _ _).on
        (((((Mac.dealSim S B.cor (Mac.keyLaw all uK lam) (Mac.dealLaw (coins F (unif u) f) (Mac.betaLaw F all all u lam))
          Z.born).left _ _).right _ _).comp (Mac.simV S B.cor lam n V (fun _ => none, none) A C)).on ((box B).on Y))) :=
  (macs_le (sound_field B.cor h (fun _ _ a b => Prod.ext (Prod.mk.inj a).1 (Prod.ext b (Prod.mk.inj a).2)) j₀)
    (Rat.pow_nonneg (natInv_nonneg _)) (fits_last _ B lam n _) _ n).trans
    (Le.simu _ (Mac.last_dealer_field f lam n h0 h1 B last h.pts.1 h.pts.2 few hL h.fld.1 h.fld.2 hu hx Z))
/-- **Uniform values for whole messages serve as tags in openings on any linear scheme**, with or without MACs, over any
commutative ring, on any source of shares, and for any class V of requests that are delivered. -/
theorem opens_whole {K R : Type} [CommRing K] [Mod K X] [Mod K O] (S : Par Pt R K) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop)
    (m n : Nat) :
    (∀ Y : Src Pt Pb (R → X) A C, LeB ((openShape Pt R L X O).cost _) n (n * ((m + 1 : Nat) : Rat)⁻¹)
      ((withMacs B.cor (partiesV S B V) (openShape Pt R L X O)).on (Y.par (values _ m B.cor)))
      ((simValues m B.cor (openShape Pt R L X O) A C).on (engineV S B V Y))) ∧
    ∀ lam c (Y : Res _ _ A C), LeB ((macShape Pt R L X O).cost _) n (n * ((m + 1 : Nat) : Rat)⁻¹)
      ((withMacs B.cor (Mac.partiesV (Pb := Pb) S B lam c V) (macShape Pt R L X O)).on (Y.par (values _ m B.cor)))
      ((simValues m B.cor (macShape Pt R L X O) A C).on (Mac.engineV S B lam c V Y)) :=
  ⟨fun Y => whole_le m B.cor (fits_open S B V) Y n, fun lam c Y => whole_le m B.cor (fits_last S B lam c V) Y n⟩
end last
end Frm.Tag
