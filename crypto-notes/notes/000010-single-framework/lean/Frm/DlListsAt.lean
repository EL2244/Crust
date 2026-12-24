import Frm.DlListsEx
import Frm.DlVsEx
import Frm.ArrLatEx
import Frm.KeyReshMore
import Frm.LateSumTop
import Frm.SelFinite
namespace Frm.Dl
open Skel Skel.Dist Comp Lean.Grind Arith Frm.Key Frm.Ev
open Frm.Arr (Lists lists_fun lists_prod)
variable {Pt K Pb In Sl L X O HX HY A C : Type}

/-- **Shamir openings on the ordinary dealer realize F_open beside a mask**, on each source that can be dealt. -/
theorem masked_ordinary [CommRing K] [Mod K X] [Mod K O] {f : Nat} {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool}
    (h : Few f pt inv bad cor) {u : List X} (hu : Lists u) (M : Dist X) (p : Pb) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) :
    let Z' := eagerBorn M p Z
    Realizes 0 (Lss.engine (L := L) (O := O) (sham f pt inv []) (linBox K cor (Big (2 * f + 1))) (ordinary f pt inv cor u Z'))
      ((((simO K f cor u Z'.born).left _ _).right _ _).comp (Lss.sim (sham f pt inv bad) cor _ _))
      ((box (linBox K cor (Big (2 * f + 1)))).on ((masked M p).on Y)) :=
  Le.trans0 (open_ordinary hu.1 hu.2 _ (linBox K cor _) h (fun _ b => b) fun _ _ b => b) (Le.simu _ (Le.proto _ (eager_le M p _)))

/-- What the layers on the ordinary dealer draw from, for the records and the openings of Γ over a field with q elements: u lists
all records, the uniform mask on u has Flip and mass 1, fewer than q parties have points, and there are the lists for verified
sums and for tags from dealt keys, the last also for the openings of a resharing. -/
def Draws (F : Type) [Field F] [Mod F X] [Mod F O] {n : Nat} (_ : Prg (Fin (n + 1)) Pb In Sl X O HX HY) (q : Nat) (u : List X) : Prop :=
  Lists u ∧ Flip F (unif u) ∧ (unif u).mass = 1 ∧ (n + 1 < q → ∃ pt inv : Fin (n + 1) → F, Few 0 pt inv [] fun _ => false) ∧
    ∀ lam N, ∃ U : Mac.Vs.Lists (Fin (n + 1)) F X O lam N, U.fld.length = q ∧
    (∃ w : List (Fin lam → Unit → O), Tag.Full F U.pts U.fld w) ∧
    (∃ w : List (Fin lam → Fin (n + 1) → O), Tag.Full F U.pts U.fld w) ∧
    ∃ w : List (Fin lam → Fin (n + 1) → X × O), Tag.Full F U.pts U.fld w
theorem draws {q : Nat} [FermatPrime q] [Mod (Zp q) X] [Mod (Zp q) O] {n : Nat} (Γ : Prg (Fin (n + 1)) Pb In Sl X O HX HY)
    {u : List X} {uO : List O} (hu : Lists u) (hO : Lists uO) {v : O} (hv : v ≠ 0) : Draws (Zp q) Γ q u := by
  have hK : Lists (α := Zp q) (List.finRange q) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  have ⟨a, b⟩ := (flip_uniform (K := Zp q)).1 u hu.1 hu.2
  refine ⟨hu, a, b, fun h => ?_, fun lam N => ?_⟩
  · obtain ⟨pt, z, i⟩ := Arr.points hK (Nat.lt_of_lt_of_eq h List.length_finRange.symm)
    exact ⟨pt, _, few_field z (fun x y e => Classical.byContradiction fun c => i x y c e) (Nat.le_refl 0) fun _ => nofun⟩
  obtain ⟨⟨U, e, c⟩, w, d⟩ := lists_exist hK hu hO hv n lam N
  obtain ⟨_, p⟩ := lists_prod hu.2 hO.2
  obtain ⟨-, w', d'⟩ := lists_exist hK hu p (v := (0, v)) (fun e => hv (congrArg Prod.snd e)) n lam N
  exact ⟨U, (congrArg _ e).trans List.length_finRange, c, ⟨w, U.full.1, U.full.2.1, d.tgs, d.big⟩,
    w', U.full.1, U.full.2.1, d'.tgs, d'.big⟩

/-- Linear openings on the first N records among sets of more than f parties. -/
def upTo (F : Type) [Field F] [Mod F X] [Mod F O] (cor : Pt → Bool) (f N : Nat) : BoxPar Pt X O :=
  ⟨cor, Big (f + 1), fun G φ => Lin F G φ ∧ ∀ g ∈ G, g < N, 0⟩

section rows
variable {q k : Nat} (hq : q = 2 ^ 127 - 1) (hk : k = 2 ^ 10) {l e n : Nat} {Pr : Type}
  {gen : Dist (Fin (l + e) → Fin q)} {pub : (Fin (l + e) → Fin q) → Pb}
  {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → HP HX HY Bool}
  (who : Pb → Option (List (Fin (n + 1)))) (mk : List (Fin (n + 1)) → Pb) (P : Pol (Fin (n + 1))) {uY : List HY} (hY : uY ≠ [])
include hq hk
omit mk P in
/-- **The lists and the mask exist for LWE decryption** at the parameters of rows_numbers. -/
theorem rows_draws [NeZero q] : ∃ _ : FermatPrime q,
    let N := (rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard).gev (Fin q)
    let Γ : Prg _ _ _ _ ((Fin (l + e) → Zp q) × (Fin k → Zp q)) (Fin k → Zp q) _ _ := N.prg who fun _ => 0
    ∃ u, Draws (Zp q) Γ (2 ^ 127 - 1) u := by
  haveI i : FermatPrime q := by rw [hq]; exact prime_m127.fermatPrime (by decide)
  have hK : Lists (α := Zp q) (List.finRange q) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  obtain ⟨_, hS⟩ := lists_fun hK.2 (l + e)
  obtain ⟨_, hO⟩ := lists_fun hK.2 k
  obtain ⟨u, hu⟩ := lists_prod hS.2 hO.2
  exact ⟨i, u, hq ▸ draws _ hu hO (v := fun _ => 1) fun z => Field.zero_ne_one (congrFun z ⟨0, by omega⟩).symm⟩
include hY
omit hq in
theorem rows_ideal [NeZero q] (x0) :
    let N := (rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard).gev (Fin q)
    N.Sound → Realizes (1 / 2 ^ 50) (ideal (N.prg who fun _ => 0) P x0 uY (N.src mk (2 ^ 20)))
      (Std.simStd (N.prg who fun _ => 0) P mk some (2 ^ 20) N.sim) (N.alg.res P true uY) :=
  fun hs => (rows_realizes who P mk (2 ^ 20) hY _ x0 hs).mono (by rw [hk]; decide +kernel)
/-- **LWE decryption on verified sums, with numbers.** The maps of all 2^20 slots are admitted, and with a sound guard late signer
sets on verified sums from the ordinary dealer cost 2^(−50) beside c / q^λ for c deliveries. -/
theorem rows_sums [FermatPrime q] (f : Nat) :
    let N := (rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard).gev (Fin q)
    let Γ : Prg _ _ _ _ ((Fin (l + e) → Zp q) × (Fin k → Zp q)) (Fin k → Zp q) _ _ := N.prg who fun _ => 0
    let B := upTo (Zp q) P.cor f (2 ^ 20 + 1)
    let D := stdBorn N.gen N.pub (fun _ => N.noise) mk (2 ^ 20)
    (∀ a < 2 ^ 20, ∀ p m vs, Std.All (fun o => ∀ φ, o = some φ → B.adm (Γ.G a) φ) (Γ.next a p m vs)) ∧
    ∀ pt inv bad (Z : Late.Par _) (c lam : Nat) (U : Mac.Vs.Lists _ (Zp q) _ _ lam (2 ^ 20 + 1)), Few f pt inv bad P.cor →
      Z.quo = Late.whole → Late.Meets Γ P Z → N.Sound →
      Realizes (c * (1 / (2 ^ 127 - 1)) ^ lam + 1 / 2 ^ 50) (Late.Sum.scheme Γ P Z uY (Mac.Vs.ordinaryVs f pt inv B c U D))
        ((((((Mac.Vs.simVs _ f pt inv bad P.cor c U D.born).right _ _).left _ _).right _ _).comp
          (Late.Sum.sim (fun _ => true) Γ P Z B _ _)).comp (Std.simStd Γ P mk some (2 ^ 20) N.sim)) (N.alg.res P true uY) := by
  intro N Γ B D
  refine ⟨fun a ha p m vs => ?_, fun pt inv bad Z c lam U h hZ hM hs => ?_⟩
  · have r : ∀ g ∈ [0, a + 1], g < 2 ^ 20 + 1 := by simp; omega
    have := Lat.lin (Fin q) (rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard) who rows_linear a p m vs
    exact Std.all_imp (fun o z φ e => ⟨z φ e, r⟩) this
  · have len : U.fld.length = q := ((List.perm_ext_iff_of_nodup U.full.2.1.1 (List.nodup_finRange q)).2 fun x =>
      ⟨fun _ => List.mem_finRange _, fun _ => U.full.2.1.2 x⟩).length_eq.trans List.length_finRange
    have := (Late.Sum.ordinary_realizes Γ P Z B rfl hZ h (fun _ b => b) (fun _ _ b => b.1) c U uY D hM fun _ _ b => b.2).trans
      (rows_ideal hk who mk P hY _ hs)
    rwa [len, show ((q : Nat) : Rat)⁻¹ = 1 / (2 ^ 127 - 1) by rw [hq]; decide +kernel] at this
omit hq in
/-- **LWE decryption after a resharing between two committees, with numbers**: for each modulus q, on the ordinary dealer with a uniform
mask and a sound guard, 2^20 slots cost 2^(−50). -/
theorem rows_reshared [NeZero q] (p : Pb) (nw : Fin (n + 1) → Bool) (deg : Nat → Nat) (pt inv : Fin (n + 1) → Fin q)
    (bad : Nat → List (Fin (n + 1))) (hu : ∀ i, inv i * pt i = 1) (few : ∀ c, (bad c).length ≤ deg c)
    (hc : ∀ j, P.cor j = true → j ∈ bad (nw j).toNat)
    (ap : ∀ i j, i ≠ j → (nw i).toNat = (nw j).toNat → ∃ u, u * (pt i - pt j) = 1) (Q : List (Fin (n + 1)) → Prop)
    (hQ : ∀ W, Q W → W.Nodup ∧ ∃ c, (∀ j ∈ W, (nw j).toNat = c) ∧ deg c + 1 ≤ (W.filter fun j => !P.cor j).length) :
    let N := (rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard).gev (Fin q)
    let Γ := N.prg who fun _ => 0
    let S := fun bad => Lss.shamir (fun i => (nw i).toNat) deg pt inv bad
    ∃ u, Lists u ∧ (unif u).mass = 1 ∧
      let Z := eagerBorn (unif u) p (stdBorn N.gen N.pub (fun _ => N.noise) mk (2 ^ 20))
      N.Sound → Realizes (1 / 2 ^ 50) (scheme Γ P uY (reshWide (Fin q) id P.cor nw Q
          (Lss.engine (S fun _ => []) (linBox (Fin q) P.cor Q) (dealerN (S fun _ => []) P.cor (coinsN (S fun _ => []) u 2) Z))))
        ((((((((((((((simN _ P.cor 2 (coinsN (S fun _ => []) u 2) Z.born).left _ _).right _ _).comp
          (Lss.sim (S bad) P.cor _ _)).left _ _).right _ _).comp
          (simResh (Code.inl (K := Fin q)) (unif u) P.cor nw Q _ _)).right _ _).comp (Pub.simNarrow (wide (Fin q) Pb _ id) _ _)).comp
          ((simStdMoved Pb nw).right _ _)).left HX HY).right _ _).comp (simRun Γ P (linBox (Fin q) P.cor Q) _ _)).comp
          (Std.simStd Γ P mk some (2 ^ 20) N.sim)) (N.alg.res P true uY) := by
  obtain ⟨_, hS⟩ := lists_fun (List.mem_finRange (n := q)) (l + e)
  obtain ⟨_, hO⟩ := lists_fun (List.mem_finRange (n := q)) k
  obtain ⟨u, d⟩ := lists_prod hS.2 hO.2
  have ⟨a, b⟩ := (flip_uniform (K := Fin q)).1 u d.1 d.2
  exact ⟨u, d, b, fun hs => ((engine_ideal _ P (linBox (Fin q) P.cor Q) rfl (lin_reads _ _) uY
    (two_committees p P.cor nw deg pt inv bad hu few hc ap Q hQ d.1 d.2 a)).trans
    (rows_ideal hk who mk P hY _ hs)).mono (le_of_eq' (Rat.zero_add _))⟩
end rows

open Frm.Vec Frm.Pre Standards.Sp800186 in
/-- **Threshold LMS after a resharing**, for the parameters of lmsFin: the maps are linear, the lists and the mask exist, and on the
ordinary dealer with the uniform mask a forgery is a forgery against the stateful scheme. The maps read slots only, so new parties
use no more of the moved record than its public key. -/
theorem lms_reshared (I : Bytes) (n : Nat) : let L := lmsFin I
    (∀ g p m vs, Std.All (fun o => ∀ φ, o = some φ → Lin Half [0, g + 1] φ) ((L.sel.prg (Fin (n + 1))).next g p m vs)) ∧
    ∃ u, Draws Half (L.sel.prg (Fin (n + 1))) P256.n u ∧
      ∀ f pt inv bad (P : Pol (Fin (n + 1))) nw p m (uY : List Nat), Few (K := Half) f pt inv bad P.cor → uY ≠ [] →
        let Z := eagerBorn (unif u) p (preBorn (L.sel.two _) mkS m)
        let Q := Big (2 * f + 1)
        let σ := (((simO Half f P.cor u Z.born).left _ _).right _ _).comp (Lss.sim (sham f pt inv bad) P.cor _ _)
        ∀ T, forge P true (Lms.vf L.verify) (scheme (L.sel.prg _) P uY (reshWide Half id P.cor nw Q
            (Lss.engine (sham f pt inv []) (linBox Half P.cor Q) (ordinary f pt inv P.cor u Z)))) T ≤
          L.euf L.verify uY (L.toEuf (toPre ((((((((((((σ.left _ _).right _ _).comp
            (simResh (Code.inl (K := Half)) (unif u) P.cor nw Q _ _)).right _ _).comp
            (Pub.simNarrow (wide Half (SPb (Fin (n + 1)) (Half × Half) (Half × Half)) _ id) _ _)).comp
            ((simPreMoved _ _ nw).right _ _)).left _ _).right _ _).comp
            (simRun (L.sel.prg _) P (linBox Half P.cor Q) _ _)).comp (simPre (L.sel.prg _) P mkS m selSim))).absorb T))) := by
  obtain ⟨u, hu⟩ := lists_tables (h := 5) (p := 133) (w := 3) (mem_univ (α := Half × Half))
  have d := draws (q := P256.n) ((lmsFin I).sel.prg (Fin (n + 1))) hu hu (v := fun _ => (1, 0))
    fun z => Field.zero_ne_one (congrArg Prod.fst (congrFun z .rand)).symm
  refine ⟨sel_lin _ (by simp only [Lms.sel, lmsFin, Lms.recode, lms]; decide +kernel), u, d, fun f pt inv bad P nw p m uY h hY T => ?_⟩
  have hQ (W) (b : Big (2 * f + 1) W) : ∃ j ∈ W, P.cor j = false := Classical.byContradiction fun c => by
    have := b.1.length_le_of_subset (l₂ := bad) fun j m => h.mem j (by cases e : P.cor j; exact absurd ⟨j, m, e⟩ c; rfl)
    have := h.len; have := b.2; omega
  have := reshare_any_pre p nw _ P hQ d.2.1 m hY Rat.le_refl (sel_shape (lmsFin I).sel) (sel_sim _ uY)
    (masked_ordinary h hu _ p (preBorn _ mkS m)) (Lms.vf (lmsFin I).verify) T
  rw [Rat.mul_zero, Rat.add_zero, Rat.add_zero] at this
  exact Rat.le_trans this (Lms.pre_le_euf _ _ uY _)

end Frm.Dl
