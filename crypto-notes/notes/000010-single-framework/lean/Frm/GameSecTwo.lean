import Frm.GameSecEx
import Frm.StdKeyMix
import Frm.LssBare
namespace Frm.Sec
open Skel Skel.Prog Skel.Dist Comp Frm.Ev Frm.Std Lean.Grind Arith
open Frm.Mod (smul)
variable {Pt Rw Pb In HX HY K Out Q Y A C Sl L X O G Pr : Type}

section one
variable (Z : Sec K In Q Y HX HY) (P : Pol Pt) (once : Bool)
/-- The distinguisher made of T and the challenger with the key k and the bit b. It outputs the guess, negated if neg. -/
noncomputable def played (k : K) (b neg : Bool) (T : Guess Pt Pb In HX HY Q Y A C) : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) Bool :=
  (Z.challenger P once k b).absorb (T.fair.map fun g => g != neg)
theorem pr_map {H B : Type} (R : Res H B A C) (T : Prog (H ⊕ A) (B ⊕ C) Bool) (f : Bool → Bool) :
    pr R (T.map f) = (T.out R.sys).E fun g => ind (f g) := by
  unfold pr Dist.Pr; rw [Comp.E_out, Comp.E_out]; exact E_congr _ fun s => E_run_map _ _ _ _ _
theorem ar_at {r r' s s' δ δ' : Rat} (h : r ≤ s + δ) (h' : s' ≤ r' + δ') : r - r' ≤ s - s' + (δ + δ') := by grind
variable (F : Alg K Pb In Out HX HY) (uY : List HY) {R : K → Res (SH Pt In HX) (SB Pb HY) A C}
  {σ : Simu A C (FA Pt In HX) (FC Pt Pb In Out HY)}
/-- **Games that hide a bit transfer with errors against two distinguishers**, the game of T with the bit b and the negated game with
the bit b'. The errors may depend on the key, and their means count. -/
theorem transfer_at {δ δ' : K → Rat} {T} {b b' : Bool}
    (h : ∀ k, F.gen.Supp k → RealizesAt (Z.played P once k b false T) (δ k) (R k) σ ((F.at k).res P once uY))
    (h' : ∀ k, F.gen.Supp k → RealizesAt (Z.played P once k b' true T) (δ' k) (R k) σ ((F.at k).res P once uY))
    (r : Z.Runs P once F.gen R T b') :
    Z.real P once F.gen R T b - Z.real P once F.gen R T b' ≤
      Z.single F uY (Z.toSingle P once ((σ.right _ _).absorb T)) b - Z.single F uY (Z.toSingle P once ((σ.right _ _).absorb T)) b' +
        (F.gen.E δ + F.gen.E δ') := by
  rw [← ideal_eq, ← ideal_eq]
  refine ar_at ?_ ?_ <;> unfold Sec.real <;> rw [← E_add] <;> refine E_mono_supp fun k hk => ?_
  · have := (h k hk).under (Z.challenger P once k b)
    rw [RealizesAt, pr_map, pr_map] at this
    simpa [Dist.Pr] using this
  · have := (h' k hk).under (Z.challenger P once k b')
    rw [RealizesAt, pr_map, pr_map] at this
    have e : (fun g : Bool => ind (g != true)) = fun g => 1 - ind (id g) := funext fun g => by cases g <;> simp <;> grind
    have m : (T.fair.out ((Z.challenger P once k b').on (R k)).sys).E (fun _ => 1) = 1 := (fair_mass Z P once k b' _ T).trans (r k hk)
    rw [e, E_sub, E_sub, m] at this
    exact Ev.ar_two this (mass_le_one _)
end one

/-- **Secrecy on an MPC layer with computational security**: δ k and δ' k are the errors of the layer with the key k against the two
distinguishers made of the game of T, the parties and H. -/
theorem engine_secret_at {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim} {ε : Rat}
    (Z : Sec X In Q Y HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ [])
    (hε : 0 ≤ ε) (hs : Shape Γ idx d) (h : OutSim Γ F D mk idx d uY sim ε)
    {E : X → Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ} {δ δ' : X → Rat} {T} {b b' : Bool}
    (hE : ∀ k, F.gen.Supp k → RealizesAt (toLayer Γ P uY (Z.played P Γ.once k b false T)) (δ k) (E k) σ
      ((box B).on (stdSrc (.pure k) F.pub D mk n)))
    (hE' : ∀ k, F.gen.Supp k → RealizesAt (toLayer Γ P uY (Z.played P Γ.once k b' true T)) (δ' k) (E k) σ
      ((box B).on (stdSrc (.pure k) F.pub D mk n)))
    (r : Z.Runs P Γ.once F.gen (fun k => scheme Γ P uY (E k)) T b') :
    let S := (((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simStd Γ P mk idx n sim)
    let T' := Z.toSingle P Γ.once ((S.right _ _).absorb T)
    Z.real P Γ.once F.gen (fun k => scheme Γ P uY (E k)) T b - Z.real P Γ.once F.gen (fun k => scheme Γ P uY (E k)) T b' ≤
      Z.single F uY T' b - Z.single F uY T' b' + (F.gen.E (fun k => δ k + n * ε) + F.gen.E fun k => δ' k + n * ε) :=
  transfer_at Z P Γ.once F uY (fun k hk => engine_alg_key_at P B hc hB n hY hε hs h hk _ (hE k hk))
    (fun k hk => engine_alg_key_at P B hc hB n hY hε hs h hk _ (hE' k hk)) r

variable [CommRing K] [Mod K X] [Mod K O]
theorem bare_live (S : Lss.Par Pt Rw K) (B : BoxPar Pt X O) {Z : Src Pt Pb (Rw → X) A C}
    (l : Live (Lss.engine (L := L) S B Z) any anyA any (fun _ => 0) 0) :
    Live (Lss.engineV (L := L) S B (fun _ => False) Z) any anyA any (fun _ => 0) 0 := by
  obtain ⟨I, l⟩ := l
  refine ⟨I, l.mono, l.mass, l.init, l.hon, fun m s q i a b => ?_⟩
  rcases q with q | q
  · have e : (Lss.engineV (L := L) S B (fun _ => False) Z).adv s (.inl q) =
        ((Dist.pure ((false, s.1), s.2)).map fun r => (r.1.1, r.1.2, r.2)).map fun r => (.inl r.1, r.2) := by
      simp only [Lss.engineV, Lss.partiesV, wrap, Lss.paV, if_false, Prog.run]
    rw [e]
    exact ⟨(Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans (mass_pure _)), fun r hr => by
      obtain ⟨y, hy, rfl⟩ := supp_map hr; obtain ⟨z, hz, rfl⟩ := supp_map hy; cases supp_pure hz; exact i⟩
  · exact l.adv m s (.inr q) i a b

/-- The evaluation class on reusable slots, on shares from an ordinary dealer, with unchecked opening shares. -/
noncomputable def bareEval (E : Lev X Pb In O Out HX HY) (P : Pol Pt) (uY : List HY) (S : Lss.Par Pt Rw K) (u : List X)
    (mk : List Pt → Pb) (k : X) :=
  scheme (E.prg (Nm := Unit) false 0) P uY (Lss.engineV S (linBox K P.cor P.ok 0) (fun _ => False)
    (Dl.dealer S P.cor (Lss.coins K (unif u) (S.dim 0)) (.pure k) E.pub (fun _ => .pure 0) mk 0))
noncomputable def bareSim (E : Lev X Pb In O Out HX HY) (P : Pol Pt) (S : Lss.Par Pt Rw K) (u : List X) (mk : List Pt → Pb) :=
  (((((((Dl.simD (R := Rw) (Pb := Pb) P.cor (Lss.coins K (unif u) (S.dim 0))).left _ _).right _ _).comp
    (Lss.simV S P.cor (fun _ => False) _ _)).left HX HY).right _ _).comp
    (simRun (E.prg (Nm := Unit) false 0) P (linBox K P.cor P.ok 0) _ _)).comp (simStd (E.prg false 0) P mk (fun _ => none) 0 E.sim)
/-- **Secrecy of the evaluation class in one round, for any allowed sets.** With unchecked opening shares, the corrupt parties only have
to be unqualified. -/
theorem bare_secret (E : Lev X Pb In O Out HX HY) (Z : Sec X In Q Y HX HY) (hZ : ∀ k b q, Tot any anyA (Z.chal k b q) fun _ => True)
    (P : Pol Pt) {uY : List HY} (hY : uY ≠ []) (S : Lss.Par Pt Rw K) (hc : ∀ i, S.com i = 0) (hS : S.Hides P.cor)
    {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (mk : List Pt → Pb) {T} (t : Tot any anyA T fun _ => True) (b b' : Bool) :
    let R := bareEval E P uY S u mk
    let B := Z.toSingle P false (((bareSim E P S u mk).right _ _).absorb T)
    Z.real P false E.gen R T b - Z.real P false E.gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b' := by
  have := engine_secret P (F := E.alg) Z (linBox K P.cor P.ok 0) rfl (fun _ _ h => h.reads) 0 hY Rat.le_refl Rat.le_refl
    (E.shape (Nm := Unit) false 0) (E.outSim false 0 (fun _ => .pure 0) mk uY) (u := 0)
    (fun k _ => ⟨Lss.mixed_of S _ (fun _ => False) hS (fun _ h => h.elim) (fun _ _ h => h)
        (Dl.dealer_realizes hc hS (Dl.fair_unif S hn hm)),
      bare_live S _ (dealer_live S _ (Lss.coins_mass (mass_unif (List.ne_nil_of_mem (hm 0))) _) (mass_pure _) (fun _ => mass_pure _) 0 0)⟩) hZ
    (Tot.weaken t fun q _ => by rcases q with _ | _ | _ | _ | _ <;> trivial)
    (by rw [show Sum.elim _ _ = fun _ => 0 from funext fun q => by rcases q with _ | _ | _ | _ | _ <;> rfl]; exact budget_zero _ _) b b'
  refine Rat.le_trans this (le_of_eq' ?_)
  rw [show (2 : Rat) * (0 + (0 : Nat) * 0) = 0 by simp]
  exact Rat.add_zero _

section
variable [Mod K G] (P : Pol Pt) (S : Lss.Par Pt Rw K) (hc : ∀ i, S.com i = 0) (hS : S.Hides P.cor) {u : List K} (hn : u.Nodup)
  (hm : ∀ x, x ∈ u) (mk : List Pt → G) (gen : Dist K) (g : G)
include hc hS hn hm
/-- Threshold ElGamal decryption in one round, for any allowed sets. -/
theorem elgamal_bare (valid : G → G × G × Pr → HP HX HY Bool) (pf : G → K → G → Prog HX HY Pr)
    (hp : ∀ p r μ, Tot any anyA (pf p r μ) fun _ => True) {uY : List HY} (hY : uY ≠ []) (Z)
    (hZ : Z = cca (smul · g) (egEnc u g pf) ∨ Z = cpa (smul · g) (egEnc u g pf)) {T} (t : Tot any anyA T fun _ => True) (b b' : Bool) :
    let E := elgamal gen g valid
    let R := bareEval E P uY S u mk
    let B := Z.toSingle P false (((bareSim E P S u mk).right _ _).absorb T)
    Z.real P false gen R T b - Z.real P false gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b' :=
  bare_secret (elgamal gen g valid) Z (fun k b q => by
    rcases hZ with rfl | rfl <;> exact ⟨mass_unif (List.ne_nil_of_mem (hm 0)), fun r _ => (hp _ r _).map fun _ _ => trivial⟩)
    P hY S hc hS hn hm mk t b b'
/-- The threshold PRF x · H(m) in one round, for any allowed sets. -/
theorem prf_bare (enc : G → In → HX) {uY : List G} (hY : uY ≠ []) {T} (t : Tot any anyA T fun _ => True) (b b' : Bool) :
    let E := bls gen g enc
    let Z := prf E.alg ((unif uY).map some)
    let R := bareEval E P uY S u mk
    let B := Z.toSingle P false (((bareSim E P S u mk).right _ _).absorb T)
    Z.real P false gen R T b - Z.real P false gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b' :=
  bare_secret (bls gen g enc) _ (fun k b q => by
    cases b
    · exact ⟨(Unif.map_mass _ _).trans (mass_unif hY), fun _ _ => trivial⟩
    · exact (tot_hp _).map fun _ _ => trivial) P hY S hc hS hn hm mk t b b'
end

/-- Shamir's scheme of degree 1 at the points 1, 2, 3 of the field of 7 elements, described for the corrupt party 0. -/
def shamir7 : Lss.Par (Fin 3) (Fin 3) (Zp 7) :=
  Lss.shamir (fun _ => 0) (fun _ => 1) (fun i => if i = 0 then 1 else if i = 1 then 2 else 3)
    (fun i => if i = 0 then 1 else if i = 1 then 4 else 5) fun _ => [0]
/-- It meets the premises on the sharing: the party 0 learns nothing, and the honest members of the set of all parties recover. -/
theorem shamir7_fits : (∀ i, shamir7.com i = 0) ∧ shamir7.Hides (· = 0) ∧ shamir7.Quorum (· = 0) (· = [0, 1, 2]) :=
  ⟨fun _ => rfl, Lss.shamir_hides (by decide) (fun _ => Nat.le_refl _) (by decide),
    Lss.shamir_quorum (fun i j h _ => ⟨_, Field.inv_mul_cancel (by revert i j; decide)⟩)
      fun W e => e ▸ ⟨by decide, 0, fun _ _ => rfl, by decide⟩⟩

end Frm.Sec
