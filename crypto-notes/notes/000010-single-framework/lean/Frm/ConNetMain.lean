import Frm.ConNetReal
import Frm.ConNetCr
import Frm.ConNetDeal
import Frm.ConShamir
import Frm.ConWit
namespace Frm.Con
section
open Skel Skel.Dist
variable {Pt A X Pb S Im : Type}
/-- A dealing that splits still splits when it publishes an image of each share (verification keys). -/
theorem Splits.images {cor : Pt → Bool} {D : Dist (Pb × (Pt → S))} {Y : Split Pt A X Pb S} {DA : Dist A} {vis : A → Pt → S}
    (h : Splits cor D Y DA vis) (f : S → Im) :
    Splits cor (D.map fun k => ((k.1, fun i => f (k.2 i)), k.2))
      ⟨Y.gen, fun a x => (Y.pub a x, fun i => f (Y.sh a x i)), Y.sh⟩ DA vis where
  law G := by
    rw [E_map, h.law fun k => G ((k.1, fun i => f (k.2 i)), k.2)]
    simp only [E_bind, E_map]
  vis := h.vis
end

open Skel Skel.Prog Comp Lean.Grind Frm.Sig
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (early : Bool) (P : Pol Pt) (Z : Shr Pt K) (uY : List HY)

theorem rounds_named (f : V → Y) (v0 : V) (hX : S.uX ≠ []) (hg : S.gen.mass = 1) (hW : ∀ W, P.ok W → W.Nodup) :
    Realizes 0 (rounds S early Z.lam P f uY (named (imgSplit S Z.μ))) (simRounds S early P Z.μ f v0) (crV S P Z f uY) :=
  (rounds_late S early P Z f uY).trans0 ((late_late S early P Z f uY v0).trans0 (Le.simu _ (late_cr S P Z f uY hX hg hW)))

/-- The adversary's calls on a dealt key: steps of signers, the dealer, commitments, the log of tags, H. -/
abbrev NetA (Pt In V Y HX : Type) := (Pt × NA Pt In Y) ⊕ (DA Pt ⊕ ((CLab Pt In × V) ⊕ (Unit ⊕ HX)))
abbrev NetC (Pt In X Y HY : Type) := NC X Y ⊕ (Option (PK Pt Y ⊕ X) ⊕ (Nat ⊕ (List (Pt × Echo Pt In) ⊕ HY)))
/-- The change of variables on the dealer, then the simulator of the rounds. DA' is the distribution of the known part. -/
noncomputable def simNetD (DA' : Dist (Pt → X)) (f : V → Y) (v0 : V) :
    Simu (NetA Pt In V Y HX) (NetC Pt In X Y HY) (RA Pt In X V ⊕ (Empty ⊕ HX)) (RC Pt In X Y ⊕ (Empty ⊕ HY)) :=
  (((simDeal P.cor DA' fun a j => a j).left _ _).right _ _).comp (simRounds S early P Z.μ f v0)

variable {D : Dist (Y × (Pt → X))} {DA' : Dist (Pt → X)}
theorem rounds_crV (f : V → Y) (v0 : V) (hX : S.uX ≠ []) (hg : S.gen.mass = 1) (hW : ∀ W, P.ok W → W.Nodup)
    (hs : Splits P.cor D (linSplit S.gen S.φ Z.μ) DA' fun a j => a j) :
    Realizes 0 (rounds S early Z.lam P f uY (dealer (withImages S D) P.cor)) (simNetD S early P Z DA' f v0) (crV S P Z f uY) :=
  (((dealer_splits (hs.images S.φ)).parL _).serial (signers S early Z.lam P) (rounds_named S early P Z uY f v0 hX hg hW)).mono
    (by decide +kernel)
theorem crV_id : crV S P Z id uY = cr S P Z uY :=
  congrArg (Res.mk _ (cr S P Z uY).init (cr S P Z uY).hon) (funext fun s => funext fun q => by
    rcases q with q | q
    · cases q <;> rfl
    · rfl)
theorem crV_phi : crV S P Z S.φ uY = crK S P Z uY :=
  congrArg (Res.mk _ (cr S P Z uY).init (cr S P Z uY).hon) (funext fun s => funext fun q => by
    rcases q with q | q
    · cases q <;> rfl
    · rfl)

/-- **The protocol in four rounds, or in three, realizes the machine cr** on a dealing with a linear split. -/
theorem rounds_cr (hX : S.uX ≠ []) (hg : S.gen.mass = 1) (hW : ∀ W, P.ok W → W.Nodup)
    (hs : Splits P.cor D (linSplit S.gen S.φ Z.μ) DA' fun a j => a j) :
    Realizes 0 (rounds S early Z.lam P id uY (dealer (withImages S D) P.cor)) (simNetD S early P Z DA' id 0) (cr S P Z uY) :=
  crV_id S P Z uY ▸ rounds_crV S early P Z uY id 0 hX hg hW hs
/-- **With proofs of knowledge it realizes the single-party signer.** -/
theorem rounds_alg {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
    (hs : Splits P.cor D (linSplit S.gen S.φ Z.μ) DA' fun a j => a j) :
    Realizes 0 (rounds S early Z.lam P S.φ uY (dealer (withImages S D) P.cor))
      ((simNetD S early P Z DA' S.φ 0).comp ((simK S P Z).comp (simP S))) ((S.alg (Pt := Pt)).res P true uY) :=
  ((crV_phi S P Z uY ▸ rounds_crV S early P Z uY S.φ 0 hS.ne hg (fun W o => (hZ W o).1) hs).trans
    (crK_realizes S P Z uY hS hY hZ)).mono (by decide +kernel)

/-- Calls of H at either interface, and responses. -/
def nHash : SH Pt In HX ⊕ NetA Pt In V Y HX → Nat
  | .inl (.hash _) => 1 | .inr (.inl (_, .resp _ _)) => 1 | .inr (.inr (.inr (.inr (.inr _)))) => 1 | _ => 0
def nOpen : SH Pt In HX ⊕ NetA Pt In V Y HX → Nat | .inr (.inl (_, .opn _)) => 1 | _ => 0

theorem setup_budget {c : RA Pt In X V ⊕ (Empty ⊕ HX) → Nat} (h1 : ∀ j s, c (.inl (.begin j s)) = 0) (h2 : ∀ j s e, c (.inl (.list j s e)) = 0)
    (s e) (l : List Pt) {α : Type} {k : Unit → VP Pt In X V Y HX HY α} {n} (h : Budget c (k ()) n) : Budget c ((setup s e l).bind k) n := by
  induction l with
  | nil => exact h
  | cons j l ih => exact ⟨by rw [h1]; omega, fun _ => ⟨by rw [h2]; omega, fun _ => by rw [h1, h2]; exact ih⟩⟩
theorem rounds_cost (μ : Pt → K) (f : V → Y) (v0 : V) (c : RA Pt In X V ⊕ (Empty ⊕ HX) → Nat) (n : WA Pt In X V Y HX → Nat)
    (h0 : c (.inl .appr) = 0 ∧ c (.inl .pub) = 0 ∧ (∀ a, c (.inl (.name a)) = 0) ∧ ∀ i, c (.inl (.give i)) = 0)
    (h1 : ∀ j s, c (.inl (.begin j s)) = 0) (h2 : ∀ j s e, c (.inl (.list j s e)) = 0)
    (h3 : ∀ i s s', c (.inl (.reveal i s')) ≤ n (.inl (i, .opn s))) (h4 : ∀ i s s' B, c (.inl (.resp i s')) ≤ n (.inl (i, .resp s B)))
    (h5 : ∀ x, c (.inr (.inr x)) ≤ n (.inr (.inr (.inr (.inr x))))) : (simRounds S early P μ f v0).Cost n c := fun t q => by
  have F : ∀ {α : Type} m, Budget c (Prog.fail : VP Pt In X V Y HX HY α) m := fun m => budget_fail _ _
  rcases q with ⟨i, x⟩ | d | z | z | x <;> simp only [simRounds]
  · split
    · refine budget_map ?_ _
      cases x <;> simp only [simAct]
      · refine ⟨by omega, fun a => ?_⟩
        dsimp only; split
        · split <;> trivial
        · exact F _
      · split
        · split <;> trivial
        · trivial
      · split
        · split
          · split
            · exact setup_budget h1 h2 _ _ _ ⟨h3 _ _ _, fun a => by dsimp only; split; trivial; exact F _⟩
            · exact fun _ _ => trivial
          · trivial
        · trivial
      · split
        · split
          · exact ⟨h4 _ _ _ _, fun a => by dsimp only; split; trivial; exact F _⟩
          · trivial
        · trivial
    · trivial
  · split
    · exact ⟨by rw [h0.2.2.1]; omega, fun _ => trivial⟩
    · exact ⟨by omega, fun a => by dsimp only; split; trivial; exact F _⟩
    · exact ⟨by rw [h0.2.2.2]; omega, fun _ => trivial⟩
    · trivial
  · trivial
  · trivial
  · exact ⟨h5 x, fun a => by dsimp only; split; trivial; exact F _⟩
def onNamed (n : SH Pt In HX ⊕ NetA Pt In V Y HX → Nat) : WA Pt In X V Y HX → Nat
  | .inl q => n (.inr (.inl q)) | .inr (.inl _) => 0 | .inr (.inr z) => n (.inr (.inr (.inr z)))
theorem deal_cost (n : SH Pt In HX ⊕ NetA Pt In V Y HX → Nat) :
    Simu.Cost (C' := NetC Pt In X Y HY) (C := WC Pt In X Y HY) (((simDeal P.cor DA' fun a j => a j).left _ _).right _ _)
      (fun a => n (.inr a)) (onNamed n) :=
  Simu.Cost.right _ (Simu.Cost.left _ (fun _ _ => budget_zero _ _) fun _ => Nat.le_refl _) fun _ => Nat.le_refl _

/-- **With qH calls of H and responses, and qS openings, a forgery against the protocol is a key-only forgery**, up to
qS (qH + qS) p, in four rounds and in three. -/
theorem rounds_ko {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hg : S.gen.mass = 1) (hZ : Z.Ok X P)
    (hs : Splits P.cor D (linSplit S.gen S.φ Z.μ) DA' fun a j => a j) {qH qS : Nat}
    (T : Prog (SH Pt In HX ⊕ NetA Pt In Y Y HX) (SB (Pub Pt Y) HY ⊕ NetC Pt In X Y HY) (Pt × In × Y × X))
    (h1 : Budget nHash T qH) (h2 : Budget nOpen T qS) :
    forge P true S.vf (rounds S early Z.lam P id uY (dealer (withImages S D) P.cor)) T ≤
      ko S uY (toKoO S uY ((simCr S P Z).absorb ((simNetD S early P Z DA' id 0).absorb T))) + ((qS * (qH + qS) : Nat) : Rat) * p := by
  have a := Ev.forge_mono P true S.vf (rounds_cr S early P Z uY hS.ne hg (fun W o => (hZ W o).1) hs) T
  rw [Rat.add_zero, Ev.forge_absorb] at a
  refine Rat.le_trans a (cr_ko hS hY hZ _ (Simu.Cost.absorb (c' := nHash) ((deal_cost P nHash).comp ?_) ?_ h1)
    (Simu.Cost.absorb (c' := nOpen) ((deal_cost P nOpen).comp ?_) ?_ h2))
  · exact rounds_cost S early P _ _ _ _ _ ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ => Nat.le_refl _) fun _ => Nat.le_refl _
  · exact fun x => by cases x <;> exact Nat.le_refl _
  · exact rounds_cost S early P _ _ _ _ _ ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.zero_le _) fun _ => Nat.zero_le _
  · exact fun x => Nat.zero_le _

/-- Shamir's dealer at degree d, and the distribution of the known part. -/
noncomputable def shamirDeal (pt : Pt → K) (d : Nat) : Dist (Y × (Pt → X)) :=
  linDeal S.gen S.φ S.uX (fun i j => pt i ^ (j + 1)) (List.range d) fun _ => 1
noncomputable def shamirKnown (pt : Pt → K) (d : Nat) : Dist (Pt → X) :=
  (coinsJ K S.uX (List.range d)).map (row (fun i j => pt i ^ (j + 1)) (List.range d))
theorem ok_of_weights (pt γ : Pt → K) (C : List Pt) (hC : ∀ i, P.cor i = true → i ∈ C) (hγ : ∀ c ∈ C, ∀ x : X, Mod.smul (1 + γ c * pt c) x = 0)
    (lam : List Pt → Pt → K) (hW : ∀ W, P.ok W → W.Nodup ∧ WeightsOn X pt C.length W (lam W)) :
    Shr.Ok ⟨fun i => ell γ C (pt i), lam⟩ X P :=
  let ⟨b, hb⟩ := ell_pol γ C
  Shr.ok_of (fun W o => ⟨(hW W o).1, by simp only [hb]; exact weightsOn_pol (hW W o).2 b (Nat.le_refl _)⟩)
    fun i h => ell_kills γ (hC i h) (hγ i (hC i h))
section
variable {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hg : S.gen.mass = 1) (pt γ : Pt → K) (C : List Pt) (hC : ∀ i, P.cor i = true → i ∈ C)
  (hγ : ∀ c ∈ C, ∀ x : X, Mod.smul (1 + γ c * pt c) x = 0) (lam : List Pt → Pt → K) (hW : ∀ W, P.ok W → W.Nodup ∧ WeightsOn X pt C.length W (lam W))
include hS hY hg hC hγ hW
/-- **T of N with Shamir sharing**: C is a list of T − 1 parties that holds all corrupt ones. -/
theorem rounds_shamir_ko {qH qS : Nat}
    (T : Prog (SH Pt In HX ⊕ NetA Pt In Y Y HX) (SB (Pub Pt Y) HY ⊕ NetC Pt In X Y HY) (Pt × In × Y × X))
    (h1 : Budget nHash T qH) (h2 : Budget nOpen T qS) :
    forge P true S.vf (rounds S early lam P id uY (dealer (withImages S (shamirDeal S pt C.length)) P.cor)) T ≤
      ko S uY (toKoO S uY ((simCr S P ⟨fun i => ell γ C (pt i), lam⟩).absorb
        ((simNetD S early P ⟨fun i => ell γ C (pt i), lam⟩ (shamirKnown S pt C.length) id 0).absorb T))) +
        ((qS * (qH + qS) : Nat) : Rat) * p :=
  rounds_ko S early P ⟨fun i => ell γ C (pt i), lam⟩ uY hS hY hg (ok_of_weights P pt γ C hC hγ lam hW)
    (shamir_splits _ S.gen S.φ hS.shift pt γ C hC hγ) T h1 h2
/-- With proofs of knowledge, a forgery against the protocol on Shamir shares is an EUF-CMA forgery, with no loss. -/
theorem rounds_shamir_cma (T) :
    forge P true S.vf (rounds S early lam P S.φ uY (dealer (withImages S (shamirDeal S pt C.length)) P.cor)) T ≤
      cma S.alg S.vf uY (Ev.toCma (((simNetD S early P ⟨fun i => ell γ C (pt i), lam⟩ (shamirKnown S pt C.length) S.φ 0).comp
        ((simK S P ⟨fun i => ell γ C (pt i), lam⟩).comp (simP S))).absorb T)) :=
  Rat.add_zero (cma _ _ _ _) ▸ Ev.realizes_cma P true S.vf S.alg uY
    (rounds_alg S early P ⟨fun i => ell γ C (pt i), lam⟩ uY hS hY hg (ok_of_weights P pt γ C hC hγ lam hW)
      (shamir_splits _ S.gen S.φ hS.shift pt γ C hC hγ)) T
end

/-- **Schnorr signatures in four rounds or three, T of N over a finite field**, with T = |C| + 1 and the corrupt parties in C. -/
theorem rounds_schnorr {K Y : Type} [Field K] [Arith.FinT K] [Mod K Y] {pt : Pt → K} (hp : Points pt) {gen : Dist K} (hm : gen.mass = 1)
    (chal : HY → K) {g : Y} (hg : g ≠ 0) {enc : Y → Y → In → HX} (he : ∀ y r r' m m', enc y r m = enc y r' m' → r = r' ∧ m = m')
    (hY : uY ≠ []) {cor : Pt → Bool} {C : List Pt} (hC : ∀ i, cor i = true → i ∈ C) {qH qS : Nat} (T)
    (h1 : Budget nHash T qH) (h2 : Budget nOpen T qS) :
    let S := schnorr gen (Arith.univ K) chal g enc
    let P := tOf cor (C.length + 1)
    let Z : Shr Pt K := ⟨root pt C, lagrange pt⟩
    forge P true S.vf (rounds S early (lagrange pt) P id uY (dealer (withImages S (shamirDeal S pt C.length)) cor)) T ≤
      ko S uY (toKoO S uY ((simCr S P Z).absorb ((simNetD S early P Z (shamirKnown S pt C.length) id 0).absorb T))) +
        ((qS * (qH + qS) : Nat) : Rat) * (1 / (Arith.card K : Nat)) :=
  rounds_shamir_ko _ early (tOf cor (C.length + 1)) uY (schnorr_fit gen chal hg he) hY hm pt _ C hC
    (fun c _ x => by rw [hp.unit c]; show (1 + -1) * x = 0; grind) _
    (fun W o => ⟨(hp.weights cor _ W o).1, (hp.weights cor _ W o).2.on⟩) T h1 h2

end Frm.Con
