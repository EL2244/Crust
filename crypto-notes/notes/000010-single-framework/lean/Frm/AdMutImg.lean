import Frm.AdMutEng
namespace Frm.Ad.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Ad.Eng
open Comp.Ls (simSys)
open Frm.Lss (ksum msum)
set_option linter.unusedSectionVars false
variable {K Pt Pb L X O Y A C α : Type} [CommRing K] [Mod K X] [Mod K O] [Mod K Y]

/-- The layer of part (a), which also shows ψ of each share of record 0. -/
noncomputable def imaged (S : Sch K Pt X O) (B : BoxPar Pt X O) (D : Dist (Hid Pt X)) (ψ : X → Y) (R : Src Pt Pb X A C) :
    Res (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) (((EN Pt L X O ⊕ A) ⊕ Unit) ⊕ Unit) (((ED Pt L X O ⊕ C) ⊕ List Pt) ⊕ (Pt → Y)) where
  σ := List Pt × (Z Pt Pb L X O × R.σ)
  init := (engine S B D R).init
  hon := (engine S B D R).hon
  adv s q := match q with
    | .inl q => ((engine S B D R).adv s q).map fun r => (.inl r.1, r.2)
    | .inr _ => .pure (.inr fun j => ψ (S.share s.2.1 0 j), s)
abbrev DI (Pt L X O Y : Type) := ((ED Pt L X O ⊕ Y) ⊕ List Pt) ⊕ (Pt → Y)
abbrev SI (Pt L X O Y : Type) :=
  Simu (((EN Pt L X O ⊕ Unit) ⊕ Unit) ⊕ Unit) (DI Pt L X O Y) ((BN Pt L X O ⊕ Unit) ⊕ Unit) ((BD Pt L X O ⊕ Y) ⊕ List Pt)
def img (K : Type) [CommRing K] [Mod K Y] : DI Pt L X O Y → Pt → Y | .inr e => e | _ => fun _ => 0
def shI (K : Type) [CommRing K] [Mod K X] : DI Pt L X O Y → X | .inl (.inl (.inl (.share (some s)))) => s | _ => 0
/-- Draw from f j for each j, and add up with the weights w. -/
def comb' (w : Pt → K) (f : Pt → Dist X) : List Pt → Dist X
  | [] => .pure 0
  | j :: l => (f j).bind fun s => (comb' w f l).map (w j ⋆ s + ·)
variable (σ : SI Pt L X O Y)
noncomputable def shown (y : Y) := (σ.step σ.t0 (.inr ())).run (bY y) ([], [], [])
noncomputable def shareOf (K : Type) [CommRing K] [Mod K X] (y : Y) (p : (DI Pt L X O Y × σ.τ) × Sm Pt L X O) (j : Pt) : Dist X :=
  ((σ.step p.1.2 (.inl (.inl (.inl (.peek 0 j))))).run (bY y) (j :: p.2.1, p.2.2)).map fun x => shI K x.1.1
/-- **The inverter** gets y alone. It asks σ for the images of the shares, then corrupts each party of c once from this point. -/
noncomputable def invImg (w : Pt → K) (c : List Pt) (y : Y) : Dist X := (shown σ y).bind fun p => comb' w (shareOf σ K y p) c

variable {ψ : X → Y} {μ : Dist X} {S : Sch K Pt X O} {B : BoxPar Pt X O} {D : Dist (Hid Pt X)} {δ : Rat}
theorem comb_low (lin : Lin K [0] fun v => ψ (v 0)) (w : Pt → K) (f : Pt → Dist X) (e : Pt → Y) : ∀ l : List Pt,
    lsum l (fun j => (f j).E fun s => ind (decide (ψ s = e j))) - l.length + 1 ≤
      (comb' w f l).E fun s => ind (decide (ψ s = msum K l fun j => w j ⋆ e j))
  | [] => by
    have : ψ 0 = msum K [] fun j => w j ⋆ e j := Lin.zero lin
    simp only [comb', E_pure, decide_eq_true this, lsum_nil, ind_true, List.length_nil]; grind
  | j :: l => by
    have ih := comb_low lin w f e l
    have := ar ((f j).E fun s => ind (decide (ψ s = e j))) ((comb' w f l).E fun s => ind (decide (ψ s = msum K l fun j => w j ⋆ e j)))
      (E_le_const _ (by decide) fun _ _ => ind_le_one _) (E_le_const _ (by decide) fun _ _ => ind_le_one _)
    refine Rat.le_trans (Rat.le_trans (by simp only [lsum_cons, List.length_cons, Rat.natCast_add]; grind) this) ?_
    simp only [comb', E_bind, E_map]
    rw [← E_mul_right]
    refine E_mono _ fun s => ?_
    rw [← E_mul_left]
    refine E_mono _ fun t => ?_
    by_cases a : ψ s = e j
    · by_cases b : ψ t = msum K l fun j => w j ⋆ e j
      · have : ψ (w j ⋆ s + t) = msum K (j :: l) fun j => w j ⋆ e j := by
          rw [Mod.add_comm (K := K), lin.lin (fun _ => t) (fun _ => s), a, b, Mod.add_comm (K := K)]; rfl
        simp [a, b, this]
      · simp only [b, decide_false, ind_false, Rat.mul_zero]; exact ind_nonneg _
    · simp only [a, decide_false, ind_false, Rat.zero_mul]; exact ind_nonneg _
def yI (K : Type) [CommRing K] [Mod K Y] : (BB Y O ⊕ Unit) ⊕ DI Pt L X O Y → Y | .inl (.inl (.pub (some y))) => y | _ => 0
def aI : (BB Y O ⊕ Unit) ⊕ DI Pt L X O Y → DI Pt L X O Y | .inr d => d | _ => .inl (.inr [])
noncomputable def testI (ψ : X → Y) (w : Pt → K) (c : List Pt) (j : Pt) :
    Prog ((BH Pt L X O ⊕ Pt) ⊕ (((EN Pt L X O ⊕ Unit) ⊕ Unit) ⊕ Unit)) ((BB Y O ⊕ Unit) ⊕ DI Pt L X O Y) Bool :=
  .ask (.inl (.inl (.info j 0))) fun a => .ask (.inr (.inr ())) fun b => .ask (.inl (.inr j)) fun _ =>
    .ask (.inr (.inl (.inl (.inl (.peek 0 j))))) fun p =>
      .ret (decide (msum K c (fun i => w i ⋆ img K (aI b) i) = yI K a ∧ ψ (shI K (aI p)) = img K (aI b) j))
theorem idealI (w : Pt → K) (c) {j} (hj : S.fit [j]) : ((testI ψ w c j).out (σ.on (boxA S.fit B (told Pt ψ μ))).sys).E ind =
    μ.E fun x => (shown σ (ψ x)).E fun p => (shareOf σ K (ψ x) p j).E fun s =>
      ind (decide (msum K c (fun i => w i ⋆ img K p.1.1 i) = ψ x ∧ ψ s = img K p.1.1 j)) := by
  rw [Prog.out, ideal_eq]
  show (((((μ.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Y L X O), s)).map fun s => (([] : List Pt), s)).map
    fun s => (σ.t0, s)).bind ((testI ψ w c j).run (simSys σ.step (dH (told Pt ψ μ) S B) (Eng.dA (told Pt ψ μ) S B)))).map
    Prod.fst).E ind = _
  simp only [E_map, E_bind, testI, Prog.run, simSys, Few.two, wrap, shown, shareOf, E_pure]
  refine E_congr _ fun x => ?_
  rw [dH_inl, E_map, bH_info]
  refine (E_read _ _ _ _).trans ?_
  simp only [keep0, c1_0, Option.map_some]
  refine (Prog.run_map (Eng.emb (c1 ψ x) x) (dA_embY (S := S) (B := B) (ψ := ψ) (μ := μ) _ _) _ ([], [], []) _).trans
    (E_congr_supp fun p hp => ?_)
  have e : p.2.1 = [] := bY_falls _ _ _ hp
  show (dH (told Pt ψ μ) S B (p.2.1, _) (.inr j)).E _ = _
  rw [dH_inr, e, if_pos hj, E_pure]
  exact Prog.run_map (Eng.emb (c1 ψ x) x) (dA_embY (S := S) (B := B) (ψ := ψ) (μ := μ) _ _) _ ([j], p.2.2) _
noncomputable def imS (S : Sch K Pt X O) (B : BoxPar Pt X O) (ψ : X → Y) (R : Src Pt Pb X A C) :
    Step (List Pt × (Z Pt Pb L X O × R.σ)) ((BH Pt L X O ⊕ Pt) ⊕ (((EN Pt L X O ⊕ A) ⊕ Unit) ⊕ Unit))
      ((BB Pb O ⊕ Unit) ⊕ (((ED Pt L X O ⊕ C) ⊕ List Pt) ⊕ (Pt → Y))) := (imaged (L := L) S B .zero ψ R).sys.step
noncomputable def eH (S : Sch K Pt X O) (B : BoxPar Pt X O) (R : Src Pt Pb X A C) :
    Step (List Pt × (Z Pt Pb L X O × R.σ)) (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) := (engine S B .zero R).hon
noncomputable def eA (S : Sch K Pt X O) (B : BoxPar Pt X O) (R : Src Pt Pb X A C) :
    Step (List Pt × (Z Pt Pb L X O × R.σ)) ((EN Pt L X O ⊕ A) ⊕ Unit) ((ED Pt L X O ⊕ C) ⊕ List Pt) := (engine S B .zero R).adv
theorem imS_hon (R : Src Pt Pb X A C) (s q G) : (imS (L := L) S B ψ R s (.inl q)).E G =
    (realS R S B s (.inl q)).E fun r => match r.1 with | .inl a => G (.inl a, r.2) | .inr _ => 0 := by
  show ((eH S B R s q).map fun r => (.inl r.1, r.2)).E G = ((eH S B R s q).map fun r => ((.inl r.1 : Eng.AA Pt Pb L X O C), r.2)).E _
  simp only [E_map]
theorem imS_adv (R : Src Pt Pb X A C) (s q G) : (imS (L := L) S B ψ R s (.inr (.inl q))).E G =
    (realS R S B s (.inr q)).E fun r => match r.1 with | .inr a => G (.inr (.inl a), r.2) | .inl _ => 0 := by
  show (((eA S B R s q).map fun r => ((.inl r.1 : _ ⊕ (Pt → Y)), r.2)).map fun r => (.inr r.1, r.2)).E G =
    ((eA S B R s q).map fun r => ((.inr r.1 : Eng.AA Pt Pb L X O C), r.2)).E _
  simp only [E_map]
theorem imS_img (R : Src Pt Pb X A C) (s G) : (imS (L := L) S B ψ R s (.inr (.inr ()))).E G =
    G (.inr (.inr fun j => ψ (S.share s.2.1 0 j)), s) := (E_map _ _ _).trans (E_pure _ _)

variable {pt inv : Pt → K} {d f m : Nat}
theorem realI (hm : 0 < m) (hf : 1 ≤ f) (hD : Polys pt d D) (mμ : μ.mass = 1) (lin : Lin K [0] fun v => ψ (v 0)) {c : List Pt} {w : Pt → K}
    (hw : ∀ n, n < c.length → ksum c (fun b => w b * pt b ^ n) = 0 ^ n) (hc : d + 1 ≤ c.length) (j) :
    ((testI (L := L) ψ w c j).out (imaged (shamirLe X O pt inv d f m) B D ψ (told Pt ψ μ)).sys).E ind = 1 := by
  show ((((D.bind fun u => μ.map fun s => ((⟨fun _ => none, fun _ => [], u, [], fun _ => []⟩ : Z Pt Y L X O), s)).map
    fun s => (([] : List Pt), s)).bind ((testI ψ w c j).run (imS (shamirLe X O pt inv d f m) B ψ (told Pt ψ μ)))).map Prod.fst).E ind = _
  simp only [E_map, E_bind]
  refine (E_congr_supp fun u hu => (E_congr _ fun x => ?_).trans mμ).trans hD.1
  obtain ⟨ρ, e⟩ := hD.2 u hu
  let z : Z Pt Y L X O := ⟨c1 ψ x, fun _ => [], u, [], fun _ => []⟩
  have sz : ∀ i, (shamirLe X O pt inv d f m).share z 0 i = x + poly pt d ρ i := fun i => by
    rw [← sh_eq (O := O) (inv := inv) (f := f) hm x e i]
    simp only [Sch.share, z, sh, Sch.cut, Cache.val, c1_0, Option.map_some, Option.getD_some]
  have sum : msum K c (fun i => w i ⋆ ψ (x + poly pt d ρ i)) = ψ x := by
    rw [← lin.msum c w fun i _ => x + poly pt d ρ i, read0 hw hc]
  rw [testI, E_ask, imS_hon, realS_hon, engH, E_run_map]
  refine (E_read _ _ _ _).trans ?_
  simp only [keep0, c1_0, Option.map_some, Z.fix, ite_self]
  rw [E_ask, imS_img, E_ask, imS_hon, realS_fall, if_pos (show (shamirLe X O pt inv d f m).fit [j] from hf), E_map, E_pure]
  dsimp only
  rw [E_ask, imS_adv, realS_net]
  simp only [Eng.ans, List.mem_singleton, if_true, E_ret, img, aI, yI, shI]
  show ind (decide (msum K c (fun i => w i ⋆ ψ ((shamirLe X O pt inv d f m).share z 0 i)) = ψ x ∧ True)) = 1
  simp only [sz, sum, and_self, decide_true, ind_true]
/-- A simulator that passes the test for each party up to δ gives a preimage. The layer passes these tests with probability 1 (realI). -/
theorem image_tests (hf : 1 ≤ f) (lin : Lin K [0] fun v => ψ (v 0)) {c : List Pt} (w : Pt → K) (hc : c.length = d + 1)
    (h : ∀ j, 1 - δ ≤ ((testI ψ w c j).out (σ.on (boxA (·.length ≤ f) B (told Pt ψ μ))).sys).E ind) :
    1 - (d + 1 : Nat) * δ ≤ μ.E fun x => (invImg σ w c (ψ x)).E fun s => ind (decide (ψ s = ψ x)) := by
  let q := fun (j : Pt) (x : X) (p : (DI Pt L X O Y × σ.τ) × Sm Pt L X O) => (shareOf σ K (ψ x) p j).E fun s =>
    ind (decide (msum K c (fun i => w i ⋆ img K p.1.1 i) = ψ x ∧ ψ s = img K p.1.1 j))
  have low : ∀ j, 1 - δ ≤ μ.E fun x => (shown σ (ψ x)).E (q j x) := fun j =>
    idealI σ (S := ⟨fun _ => True, fun _ _ => True, fun _ _ => (0 : K), (·.length ≤ f), 0⟩) (B := B) (ψ := ψ) (μ := μ) w c (j := j) hf ▸ h j
  have key : (μ.E fun x => (shown σ (ψ x)).E fun p => lsum c (fun j => q j x p) - d) ≤
      μ.E fun x => (invImg σ w c (ψ x)).E fun s => ind (decide (ψ s = ψ x)) := E_mono _ fun x => by
    rw [invImg, E_bind]
    refine E_mono _ fun p => ?_
    by_cases a : msum K c (fun i => w i ⋆ img K p.1.1 i) = ψ x
    · have := comb_low lin w (shareOf σ K (ψ x) p) (img K p.1.1) c
      rw [a, hc, Rat.natCast_add] at this
      simp only [q, a, true_and]; grind
    · have n : (0 : Rat) ≤ d := Rat.natCast_nonneg
      have := E_nonneg (comb' w (shareOf σ K (ψ x) p) c) fun s => ind_nonneg (decide (ψ s = ψ x))
      simp only [q, a, false_and, decide_false, ind_false, E_zero, lsum_zero]; grind
  simp only [E_sub, E_lsum] at key
  have s1 := lsum_le (u := c) fun j _ => low j
  rw [lsum_const, hc, Rat.natCast_add] at s1
  have s2 : (μ.E fun x => (shown σ (ψ x)).E fun _ => (d : Rat)) ≤ d :=
    E_le_const _ Rat.natCast_nonneg fun _ _ => E_le_const _ Rat.natCast_nonneg fun _ _ => Rat.le_refl
  rw [Rat.natCast_add]; grind
/-- **A public image of each share brings the obstacle back, with no opening at all.** At any degree d and with one corruption in each run, a
simulator with error δ gives a preimage of y = ψ x from y alone, with probability at least 1 − (d + 1) δ. -/
theorem image_wall (hm : 0 < m) (hf : 1 ≤ f) (hD : Polys pt d D) (mμ : μ.mass = 1) (lin : Lin K [0] fun v => ψ (v 0)) {c : List Pt}
    {w : Pt → K} (hw : ∀ n, n < c.length → ksum c (fun b => w b * pt b ^ n) = 0 ^ n) (hc : c.length = d + 1)
    (h : Realizes δ (imaged (shamirLe X O pt inv d f m) B D ψ (told Pt ψ μ)) σ (boxA (·.length ≤ f) B (told Pt ψ μ))) :
    1 - (d + 1 : Nat) * δ ≤ μ.E fun x => (invImg σ w c (ψ x)).E fun s => ind (decide (ψ s = ψ x)) :=
  image_tests σ (B := B) hf lin w hc fun j => by
    have := h _ (testI ψ w c j) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
    rw [realI hm hf hD mμ lin hw (by omega)] at this
    exact (fun (a : Rat) (k : 1 ≤ a + δ) => (by grind : 1 - δ ≤ a)) _ this

end Frm.Ad.Mut
