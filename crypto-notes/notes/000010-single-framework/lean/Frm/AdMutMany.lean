import Frm.AdMutImg
import Frm.AdRunPlain
namespace Frm.Ad.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Ad.Eng
open Comp.Ls (simSys)
open Frm.Lss (ksum msum msum_congr)
set_option linter.unusedSectionVars false
variable {K Pt L X O Y : Type} [CommRing K] [Mod K X] [Mod K O] [Mod K Y]

def shT (K : Type) [CommRing K] [Mod K X] : DT Pt L X O Y → X | .inl (.inl (.share (some s))) => s | _ => 0
/-- Ask σ for the shares of the parties in the list, and add them with the weights w. -/
def askT (σ : SgT Pt L X O Y) (w : Pt → K) (t : σ.τ) :
    List Pt → Prog ((BN Pt L X O ⊕ Unit) ⊕ Unit) ((BD Pt L X O ⊕ Y) ⊕ List Pt) (X × σ.τ)
  | [] => .ret (0, t)
  | i :: J => (σ.step t (.inl (.inl (.peek 0 i)))).bind fun a => (askT σ w a.2 J).map fun s => (w i ⋆ shT K a.1 + s.1, s.2)
/-- **The inverter** gets y alone. It tells σ that c is corrupted, asks for the shares and interpolates. -/
noncomputable def invT (σ : SgT Pt L X O Y) (w : Pt → K) (c : List Pt) (y : Y) : Dist X :=
  ((askT σ w σ.t0 c).run (bY y) (c, [], [])).map (·.1.1)

abbrev TT (Pt L X O Y α : Type) := Prog (QQ Pt L X O Unit) (Eng.AA Pt Y L X O Y) α
def fallT : List Pt → TT Pt L X O Y Unit
  | [] => .ret ()
  | i :: l => (fallT l).bind fun _ => .ask (.inl (.inr i)) fun _ => .ret ()
def advT : Eng.AA Pt Y L X O Y → DT Pt L X O Y | .inr d => d | _ => .inr []
def pubT : Eng.AA Pt Y L X O Y → Option Y | .inl (.inl (.pub o)) => o | _ => none
def peekT (w : Pt → K) : List Pt → TT Pt L X O Y X
  | [] => .ret 0
  | i :: J => .ask (.inr (.inl (.inl (.peek 0 i)))) fun a => (peekT w J).map (w i ⋆ shT K (advT a) + ·)
/-- Read the public data, corrupt c, and test the interpolated value. -/
noncomputable def testT (ψ : X → Y) (w : Pt → K) (c : List Pt) (i : Pt) : TT Pt L X O Y Bool :=
  .ask (.inl (.inl (.info i 0))) fun a => (fallT c).bind fun _ => (peekT w c).map fun s => decide (some (ψ s) = pubT a)

variable {ψ : X → Y} {μ : Dist X} {S : Sch K Pt X O} {B : BoxPar Pt X O} {D : Dist (Hid Pt X)} {f : Nat}
theorem fallT_run {ρ : Type} {st : Step ρ (QQ Pt L X O Unit) (Eng.AA Pt Y L X O Y)} (e : List Pt → ρ)
    (h : ∀ c i G, (i :: c).length ≤ f → (st (e c) (.inl (.inr i))).E G = G (.inl (.inr ()), e (i :: c))) :
    ∀ c : List Pt, c.length ≤ f → ∀ G, ((fallT c).run st (e [])).E G = G ((), e c)
  | [], _, G => E_ret _ _ _ _
  | i :: l, hl, G => by
    rw [fallT, E_run_bind, fallT_run e h l (Nat.le_of_succ_le hl)]
    simp only [E_ask, E_ret, h l i _ hl]
theorem real_peeks (c z x) (w : Pt → K) : ∀ J : List Pt, J ⊆ c → ∀ G,
    ((peekT (L := L) w J).run (realP (told Pt ψ μ) S B) (c, (z, x))).E G = G (msum K J fun i => w i ⋆ z.sh 0 i, (c, (z, x)))
  | [], _, G => E_ret _ _ _ _
  | i :: J, hJ, G => by
    rw [peekT, E_ask, realP_net]
    simp only [Eng.ans, hJ List.mem_cons_self, if_true]
    rw [E_run_map, real_peeks c z x w J fun _ a => hJ (List.mem_cons_of_mem _ a)]; rfl
noncomputable abbrev idT (σ : SgT Pt L X O Y) (S : Sch K Pt X O) (B : BoxPar Pt X O) (ψ : X → Y) (μ : Dist X) :=
  simSys σ.step (dH (L := L) (told Pt ψ μ) S B) (Eng.dA (told Pt ψ μ) S B)
theorem ideal_peeks (σ : SgT Pt L X O Y) (w : Pt → K) (k : Cache Y X) (x : X) : ∀ (J : List Pt) (t s) (G : X → Rat),
    ((peekT w J).run (idT σ S B ψ μ) (t, Eng.emb k x s)).E (fun p => G p.1) = ((askT σ w t J).run (bY (ψ x)) s).E fun p => G p.1.1
  | [], _, _, G => by simp only [peekT, askT, E_ret]
  | i :: J, t, s, G => by
    simp only [peekT, askT, E_ask, E_run_bind, E_run_map]
    simp only [simSys, Few.two, E_map, wrap]
    refine (Prog.run_map (Eng.emb k x) (dA_embY (S := S) (B := B) (ψ := ψ) (μ := μ) _ _) _ s _).trans (E_congr _ fun p => ?_)
    exact ideal_peeks σ w k x J p.1.2 p.2 fun s => G (w i ⋆ shT K p.1.1 + s)
theorem idealT (σ : SgT Pt L X O Y) (hS : S.fit = fun c => c.length ≤ f) (w : Pt → K) {c : List Pt} (hc : c.length ≤ f) (i : Pt) :
    ((testT ψ w c i).out (σ.on (boxA S.fit B (told Pt ψ μ))).sys).E ind =
      μ.E fun x => (invT σ w c (ψ x)).E fun s => ind (decide (ψ s = ψ x)) := by
  rw [Prog.out, ideal_eq]
  show (((((μ.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Y L X O), s)).map fun s => (([] : List Pt), s)).map
    fun s => (σ.t0, s)).bind ((testT ψ w c i).run (idT σ S B ψ μ))).map Prod.fst).E ind = _
  simp only [E_map, E_bind, invT]
  refine E_congr _ fun x => ?_
  rw [testT, E_ask]
  conv => lhs; arg 1; simp only [simSys, Few.two]
  rw [E_map, E_map]
  rw [dH_inl, E_map, bH_info]
  refine (E_read _ _ _ _).trans ?_
  simp only [keep0, c1_0, Option.map_some, E_run_bind, E_run_map, pubT, Option.some.injEq]
  refine (fallT_run (f := f) (fun c => (σ.t0, Eng.emb (c1 ψ x) x (c, [], []))) (fun c j G h => ?_) c hc _).trans ?_
  · simp only [simSys, Few.two, E_map, Eng.emb]
    rw [dH_inr, hS, if_pos h, E_pure]
  · exact ideal_peeks σ w (c1 ψ x) x c _ _ fun s => ind (decide (ψ s = ψ x))

variable {pt inv : Pt → K} {d : Nat}
theorem realT (hD : Polys pt d D) (mμ : μ.mass = 1) {c : List Pt} {w : Pt → K}
    (hw : ∀ n, n < c.length → ksum c (fun b => w b * pt b ^ n) = 0 ^ n) (hc : c.length = d + 1) (i : Pt) :
    ((testT (L := L) ψ w c i).out (plain (shamirLe X O pt inv d (d + 1) 1) B D (told Pt ψ μ) fun x _ => x).sys).E ind = 1 := by
  show ((((D.bind fun u => μ.map fun s => (({ sh := (shamirLe X O pt inv d (d + 1) 1).deal (fun _ => s) u } : PZ Pt Y L X O), s)).map
    fun s => (([] : List Pt), s)).bind ((testT ψ w c i).run (realP (told Pt ψ μ) (shamirLe X O pt inv d (d + 1) 1) B))).map Prod.fst).E ind = _
  simp only [E_map, E_bind]
  refine (E_congr_supp fun u hu => (E_congr _ fun x => ?_).trans mμ).trans hD.1
  obtain ⟨ρ, e⟩ := hD.2 u hu
  rw [testT, E_ask, realP_hon, plainH, E_run_map]
  refine (E_read _ _ _ _).trans ?_
  simp only [keep0, c1_0, Option.map_some, E_run_bind, E_run_map, pubT, Option.some.injEq]
  refine (fallT_run (f := d + 1) (fun c => (c, (_, x))) (fun c j G h => ?_) c (by omega) _).trans ?_
  · rw [realP_fall, if_pos (show (shamirLe X O pt inv d (d + 1) 1).fit (j :: c) from h), E_map, E_pure]
  · rw [real_peeks _ _ _ _ c fun _ a => a]
    have : msum K c (fun j => w j ⋆ (shamirLe X O pt inv d (d + 1) 1).deal (fun _ => x) u 0 j) = x :=
      (msum_congr fun j _ => congrArg (w j ⋆ ·) (sh_eq (O := O) (inv := inv) (f := d + 1) Nat.one_pos x e j)).trans
        (read0 hw (by omega) x ρ)
    simp only [this, decide_true, ind_true]
/-- **One corruption more than the degree, with a public key.** The source shows ψ x to the adversary. On an ordinary dealer of degree d
with d + 1 corruptions the test passes with probability 1. With any simulator it passes exactly as often as the inverter built from
the simulator finds a preimage of y = ψ x from y alone. -/
theorem many_told (hD : Polys pt d D) (mμ : μ.mass = 1) {c : List Pt} {w : Pt → K}
    (hw : ∀ n, n < c.length → ksum c (fun b => w b * pt b ^ n) = 0 ^ n) (hc : c.length = d + 1) (i : Pt) :
    ((testT (L := L) ψ w c i).out (plain (shamirLe X O pt inv d (d + 1) 1) B D (told Pt ψ μ) fun x _ => x).sys).E ind = 1 ∧
    ∀ σ : SgT Pt L X O Y, ((testT ψ w c i).out (σ.on (boxA (·.length ≤ d + 1) B (told Pt ψ μ))).sys).E ind =
      μ.E fun x => (invT σ w c (ψ x)).E fun s => ind (decide (ψ s = ψ x)) :=
  ⟨realT hD mμ hw hc i, fun σ => idealT (S := shamirLe X O pt inv d (d + 1) 1) σ rfl w (Nat.le_of_eq hc) i⟩

end Frm.Ad.Mut
