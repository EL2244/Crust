import Frm.ConHideDef
import Frm.ConNetRealStep
import Frm.ConRush
namespace Frm.Con.Weak
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (w : Flaw)
  (early : Bool) (lam : List Pt → Pt → K) (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY)

abbrev WS (Pt In X Y HX HY : Type) := NPS Pt In X × (DS Pt (PK Pt Y) X × Low Pt In Y HX HY)
noncomputable def dH : Step (DS Pt (PK Pt Y) X) Pt (Option (PK Pt Y × X)) := (dealer (withImages S D) P.cor).hon
noncomputable def dA : Step (DS Pt (PK Pt Y) X) (DA Pt) (Option (PK Pt Y ⊕ X)) := (dealer (withImages S D) P.cor).adv
noncomputable def cA : Step (Cs Pt In Y) (WkA (CLab Pt In) Y) (Nat ⊕ Option Y) := (weak w P.cor).adv
noncomputable def allH : Step (DS Pt (PK Pt Y) X × Low Pt In Y HX HY) (Pt ⊕ NH Pt In Y HX)
    (Option (PK Pt Y × X) ⊕ ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY))) := both (dH S P D) (lowH P (id : Y → Y) uY)
noncomputable def wS : Step (WS Pt In X Y HX HY) (Q Pt In Y HX) (B Pt In X Y HY) := (weakRounds S w early lam P D uY).sys.step
noncomputable def nS : Step (List (Appr Pt In) × WS Pt In X Y HX HY) (Q Pt In Y HX) (B Pt In X Y HY) :=
  wrap Frm.note (wS S w early lam P D uY)
theorem all_eq : ((dealer (withImages S D) P.cor).par ((weak w P.cor).par ((tags P.cor (Echo Pt In)).par (oracle uY)))).hon =
    allH (HX := HX) S P D uY := by
  rw [par_hon, par_hon, par_hon]; rfl
variable (s : NPS Pt In X) (d : DS Pt (PK Pt Y) X) (c : Cs Pt In Y) (l : Tg Pt In) (τ : Table HX HY) (lo : Low Pt In Y HX HY)
theorem all_key (i) (G) : ((inL (call i)).run (allH S P D uY) (d, lo)).E G = G (held d i, (d, lo)) :=
  (E_bothL _ _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _))
theorem w_hon (q) (G) : (wS S w early lam P D uY (s, (d, lo)) (.inl q)).E G =
    (((signers S early lam P).hon s q).run (allH S P D uY) (d, lo)).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := by
  rw [← all_eq S w]; exact (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem w_hash (x) (G) : (wS S w early lam P D uY (s, (d, (c, (l, τ)))) (.inl (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inl (.y r.1), (s, (d, (c, (l, r.2))))) :=
  (w_hon S w early lam P D uY s d _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_bothR _ _ _ _ _ _).trans (low_hash P id uY c l τ _ _)))
theorem w_appr (a) (G) : (wS S w early lam P D uY (s, (d, lo)) (.inl (.approve a))).E G =
    G (.inl .unit, (put s a.1 (a :: (s a.1).1, (s a.1).2), (d, lo))) := (w_hon S w early lam P D uY s d _ _ _).trans (E_ret _ _ _ _)
theorem w_key (i) (G) : (wS S w early lam P D uY (s, (d, lo)) (.inl (.key i))).E G =
    G (.inl (.key ((held d i).map fun k => .key k.1.1)), (s, (d, lo))) :=
  (w_hon S w early lam P D uY s d _ _ _).trans ((E_run_map _ _ _ _ _).trans (all_key S P D uY d lo i _))
theorem w_act {i k} (x) (G) (hc : P.cor i = false) (h : held d i = some k) :
    (wS S w early lam P D uY (s, (d, lo)) (.inr (.inl (i, x)))).E G =
      ((signer S early lam P.ok i k.1.1 k.2 (s i).1 (s i).2 x).run (lowH P (id : Y → Y) uY) lo).E fun r =>
        G (.inr (.inl r.1.1), (put s i ((s i).1, r.1.2), (d, r.2))) := by
  have e : (wS S w early lam P D uY (s, (d, lo)) (.inr (.inl (i, x)))).E G =
      (((signers S early lam P).net s (i, x)).run (allH S P D uY) (d, lo)).E fun r => G (.inr (.inl r.1.1), (r.1.2, r.2)) := by
    rw [← all_eq S w]
    simp only [wS, weakRounds]
    refine (E_map _ _ _).trans ?_
    refine (E_map _ _ _).trans ?_
    exact E_wrap _ _ _ _ _ _
  refine e.trans ((congrArg (fun T => (Prog.run (allH S P D uY) T (d, lo)).E _) (if_neg (by simp [hc]))).trans ?_)
  refine (E_run_bind _ _ _ _ _).trans ((all_key S P D uY d lo i _).trans ?_)
  rw [h]; exact (E_run_map _ _ _ _ _).trans (E_bothR _ _ _ _ _ _)
theorem w_deal (q) (G) : (wS S w early lam P D uY (s, (d, lo)) (.inr (.inr (.inl q)))).E G =
    (dA S P D d q).E fun r => G (.inr (.inr (.inl r.1)), (s, (r.2, lo))) := by
  simp only [wS, weakRounds]
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  rfl
theorem w_com (q) (G) : (wS S w early lam P D uY (s, (d, (c, (l, τ)))) (.inr (.inr (.inr (.inl q))))).E G =
    (cA w P c q).E fun r => G (.inr (.inr (.inr (.inl r.1))), (s, (d, (r.2, (l, τ))))) := by
  simp only [wS, weakRounds]
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  rfl
theorem w_init (G : WS Pt In X Y HX HY → Rat) : (weakRounds S w early lam P D uY).init.E G =
    G (fun _ => ([], fun _ => .idle), ((none, []), ([], ([], [])))) := by
  simp only [weakRounds, dealer, weak, coms, tags, oracle]
  iterate 3
    refine (E_map _ _ _).trans ?_
    refine (E_bind _ _ _).trans ?_
    refine (E_pure _ _).trans ?_
  exact (E_map _ _ _).trans (E_pure _ _)

variable (i : Pt) (y : Y) (x : X) (ap : List (Appr Pt In)) (σ : Sess Pt In → Rnd Pt X) (t : Sess Pt In)
theorem g_begin (h : σ t = .idle ∧ P.ok t.2.1 ∧ i ∈ t.2.1 ∧ Approved ap i t.2.1 t.2.2) (G) :
    ((signer S early lam P.ok i y x ap σ (.begin t)).run (lowH P (id : Y → Y) uY) (c, (l, τ))).E G = (unif S.uX).E fun k =>
      G ((.handle c.length, put σ t (.com k c.length)), (c ++ [⟨(i, t), S.φ k, false⟩], (l, τ))) := by
  simp only [signer, if_pos h, E_coin, E_run_map, low_com, cmH, coms, E_pure]
theorem g_list {k n} (L) (h : σ t = .com k n) (e : L i = n) (hl : ∀ j ∈ t.2.1, c[L j]?.map (·.lab) = some (j, t)) (G) :
    ((signer S early lam P.ok i y x ap σ (.list t L)).run (lowH P (id : Y → Y) uY) (c, (l, τ))).E G =
      G ((.tag, put σ t (.listed k L)), (c, ((i, (t, t.2.1.map L)) :: l, τ))) := by
  simp only [signer, h]
  rw [E_run_bind, low_labels P id uY c l τ _ _ true ⟨fun _ p hp => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp; exact hl j hj, fun _ => rfl⟩]
  simp only [e, and_self, if_true, E_run_map, low_send]
theorem g_open {k L} (h : σ t = .listed k L) (he : ∀ j ∈ t.2.1, P.cor j = true ∨ (j, (t, t.2.1.map L)) ∈ l) (G) :
    ((signer S early lam P.ok i y x ap σ (.opn t)).run (lowH P (id : Y → Y) uY) (c, (l, τ))).E G =
      G ((.img (S.φ k), put σ t (.shown k L)), (c.modify (L i) fun c => { c with opened := true }, (l, τ))) := by
  simp only [signer, h]
  rw [E_run_bind, low_echo P id uY c l τ _ _ _ _ true ⟨fun _ _ => he, fun _ => rfl⟩]
  simp only [if_true, E_run_map, low_com, cmH, coms, E_pure]
theorem g_resp {k L B v} (h : σ t = .shown k L) (he : ∀ j ∈ t.2.1, P.cor j = true ∨ (j, (t, t.2.1.map L)) ∈ l)
    (hv : ∀ j ∈ t.2.1, ∃ b, c[L j]? = some ⟨b, B j, true⟩) (hτ : look τ (S.enc y (msum K t.2.1 B) t.2.2) = some v) (G) :
    ((signer S early lam P.ok i y x ap σ (.resp t B)).run (lowH P (id : Y → Y) uY) (c, (l, τ))).E G =
      G ((.val (k + smul (S.chal v * lam t.2.1 i) x), put σ t (.done L)), (c, (l, τ))) := by
  simp only [signer, h]
  rw [E_run_bind, low_echo P id uY c l τ _ _ _ _ true ⟨fun _ _ => he, fun _ => rfl⟩]
  dsimp only
  rw [E_run_bind, low_values P id uY c l τ _ _ true ⟨fun _ p hp => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp; exact hv j hj, fun _ => rfl⟩]
  simp only [and_self, if_true, E_run_map, low_hash, E_lazy_some hτ]

end Frm.Con.Weak
