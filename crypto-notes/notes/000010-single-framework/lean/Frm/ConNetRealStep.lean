import Frm.ConNetMid
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (early : Bool) (P : Pol Pt) (Z : Shr Pt K) (f : V → Y) (uY : List HY)

abbrev Cs (Pt In Y : Type) := List (Com (CLab Pt In) Y)
abbrev Tg (Pt In : Type) := List (Pt × Echo Pt In)
abbrev Low (Pt In Y HX HY : Type) := Cs Pt In Y × (Tg Pt In × Table HX HY)
noncomputable def cmH : Step (Cs Pt In Y) (CH (CLab Pt In) Y) (Nat ⊕ Bool) := (coms (CLab Pt In) f).hon
noncomputable def lowH : Step (Low Pt In Y HX HY) (NH Pt In Y HX) ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY)) :=
  both (cmH f) (both (Lss.tgH P.cor) (lazy uY))
variable (c : Cs Pt In Y) (l : Tg Pt In) (τ : Table HX HY)
theorem low_com (q) (G) : ((inL (call q)).run (lowH P f uY) (c, (l, τ))).E G = (cmH f c q).E fun r => G (r.1, (r.2, (l, τ))) :=
  (E_bothL _ _ _ _ _ _).trans (E_call _ _ _ _)
theorem low_send (i x) (G) : ((inR (inL (call (.send i x)))).run (lowH P f uY) (c, (l, τ))).E G = G (true, (c, ((i, x) :: l, τ))) :=
  (E_bothR _ _ _ _ _ _).trans ((E_bothL _ _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _)))
theorem low_hash (x) (G) : ((inR (inR (call x))).run (lowH P f uY) (c, (l, τ))).E G = (lazy uY τ x).E fun r => G (r.1, (c, (l, r.2))) :=
  (E_bothR _ _ _ _ _ _).trans ((E_bothR _ _ _ _ _ _).trans (E_call _ _ _ _))
theorem dec_eq {p : Prop} {i : Decidable p} {b : Bool} (h : b = true ↔ p) : @decide p i = b := by
  cases b <;> simp_all
theorem low_echo (on s L) (G) (b : Bool) (h : b = true ↔ (on = true → ∀ j ∈ s.2.1, P.cor j = true ∨ (j, (s, s.2.1.map L)) ∈ l)) :
    ((echo on s L).run (lowH P f uY) (c, (l, τ))).E G = G (b, (c, (l, τ))) := by
  cases on with
  | false => rw [h.2 nofun]; exact E_ret _ _ _ _
  | true =>
    refine (E_bothR _ _ _ _ _ _).trans ((E_bothL _ _ _ _ _ _).trans ((E_checkEach _ _ _ _ _).trans ?_))
    rw [dec_eq (h.trans ⟨fun x => x rfl, fun x _ => x⟩)]
theorem low_labels (q) (G) (b : Bool) (h : b = true ↔ ∀ p ∈ q, c[p.1]?.map (·.lab) = some p.2) :
    ((test (.labels q)).run (lowH P f uY) (c, (l, τ))).E G = G (b, (c, (l, τ))) := by
  refine (E_run_map _ _ _ _ _).trans ((low_com P f uY c l τ _ _).trans ?_)
  simp only [cmH, coms]
  refine (E_pure _ _).trans ?_
  rw [dec_eq h]
theorem low_values (q) (G) (b : Bool) (h : b = true ↔ ∀ p ∈ q, ∃ b, c[p.1]? = some ⟨b, p.2, true⟩) :
    ((test (.values q)).run (lowH P f uY) (c, (l, τ))).E G = G (b, (c, (l, τ))) := by
  refine (E_run_map _ _ _ _ _).trans ((low_com P f uY c l τ _ _).trans ?_)
  simp only [cmH, coms]
  refine (E_pure _ _).trans ?_
  rw [dec_eq h]

abbrev NPS (Pt In X : Type) := Pt → List (Appr Pt In) × (Sess Pt In → Rnd Pt X)
abbrev NDS (Pt X : Type) := Option ((Pt → X) × X) × List Pt
abbrev NS (Pt In X Y HX HY : Type) := NPS Pt In X × (NDS Pt X × Low Pt In Y HX HY)
noncomputable abbrev RR : Res (SH Pt In HX) (SB (Pub Pt Y) HY) (WA Pt In X V Y HX) (WC Pt In X Y HY) :=
  rounds S early Z.lam P f uY (named (imgSplit S Z.μ))
noncomputable def nmH : Step (NDS Pt X) Pt (Option (PK Pt Y × X)) := (named (imgSplit S Z.μ)).hon
noncomputable def nmA : Step (NDS Pt X) (NmA Pt (Pt → X)) (Option (PK Pt Y)) := (named (imgSplit S Z.μ)).adv
noncomputable def allH : Step (NDS Pt X × Low Pt In Y HX HY) (Pt ⊕ NH Pt In Y HX) (Option (PK Pt Y × X) ⊕ ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY))) :=
  both (nmH S Z) (lowH P f uY)
noncomputable def rStep : Step (NS Pt In X Y HX HY) (SH Pt In HX ⊕ WA Pt In X V Y HX) (SB (Pub Pt Y) HY ⊕ WC Pt In X Y HY) :=
  (RR S early P Z f uY).sys.step
noncomputable def share (d : NDS Pt X) (i : Pt) : Option (PK Pt Y × X) :=
  if i ∈ d.2 then d.1.map fun k => ((imgSplit S Z.μ).pub k.1 k.2, (imgSplit S Z.μ).sh k.1 k.2 i) else none
theorem all_eq : ((named (imgSplit S Z.μ)).par ((coms (CLab Pt In) f).par ((tags P.cor (Echo Pt In)).par (oracle uY)))).hon =
    allH (HX := HX) S P Z f uY := by
  rw [par_hon, par_hon, par_hon]; rfl
variable (s : NPS Pt In X) (d : NDS Pt X)
theorem all_key (i) (lo : Low Pt In Y HX HY) (G) : ((inL (call i)).run (allH S P Z f uY) (d, lo)).E G = G (share S Z d i, (d, lo)) :=
  (E_bothL _ _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _))
theorem rs_hon (q) (lo : Low Pt In Y HX HY) (G) : (rStep S early P Z f uY (s, (d, lo)) (.inl q)).E G =
    (((signers S early Z.lam P).hon s q).run (allH S P Z f uY) (d, lo)).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := by
  rw [← all_eq]; exact (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem rs_hash (x) (G) : (rStep S early P Z f uY (s, (d, (c, (l, τ)))) (.inl (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inl (.y r.1), (s, (d, (c, (l, r.2))))) :=
  (rs_hon S early P Z f uY s d _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_bothR _ _ _ _ _ _).trans (low_hash P f uY c l τ _ _)))
theorem rs_appr (a) (lo : Low Pt In Y HX HY) (G) : (rStep S early P Z f uY (s, (d, lo)) (.inl (.approve a))).E G =
    G (.inl .unit, (put s a.1 (a :: (s a.1).1, (s a.1).2), (d, lo))) := (rs_hon S early P Z f uY s d _ _ _).trans (E_ret _ _ _ _)
theorem rs_key (i) (lo : Low Pt In Y HX HY) (G) : (rStep S early P Z f uY (s, (d, lo)) (.inl (.key i))).E G =
    G (.inl (.key ((share S Z d i).map fun k => .key k.1.1)), (s, (d, lo))) :=
  (rs_hon S early P Z f uY s d _ _ _).trans ((E_run_map _ _ _ _ _).trans (all_key S P Z f uY d i lo _))
theorem rs_net (q) (lo : Low Pt In Y HX HY) (G) : (rStep S early P Z f uY (s, (d, lo)) (.inr (.inl q))).E G =
    (((signers S early Z.lam P).net s q).run (allH S P Z f uY) (d, lo)).E fun r => G (.inr (.inl r.1.1), (r.1.2, r.2)) := by
  rw [← all_eq]
  simp only [rStep, RR, rounds]
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  exact E_wrap _ _ _ _ _ _
theorem rs_no (i x) (lo : Low Pt In Y HX HY) (G) (h : P.cor i = true ∨ share S Z d i = none) :
    (rStep S early P Z f uY (s, (d, lo)) (.inr (.inl (i, x)))).E G = G (.inr (.inl .no), (s, (d, lo))) := by
  refine (rs_net S early P Z f uY s d _ lo G).trans ?_
  by_cases c : P.cor i = true
  · exact (congrArg (fun T => (Prog.run (allH S P Z f uY) T (d, lo)).E _) (if_pos c)).trans (E_ret _ _ _ _)
  · refine (congrArg (fun T => (Prog.run (allH S P Z f uY) T (d, lo)).E _) (if_neg c)).trans ?_
    refine (E_run_bind _ _ _ _ _).trans ((all_key S P Z f uY d i lo _).trans ?_)
    rw [h.resolve_left c]; exact E_ret _ _ _ _
theorem rs_act (i x k) (lo : Low Pt In Y HX HY) (G) (c : ¬ P.cor i = true) (h : share S Z d i = some k) :
    (rStep S early P Z f uY (s, (d, lo)) (.inr (.inl (i, x)))).E G =
      ((signer S early Z.lam P.ok i k.1.1 k.2 (s i).1 (s i).2 x).run (lowH P f uY) lo).E fun r =>
        G (.inr (.inl r.1.1), (put s i ((s i).1, r.1.2), (d, r.2))) := by
  refine (rs_net S early P Z f uY s d _ lo G).trans ?_
  refine (congrArg (fun T => (Prog.run (allH S P Z f uY) T (d, lo)).E _) (if_neg c)).trans ?_
  refine (E_run_bind _ _ _ _ _).trans ((all_key S P Z f uY d i lo _).trans ?_)
  rw [h]; exact (E_run_map _ _ _ _ _).trans (E_bothR _ _ _ _ _ _)
theorem rs_deal (q) (lo : Low Pt In Y HX HY) (G) : (rStep S early P Z f uY (s, (d, lo)) (.inr (.inr (.inl q)))).E G =
    (nmA S Z d q).E fun r => G (.inr (.inr (.inl r.1)), (s, (r.2, lo))) := by
  simp only [rStep, RR, rounds]
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  rfl
theorem rs_com (q) (G) : (rStep S early P Z f uY (s, (d, (c, (l, τ)))) (.inr (.inr (.inr (.inl q))))).E G =
    G (.inr (.inr (.inr (.inl c.length))), (s, (d, (c ++ [⟨q.1, f q.2, true⟩], (l, τ))))) := by
  simp only [rStep, RR, rounds, coms]
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  exact E_pure _ _
theorem rs_log (q) (G) : (rStep S early P Z f uY (s, (d, (c, (l, τ)))) (.inr (.inr (.inr (.inr (.inl q)))))).E G =
    G (.inr (.inr (.inr (.inr (.inl l)))), (s, (d, (c, (l, τ))))) := by
  simp only [rStep, RR, rounds, tags]
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  exact E_pure _ _
theorem rs_ro (x) (G) : (rStep S early P Z f uY (s, (d, (c, (l, τ)))) (.inr (.inr (.inr (.inr (.inr x)))))).E G =
    (lazy uY τ x).E fun r => G (.inr (.inr (.inr (.inr (.inr r.1)))), (s, (d, (c, (l, r.2))))) := by
  simp only [rStep, RR, rounds, oracle]
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  refine (E_map _ _ _).trans ?_
  rfl
theorem rs_init (G : NS Pt In X Y HX HY → Rat) : (RR S early P Z f uY).init.E G =
    G (fun _ => ([], fun _ => .idle), ((none, []), ([], ([], [])))) := by
  simp only [RR, rounds, named, coms, tags, oracle]
  iterate 3
    refine (E_map _ _ _).trans ?_
    refine (E_bind _ _ _).trans ?_
    refine (E_pure _ _).trans ?_
  exact (E_map _ _ _).trans (E_pure _ _)

end Frm.Con
