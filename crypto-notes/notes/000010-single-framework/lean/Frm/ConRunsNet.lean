import Frm.ConNetRealStep
import Frm.ConRunsTwo
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (early : Bool) (lam : List Pt → Pt → K) (P : Pol Pt) (s : Sess Pt In)

abbrev GQ (Pt In Y HX : Type) := SH Pt In HX ⊕ ((Pt × NA Pt In Y) ⊕ (DA Pt ⊕ ((CLab Pt In × Y) ⊕ (Unit ⊕ HX))))
abbrev GB (Pt In X Y HY : Type) := SB (Pub Pt Y) HY ⊕ (NC X Y ⊕ (Option (PK Pt Y ⊕ X) ⊕ (Nat ⊕ (List (Pt × Echo Pt In) ⊕ HY))))
abbrev GP (Pt In X Y HX HY α : Type) := Prog (GQ Pt In Y HX) (GB Pt In X Y HY) α
/-- An honest member approves and commits. For a corrupt member the adversary reads the share, draws the nonce and commits. -/
noncomputable def commit1 (j : Pt) : GP Pt In X Y HX HY (Nat × X × X) := .ask (.inr (.inr (.inl (.give j)))) fun _ =>
  if P.cor j then .ask (.inr (.inr (.inl (.show j)))) fun a => .coin (Dist.unif S.uX) fun k =>
    .ask (.inr (.inr (.inr (.inl ((j, s), S.φ k))))) fun b => .ret (match b with | .inr (.inr (.inr (.inl h))) => h | _ => 0, k,
      match a with | .inr (.inr (.inl (some (.inr x)))) => x | _ => 0)
  else .ask (.inl (.approve (j, s.2.2, some s.2.1))) fun _ => .ask (.inr (.inl (j, .begin s))) fun a =>
    .ret (match a with | .inr (.inl (.handle h)) => h | _ => 0, 0, 0)
def list1 (L : Pt → Nat) (j : Pt) : GP Pt In X Y HX HY Unit :=
  if P.cor j then .ret () else .ask (.inr (.inl (j, .list s L))) fun _ => .ret ()
def open1 (g : Pt → Nat × X × X) (j : Pt) : GP Pt In X Y HX HY Y := if P.cor j then .ret (S.φ (g j).2.1) else
  .ask (.inr (.inl (j, .opn s))) fun a => .ret (match a with | .inr (.inl (.img r)) => r | _ => 0)
def resp1 (y : Y) (g : Pt → Nat × X × X) (B : Pt → Y) (j : Pt) : GP Pt In X Y HX HY X :=
  if P.cor j then viaHash (.ask (S.enc y (msum K s.2.1 B) s.2.2) fun h => .ret ((g j).2.1 + smul (S.chal h * lam s.2.1 j) (g j).2.2))
  else .ask (.inr (.inl (j, .resp s B))) fun a => .ret (match a with | .inr (.inl (.val z)) => z | _ => 0)
/-- **The session s.** It delivers commitments, echoes, images and responses, adds them up and verifies the signature. -/
noncomputable def run1 : GP Pt In X Y HX HY Bool := .ask (.inr (.inr (.inl .start))) fun _ => .ask (.inr (.inr (.inl .pub))) fun a =>
  match a with
  | .inr (.inr (.inl (some (.inl y)))) => (gather (commit1 S P s) (0, 0, 0) s.2.1).bind fun g =>
      (gather (list1 P s fun j => (g j).1) () s.2.1).bind fun _ => (gather (open1 S P s g) 0 s.2.1).bind fun B =>
        (gather (resp1 S lam P s y.1 g B) 0 s.2.1).bind fun z =>
          viaHash (S.vf (Pt := Pt) (.key y.1) s.2.2 (msum K s.2.1 B, msum K s.2.1 z))
  | _ => .ret false

abbrev GL (Pt In Y HX HY : Type) := List (Com (CLab Pt In) Y) × (List (Pt × Echo Pt In) × Table HX HY)
abbrev GS (Pt In X Y HX HY : Type) := Con.NPS Pt In X × (DS Pt (PK Pt Y) X × GL Pt In Y HX HY)
variable (D : Dist (PK Pt Y × (Pt → X))) (uY : List HY)
noncomputable def cH : Step (List (Com (CLab Pt In) Y)) (CH (CLab Pt In) Y) (Nat ⊕ Bool) := (coms (CLab Pt In) (id : Y → Y)).hon
noncomputable def gL : Step (GL Pt In Y HX HY) (NH Pt In Y HX) ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY)) := both cH (both (Lss.tgH P.cor) (lazy uY))
noncomputable def gM : Step (DS Pt (PK Pt Y) X × GL Pt In Y HX HY) (Pt ⊕ NH Pt In Y HX) (Option (PK Pt Y × X) ⊕ ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY))) :=
  both (dealer D P.cor).hon (gL P uY)
noncomputable def gS : Step (GS Pt In X Y HX HY) (GQ Pt In Y HX) (GB Pt In X Y HY) :=
  (rounds S early lam P id uY (dealer D P.cor)).sys.step
noncomputable def gN : Con.NPS Pt In X → Pt × NA Pt In Y → Prog (Pt ⊕ NH Pt In Y HX)
    (Option (PK Pt Y × X) ⊕ ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY))) (NC X Y × Con.NPS Pt In X) := (signers S early lam P).net
theorem gM_eq : ((dealer D P.cor).par ((coms (CLab Pt In) id).par ((tags P.cor (Echo Pt In)).par (oracle (HX := HX) uY)))).hon = gM P D uY := by
  funext a q; rcases q with q | q | q | q <;> rfl

section steps
variable (ps : Con.NPS Pt In X) (dl : DS Pt (PK Pt Y) X) (lo : GL Pt In Y HX HY)
theorem gS_deal (d) (F) : (gS S early lam P D uY (ps, (dl, lo)) (.inr (.inr (.inl d)))).E F =
    ((dealer D P.cor).adv dl d).E fun r => F (.inr (.inr (.inl r.1)), (ps, (r.2, lo))) :=
 by
  have : gS S early lam P D uY (ps, (dl, lo)) (.inr (.inr (.inl d))) = ((((dealer D P.cor).adv dl d).map fun r =>
    (Sum.inl r.1, ((r.2 : DS Pt (PK Pt Y) X), lo))).map fun r => (Sum.inr r.1, (ps, r.2))).map fun r => (.inr r.1, r.2) := rfl
  rw [this, E_map, E_map, E_map]
theorem gS_com (c) (F) : (gS S early lam P D uY (ps, (dl, lo)) (.inr (.inr (.inr (.inl c))))).E F =
    F (.inr (.inr (.inr (.inl lo.1.length))), (ps, (dl, (lo.1 ++ [⟨c.1, c.2, true⟩], lo.2)))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))))
theorem gS_appr (a) (F) : (gS S early lam P D uY (ps, (dl, lo)) (.inl (.approve a))).E F =
    F (.inl .unit, (put ps a.1 (a :: (ps a.1).1, (ps a.1).2), (dl, lo))) :=
  (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))
theorem gL_hash (x) (G) : ((inR (inR (call x))).run (gL P uY) lo).E G = (lazy uY lo.2.2 x).E fun r => G (r.1, (lo.1, (lo.2.1, r.2))) := by
  unfold gL; rw [E_bothR _ _ _ lo.1 lo.2, E_bothR _ _ _ lo.2.1 lo.2.2, E_call]
theorem gL_tag {α : Type} (T : Prog (TgH Pt (Echo Pt In)) Bool α) (G) : ((inR (inL T)).run (gL P uY) lo).E G =
    (T.run (Lss.tgH P.cor) lo.2.1).E fun r => G (r.1, (lo.1, (r.2, lo.2.2))) := by
  unfold gL; rw [E_bothR _ _ _ lo.1 lo.2, E_bothL _ _ _ lo.2.1 lo.2.2]
theorem gL_com (q) (G) : ((inL (call q)).run (gL P uY) lo).E G = (cH lo.1 q).E fun r => G (r.1, (r.2, lo.2)) := by
  unfold gL; rw [E_bothL _ _ _ lo.1 lo.2, E_call]
theorem gS_h (x) (F) : (gS S early lam P D uY (ps, (dl, lo)) (.inl (.hash x))).E F =
    (lazy uY lo.2.2 x).E fun r => F (.inl (.y r.1), (ps, (dl, (lo.1, (lo.2.1, r.2))))) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ?_))
  rw [gM_eq]
  exact (E_bothR _ _ _ dl lo _).trans (gL_hash P uY lo x _)
theorem gS_hash {α : Type} (T : Prog HX HY α) (F) : ((viaHash T).run (gS S early lam P D uY) (ps, (dl, lo))).E F =
    (T.run (lazy uY) lo.2.2).E fun r => F (r.1, (ps, (dl, (lo.1, (lo.2.1, r.2))))) := by
  obtain ⟨c, l, τ⟩ := lo
  induction T generalizing τ with
  | ret x => exact (E_ret _ _ _ _).trans (E_ret (lazy uY) x τ fun r => F (r.1, (ps, (dl, (c, (l, r.2)))))).symm
  | coin d k ih => exact (E_coin _ _ _ _ _).trans ((E_congr _ fun b => ih b τ).trans (E_coin (lazy uY) d _ _ _).symm)
  | ask x k ih =>
    unfold viaHash
    refine (E_ask _ _ _ _ _).trans (Eq.trans ?_ (E_ask (lazy uY) x k τ fun r => F (r.1, (ps, (dl, (c, (l, r.2)))))).symm)
    rw [gS_h]
    exact E_congr _ fun r => ih _ _
theorem gS_act (i x) (k : PK Pt Y × (Pt → X)) (F) (c : ¬ P.cor i = true) (h : dl.1 = some k) (g : i ∈ dl.2) :
    (gS S early lam P D uY (ps, (dl, lo)) (.inr (.inl (i, x)))).E F =
    ((signer S early lam P.ok i k.1.1 (k.2 i) (ps i).1 (ps i).2 x).run (gL P uY) lo).E fun r =>
      F (.inr (.inl r.1.1), (put ps i ((ps i).1, r.1.2), (dl, r.2))) := by
  have : gS S early lam P D uY (ps, (dl, lo)) (.inr (.inl (i, x))) = ((wrap (gN S early lam P) (gM P D uY) (ps, (dl, lo)) (i, x)).map fun r => (Sum.inl r.1, r.2)).map fun r => (.inr r.1, r.2) := by
    rw [← gM_eq]; rfl
  rw [this, E_map, E_map, E_wrap]
  refine (congrArg (fun T => (Prog.run (gM P D uY) T (dl, lo)).E _) (if_neg c)).trans ((E_run_bind _ _ _ _ _).trans ?_)
  refine (E_bothL _ _ _ dl lo _).trans ((E_call _ _ _ _).trans ((E_pure _ _).trans ?_))
  simp only [if_pos g, h, Option.map_some]
  exact (E_run_map _ _ _ _ _).trans (E_bothR _ _ _ dl lo _)
theorem gL_echo (on : Bool) (L : Pt → Nat) (h : ∀ j ∈ s.2.1, P.cor j = true ∨ (j, (s, s.2.1.map L)) ∈ lo.2.1) (G) :
    ((echo on s L : NP Pt In Y HX HY Bool).run (gL P uY) lo).E G = G (true, lo) := by
  unfold echo; split
  · rw [gL_tag, E_checkEach]; exact congrArg (fun b => G (b, lo)) (by simpa using h)
  · exact E_ret _ _ _ _
theorem cH_labels (cs : List (Com (CLab Pt In) Y)) (c) (h : ∀ p ∈ c, cs[p.1]?.map (·.lab) = some p.2) :
    cH cs (.labels c) = .pure (.inr true, cs) := by
  simp only [cH, coms]; congr; exact @decide_eq_true _ (_) h
theorem cH_values (cs : List (Com (CLab Pt In) Y)) (c) (h : ∀ p ∈ c, ∃ l, cs[p.1]? = some ⟨l, p.2, true⟩) :
    cH cs (.values c) = .pure (.inr true, cs) := by
  simp only [cH, coms]; congr; exact @decide_eq_true _ (_) h
theorem gL_test (q) (h : cH lo.1 q = .pure (.inr true, lo.1)) (G) :
    ((test q : NP Pt In Y HX HY Bool).run (gL P uY) lo).E G = G (true, lo) := by
  unfold test; rw [E_run_map, gL_com, h, E_pure]
end steps

variable (k : PK Pt Y × (Pt → X))
def Made (j : Pt) (x : Nat × X × X) (n : X) (u : GS Pt In X Y HX HY) : Prop :=
  j ∈ u.2.1.2 ∧ u.2.2.1[x.1]? = some ⟨(j, s), S.φ n, P.cor j⟩ ∧ (P.cor j = true → x.2 = (n, k.2 j)) ∧
    (¬ P.cor j = true → (u.1 j).2 s = .com n x.1)
theorem commit1_sure (hX : S.uX ≠ []) (ho : P.ok s.2.1) (j : Pt) (hj : j ∈ s.2.1) (u : GS Pt In X Y HX HY) (hI : u.2.1.1 = some k)
    (hp : (u.1 j).2 s = .idle) :
    Sure ((commit1 S P s j).run (gS S early lam P D uY) u) fun r => r.2.2.1.1 = some k ∧ (∃ n, Made S P s k j r.1 n r.2) ∧
      ∀ i, i ≠ j → ((u.1 i).2 s = .idle → (r.2.1 i).2 s = .idle) ∧ ∀ y, (∃ n, Made S P s k i y n u) → ∃ n, Made S P s k i y n r.2 := by
  obtain ⟨ps, ⟨o, gv⟩, cs, lo⟩ := u
  cases hI
  refine .ask1 (.inr (.inr (.inl none))) (ps, ((some k, j :: gv), (cs, lo))) (fun g => (gS_deal S early lam P D uY ps _ _ _ g).trans (E_pure _ _)) ?_
  by_cases c : P.cor j = true
  · rw [if_pos c]
    refine .ask1 (.inr (.inr (.inl (some (.inr (k.2 j)))))) (ps, ((some k, j :: gv), (cs, lo)))
      (fun g => (gS_deal S early lam P D uY ps _ _ _ g).trans ((E_pure _ _).trans (by simp only [c, if_true]))) ?_
    refine .coin (mass_unif hX) fun n => .ask1 _ _ (gS_com S early lam P D uY ps _ _ _) (.ret ⟨rfl,
      ⟨n, List.mem_cons_self, by simp [c], fun _ => rfl, fun x => absurd c x⟩,
      fun i _ => ⟨id, fun y ⟨n, h⟩ => ⟨n, List.mem_cons_of_mem _ h.1, app_keep _ h.2.1, h.2.2⟩⟩⟩)
  · rw [if_neg c]
    refine .ask1 _ _ (gS_appr S early lam P D uY ps _ _ _) ?_
    refine .ask (R := fun r => ∃ n : X, r = (.inr (.inl (.handle cs.length)),
      (put ps j ((j, s.2.2, some s.2.1) :: (ps j).1, put (ps j).2 s (.com n cs.length)),
        ((some k, j :: gv), (cs ++ [⟨(j, s), S.φ n, false⟩], lo))))) (fun g hg => ?_) ?_
    · rw [gS_act S early lam P D uY _ _ _ j _ k g c rfl List.mem_cons_self]
      simp only [put_self, signer, put_twice]
      rw [if_pos ⟨hp, ho, hj, .inr List.mem_cons_self⟩, E_coin]
      refine (E_congr _ fun n => ?_).trans (mass_unif hX)
      rw [E_run_map, gL_com]
      exact (E_pure _ _).trans (hg _ ⟨n, rfl⟩)
    · rintro _ ⟨n, rfl⟩
      refine .ret ⟨rfl, ⟨n, List.mem_cons_self, by simp [c], fun x => absurd x c, fun _ => by simp only [put_self]⟩,
        fun i e => ⟨?_, fun y ⟨n, h⟩ => ⟨n, List.mem_cons_of_mem _ h.1, app_keep _ h.2.1, ?_⟩⟩⟩
      · simp only [put_ne _ _ e]; exact id
      · simp only [put_ne _ _ e]; exact h.2.2

variable (dl : DS Pt (PK Pt Y) X) (hk : dl.1 = some k) (hg : ∀ j ∈ s.2.1, j ∈ dl.2) (L : Pt → Nat) (n : Pt → X)
include hk hg
theorem list1_sure (cs) (hc : ∀ j ∈ s.2.1, cs[L j]? = some ⟨(j, s), S.φ (n j), P.cor j⟩) (j : Pt) (hj : j ∈ s.2.1) (u : GS Pt In X Y HX HY)
    (hI : u.2.1 = dl ∧ u.2.2.1 = cs) (hp : ¬ P.cor j = true → (u.1 j).2 s = .com (n j) (L j)) :
    Sure ((list1 P s L j).run (gS S early lam P D uY) u) fun r => (r.2.2.1 = dl ∧ r.2.2.2.1 = cs) ∧
      (¬ P.cor j = true → (r.2.1 j).2 s = .listed (n j) L ∧ (j, (s, s.2.1.map L)) ∈ r.2.2.2.2.1) ∧
      ∀ i, i ≠ j → ((¬ P.cor i = true → (u.1 i).2 s = .com (n i) (L i)) → ¬ P.cor i = true → (r.2.1 i).2 s = .com (n i) (L i)) ∧
        ∀ _ : Unit, (¬ P.cor i = true → (u.1 i).2 s = .listed (n i) L ∧ (i, (s, s.2.1.map L)) ∈ u.2.2.2.1) →
          ¬ P.cor i = true → (r.2.1 i).2 s = .listed (n i) L ∧ (i, (s, s.2.1.map L)) ∈ r.2.2.2.2.1 := by
  obtain ⟨ps, _, _, l, τ⟩ := u
  obtain ⟨rfl, rfl⟩ := hI
  unfold list1
  by_cases c : P.cor j = true
  · rw [if_pos c]; exact .ret ⟨⟨rfl, rfl⟩, fun x => absurd c x, fun _ _ => ⟨id, fun _ => id⟩⟩
  · rw [if_neg c]
    refine .ask1 (.inr (.inl .tag)) (put ps j ((ps j).1, put (ps j).2 s (.listed (n j) L)), (_, (_, ((j, (s, s.2.1.map L)) :: l, τ))))
      (fun g => ?_) (.ret ⟨⟨rfl, rfl⟩, fun _ => ⟨by simp only [put_self], List.mem_cons_self⟩, fun i e => ⟨?_, fun _ h x => ⟨?_, ?_⟩⟩⟩)
    · rw [gS_act S early lam P D uY _ _ _ j _ k g c hk (hg j hj)]
      simp only [signer, show (ps j).2 s = _ from hp c]
      rw [E_run_bind, gL_test P uY _ _ (cH_labels _ _ fun p hp => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp; exact (congrArg _ (hc i hi)).trans rfl)]
      simp only [and_self, if_true]
      rw [E_run_map, gL_tag, E_call, Lss.tgH_send, E_pure]
    · simp only [put_ne _ _ e]; exact id
    · simp only [put_ne _ _ e]; exact (h x).1
    · exact List.mem_cons_of_mem _ (h x).2

def Shut (j : Pt) (u : GS Pt In X Y HX HY) : Prop :=
  u.2.2.1[L j]? = some ⟨(j, s), S.φ (n j), P.cor j⟩ ∧ (¬ P.cor j = true → (u.1 j).2 s = .listed (n j) L)
def Shown (j : Pt) (y : Y) (u : GS Pt In X Y HX HY) : Prop :=
  y = S.φ (n j) ∧ u.2.2.1[L j]? = some ⟨(j, s), S.φ (n j), true⟩ ∧ (¬ P.cor j = true → (u.1 j).2 s = .shown (n j) L)
theorem open1_sure (g : Pt → Nat × X × X) (lg) (hl : ∀ j ∈ s.2.1, P.cor j = true ∨ (j, (s, s.2.1.map L)) ∈ lg) (j : Pt) (hj : j ∈ s.2.1)
    (hn : P.cor j = true → (g j).2.1 = n j) (u : GS Pt In X Y HX HY) (hI : u.2.1 = dl ∧ u.2.2.2.1 = lg) (hp : Shut S P s L n j u) :
    Sure ((open1 S P s g j).run (gS S early lam P D uY) u) fun r => (r.2.2.1 = dl ∧ r.2.2.2.2.1 = lg) ∧ Shown S P s L n j r.1 r.2 ∧
      ∀ i, i ≠ j → (Shut S P s L n i u → Shut S P s L n i r.2) ∧ ∀ y, Shown S P s L n i y u → Shown S P s L n i y r.2 := by
  obtain ⟨ps, _, cs, _, τ⟩ := u
  obtain ⟨rfl, rfl⟩ := hI
  unfold open1
  by_cases c : P.cor j = true
  · rw [if_pos c]; exact .ret ⟨⟨rfl, rfl⟩, ⟨congrArg S.φ (hn c), c ▸ hp.1, fun x => absurd c x⟩, fun _ _ => ⟨id, fun _ => id⟩⟩
  · rw [if_neg c]
    have p1 : cs[L j]? = _ := hp.1
    have off : ∀ i y b, i ≠ j → cs[L i]? = some ⟨(i, s), y, b⟩ →
        (cs.modify (L j) fun c => { c with opened := true })[L i]? = some ⟨(i, s), y, b⟩ := fun i y b e h => by
      rw [List.getElem?_modify_ne _ _ fun x => by rw [x, h] at p1; cases p1; exact e rfl, h]
    refine .ask1 (.inr (.inl (.img (S.φ (n j))))) (put ps j ((ps j).1, put (ps j).2 s (.shown (n j) L)),
      (_, (cs.modify (L j) fun c => { c with opened := true }, (_, τ)))) (fun g => ?_)
      (.ret ⟨⟨rfl, rfl⟩, ⟨rfl, by simp [p1], fun _ => by simp only [put_self]⟩, fun i e =>
        ⟨fun h => ⟨off _ _ _ e h.1, ?_⟩, fun y h => ⟨h.1, off _ _ _ e h.2.1, ?_⟩⟩⟩)
    · rw [gS_act S early lam P D uY _ _ _ j _ k g c hk (hg j hj)]
      simp only [signer, show (ps j).2 s = _ from hp.2 c]
      rw [E_run_bind, gL_echo P s uY _ _ L hl]
      simp only [if_true]
      rw [E_run_map, gL_com]; exact E_pure _ _
    · simp only [put_ne _ _ e]; exact h.2
    · simp only [put_ne _ _ e]; exact h.2.2

def Gave (B : Pt → Y) (j : Pt) (z : X) (u : GS Pt In X Y HX HY) : Prop :=
  ∀ h, Agrees h u.2.2.2.2 → n j + smul (S.chal (h (S.enc k.1.1 (msum K s.2.1 B) s.2.2)) * lam s.2.1 j) (k.2 j) = z
theorem resp1_sure (hY : uY ≠ []) (g : Pt → Nat × X × X) (B : Pt → Y) (cs lg) (hc : ∀ j ∈ s.2.1, ∃ l, cs[L j]? = some ⟨l, B j, true⟩)
    (hl : ∀ j ∈ s.2.1, P.cor j = true ∨ (j, (s, s.2.1.map L)) ∈ lg) (j : Pt) (hj : j ∈ s.2.1)
    (hn : P.cor j = true → (g j).2 = (n j, k.2 j)) (u : GS Pt In X Y HX HY) (hI : u.2.1 = dl ∧ u.2.2.1 = cs ∧ u.2.2.2.1 = lg)
    (hp : ¬ P.cor j = true → (u.1 j).2 s = .shown (n j) L) :
    Sure ((resp1 S lam P s k.1.1 g B j).run (gS S early lam P D uY) u) fun r => (r.2.2.1 = dl ∧ r.2.2.2.1 = cs ∧ r.2.2.2.2.1 = lg) ∧
      Gave S lam s k n B j r.1 r.2 ∧ ∀ i, i ≠ j → ((¬ P.cor i = true → (u.1 i).2 s = .shown (n i) L) →
        ¬ P.cor i = true → (r.2.1 i).2 s = .shown (n i) L) ∧ ∀ y, Gave S lam s k n B i y u → Gave S lam s k n B i y r.2 := by
  obtain ⟨ps, d0, cs, lg, τ⟩ := u
  obtain ⟨rfl, rfl, rfl⟩ := hI
  unfold resp1
  by_cases c : P.cor j = true
  · rw [if_pos c, hn c]
    refine .via _ (gS_hash S early lam P D uY ps _ _ _) (.ask (sure_lazy hY τ _) fun r x => .ret
      (R := fun r => Sub τ r.2 ∧ ∀ h, Agrees h r.2 → n j + smul (S.chal (h (S.enc k.1.1 (msum K s.2.1 B) s.2.2)) * lam s.2.1 j) (k.2 j) = r.1)
      ⟨x.1, fun h a => by rw [x.2 h a]⟩) fun r x => ⟨⟨rfl, rfl, rfl⟩, x.2, fun i _ => ⟨id, fun y d h v => d h (x.1 h v)⟩⟩
  · rw [if_neg c]
    refine .ask (R := fun r => ∃ z t τ', r = (.inr (.inl (.val z)), (put ps j t, (d0, (cs, (lg, τ'))))) ∧ Sub τ τ' ∧ ∀ h, Agrees h τ' →
      n j + smul (S.chal (h (S.enc k.1.1 (msum K s.2.1 B) s.2.2)) * lam s.2.1 j) (k.2 j) = z) (fun G hG => ?_) ?_
    · rw [gS_act S early lam P D uY _ _ _ j _ k G c hk (hg j hj)]
      simp only [signer, show (ps j).2 s = _ from hp c]
      rw [E_run_bind, gL_echo P s uY _ _ L hl, E_run_bind, gL_test P uY _ _ (cH_values _ _ fun p hp => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp; exact hc i hi)]
      simp only [and_self, if_true]
      rw [E_run_map, gL_hash]
      exact sure_lazy hY τ _ _ fun r x => hG _ ⟨_, _, _, rfl, x.1, fun h a => by rw [x.2 h a]⟩
    · rintro _ ⟨z, t, τ', rfl, x⟩
      refine .ret ⟨⟨rfl, rfl, rfl⟩, x.2, fun i e => ⟨?_, fun y d h v => d h (x.1 h v)⟩⟩
      simp only [put_ne _ _ e]; exact id
omit hk hg

/-- **Commit, echo, open, respond: correctness.** If the weights recover the key from the dealt shares, a session of any allowed
set, in which corrupt members are absent or follow the protocol, ends in a valid signature, in four rounds and in three. -/
theorem rounds_runs (hX : S.uX ≠ []) (hY : uY ≠ []) (ho : P.ok s.2.1) (hn : s.2.1.Nodup) (hm : D.mass = 1)
    (hD : ∀ k, D.Supp k → S.φ (msum K s.2.1 fun i => smul (lam s.2.1 i) (k.2 i)) = k.1.1) :
    ((run1 S lam P s).out (rounds S early lam P id uY (dealer D P.cor)).sys).Pr id = 1 := by
  refine Sure.out (.at (fun _ => ([], fun _ => .idle), ((none, []), ([], ([], [])))) (fun g => ?_) ?_)
  · exact (E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans
      ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _))))))))))
  show Sure ((run1 S lam P s).run (gS S early lam P D uY) _) _
  refine .ask (R := fun r => ∃ k, D.Supp k ∧ r.2 = (fun _ => ([], fun _ => .idle), ((some k, []), ([], ([], []))))) ?_ ?_
  · exact .via (fun k => (.inr (.inr (.inl none)), (fun _ => ([], fun _ => .idle), ((some k, []), ([], ([], []))))))
      (fun g => (gS_deal S early lam P D uY _ _ _ _ g).trans (E_map (fun k => ((none : Option (PK Pt Y ⊕ X)),
        ((some k, []) : DS Pt (PK Pt Y) X))) D _)) (.of hm fun _ c => c) fun k c => ⟨k, c, rfl⟩
  rintro ⟨a, _⟩ ⟨k, hk, rfl⟩
  refine .ask1 (.inr (.inr (.inl (some (.inl k.1))))) _ (fun g => (gS_deal S early lam P D uY _ _ _ _ g).trans (E_pure _ _)) ?_
  refine (Sure.gather _ _ (fun u => u.2.1.1 = some k) (fun j u => (u.1 j).2 s = .idle) (fun j y u => ∃ n, Made S P s k j y n u) _ hn
    (fun j hj u => commit1_sure S early lam P s D uY k hX ho j hj u) _ rfl fun _ _ => rfl).bind fun ⟨g, u1⟩ h1 => ?_
  obtain ⟨n, m⟩ := Classical.axiomOfChoice (r := fun j n => j ∈ s.2.1 → Made S P s k j (g j) n u1) fun j => by
    by_cases c : j ∈ s.2.1
    · exact (h1.2.1 j c).imp fun _ x _ => x
    · exact ⟨0, fun x => absurd x c⟩
  have hg := fun j c => (m j c).1
  refine (Sure.gather _ _ (fun u => u.2.1 = u1.2.1 ∧ u.2.2.1 = u1.2.2.1) (fun j u => ¬ P.cor j = true → (u.1 j).2 s = .com (n j) (g j).1)
    (fun j _ u => ¬ P.cor j = true → (u.1 j).2 s = .listed (n j) (fun j => (g j).1) ∧ (j, (s, s.2.1.map fun j => (g j).1)) ∈ u.2.2.2.1)
    _ hn (list1_sure S early lam P s D uY k u1.2.1 h1.1 hg (fun j => (g j).1) n u1.2.2.1
    fun j c => (m j c).2.1) u1 ⟨rfl, rfl⟩ fun j c => (m j c).2.2.2).bind fun ⟨_, u2⟩ h2 => ?_
  have hl : ∀ j ∈ s.2.1, P.cor j = true ∨ (j, (s, s.2.1.map fun j => (g j).1)) ∈ u2.2.2.2.1 := fun j c =>
    (Classical.em _).imp id fun x => (h2.2.1 j c x).2
  refine (Sure.gather _ _ (fun u => u.2.1 = u1.2.1 ∧ u.2.2.2.1 = u2.2.2.2.1) (Shut S P s (fun j => (g j).1) n)
    (Shown S P s (fun j => (g j).1) n) _ hn (fun j c => open1_sure S early lam P s D uY k u1.2.1 h1.1 hg (fun j => (g j).1) n g _ hl j c
    fun x => congrArg Prod.fst ((m j c).2.2.1 x)) u2 ⟨h2.1.1, rfl⟩ fun j c =>
      ⟨(congrArg (·[(g j).1]?) h2.1.2).trans (m j c).2.1, fun x => (h2.2.1 j c x).1⟩).bind fun ⟨B, u3⟩ h3 => ?_
  refine (Sure.gather _ _ (fun u => u.2.1 = u1.2.1 ∧ u.2.2.1 = u3.2.2.1 ∧ u.2.2.2.1 = u2.2.2.2.1)
    (fun j u => ¬ P.cor j = true → (u.1 j).2 s = .shown (n j) fun j => (g j).1) (Gave S lam s k n B) _ hn (fun j c => resp1_sure S early lam P s D uY k u1.2.1 h1.1 hg (fun j => (g j).1) n hY g B u3.2.2.1 _
    (fun j c => ⟨_, (h3.2.1 j c).2.1.trans (by rw [show B j = _ from (h3.2.1 j c).1])⟩) hl j c (m j c).2.2.1) u3 ⟨h3.1.1, rfl, h3.1.2⟩
    fun j c => (h3.2.1 j c).2.2).bind fun ⟨z, ps, dl, lo⟩ h4 => ?_
  refine .via _ (gS_hash S early lam P D uY ps dl lo _) (.ask (sure_lazy hY _ _) fun r c => .ret (R := fun r => r.1 = true) ?_) fun _ c => c
  have a := agrees_some r.2 r.1
  refine _root_.decide_eq_true ?_
  show S.φ (msum K s.2.1 z) = msum K s.2.1 B + smul (S.chal r.1) k.1.1
  rw [← msum_congr fun j hj => h4.2.1 j hj _ (c.1 _ a), c.2 _ a, cr_correct _ n k.2 _ _ _ rfl, hD k hk,
    msum_congr (f := B) fun j c => (h3.2.1 j c).1]

end Frm.Con
