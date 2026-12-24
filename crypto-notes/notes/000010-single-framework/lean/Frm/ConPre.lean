import Frm.ConOffPlain
import Frm.ConFinal
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Sig Frm.Lss
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) (Z : Shr Pt K) (uY : List HY)

def img : RA Pt In X X → RA Pt In X Y
  | .list i s e => .list i s fun j => S.φ (e j)
  | .appr => .appr | .pub => .pub | .name a => .name a | .give i => .give i
  | .begin i s => .begin i s | .reveal i s => .reveal i s | .resp i s => .resp i s
abbrev KA (Pt In X Y HX : Type) := RA Pt In X Y ⊕ (Empty ⊕ HX)
abbrev KC (Pt In X Y HY : Type) := RC Pt In X Y ⊕ (Empty ⊕ HY)
def imgK : KA Pt In X X HX → KA Pt In X Y HX | .inl q => .inl (img S q) | .inr z => .inr z
/-- **cr with ideal proofs of knowledge.** -/
noncomputable def crK : Res (SH Pt In HX) (SB (Pub Pt Y) HY) (KA Pt In X X HX) (KC Pt In X Y HY) :=
  { cr S P Z uY with adv := fun s q => (cr S P Z uY).adv s (imgK S q) }

def conv (e : X) (_ : Unit) (q : OA Pt In Y HX) : Prog (OA Pt In X HX) (OC Pt In X Y HY) (OC Pt In X Y HY × Unit) :=
  .ask (match q with | .hash x => .hash x | .appr => .appr | .pub => .pub | .give i => .give i | .sign m _ => .sign m e) fun c => .ret (c, ())
abbrev Pre (Pt In X : Type) := Sess Pt In → Pt → Pt → X
def offset (pe : Pre Pt In X) : KA Pt In X X HX → X | .inl (.reveal i s) => msum K (bad P s.2.1) (pe s i) | _ => 0
noncomputable def keepE (pe : Pre Pt In X) : KA Pt In X X HX → KC Pt In X Y HY → Pre Pt In X
  | .inl (.list i s e), .inl (.bit true) => put pe s (put (pe s) i e)
  | _, _ => pe
/-- The simulator of cr, which keeps the preimages and names their sum. -/
noncomputable def simK : Simu (KA Pt In X X HX) (KC Pt In X Y HY) (OA Pt In X HX) (OC Pt In X Y HY) where
  τ := QSt Pt In X Y × Pre Pt In X
  t0 := ({ a := fun _ => 0 }, fun _ _ _ => 0)
  step t q := (((simCr S P Z).step t.1 (imgK S q)).via (conv (offset (K := K) P t.2 q)) ()).map fun r => (r.1.1, (r.1.2, keepE t.2 q r.1.1))

def Ok {α : Type} (e : X) (Q : α → Prop) : Prog (OA Pt In Y HX) (OC Pt In X Y HY) α → Prop
  | .ret a => Q a
  | .ask q k => (∀ m d, q = .sign m d → d = S.φ e) ∧ ∀ c, Ok e Q (k c)
  | .coin _ k => ∀ b, Ok e Q (k b)
noncomputable def oA : Step (Con.Off.St Pt In X HX HY) (OA Pt In Y HX) (OC Pt In X Y HY) := (offs S P uY).adv
noncomputable def pA : Step (Con.Off.St Pt In X HX HY) (OA Pt In X HX) (OC Pt In X Y HY) := (offsP S P uY).adv
theorem ok_le {α : Type} {e : X} {Q : α → Prop} (T : Prog (OA Pt In Y HX) (OC Pt In X Y HY) α) (h : Ok S e Q T) (s) (f f')
    (hf : ∀ a s, Q a → f (a, s) ≤ f' ((a, ()), s)) : (T.run (oA S P uY) s).E f ≤ ((T.via (conv e) ()).run (pA S P uY) s).E f' := by
  induction T generalizing s with
  | ret a => exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (hf a s h)
  | coin d k ih => exact le2 (E_coin _ _ _ _ _) (E_coin _ _ _ _ _) (E_mono _ fun b => ih b (h b) s)
  | ask q k ih =>
    refine le2 (E_ask _ _ _ _ _) (E_ask _ _ _ _ _) ?_
    cases q with
    | sign m d => rw [h.1 m d rfl]; exact E_mono _ fun r => ih _ (h.2 _) _
    | _ => exact E_mono _ fun r => ih _ (h.2 _) _
theorem ok_map {α β : Type} {e : X} {Q : β → Prop} (g : α → β) (T : Prog (OA Pt In Y HX) (OC Pt In X Y HY) α)
    (h : Ok S e (fun a => Q (g a)) T) : Ok S e Q (T.map g) := by
  induction T with
  | ret a => exact h
  | coin d k ih => exact fun b => ih b (h b)
  | ask q k ih => exact ⟨h.1, fun c => ih c (h.2 c)⟩

def PInv (t : QSt Pt In X Y) (pe : Pre Pt In X) : Prop := ∀ s i d, t.st s i = .listed d → d = fun j => S.φ (pe s i j)
theorem PInv.to {t t' : QSt Pt In X Y} {pe : Pre Pt In X} (h : PInv S t pe) (e : t'.st = t.st) (s i) (g : Stage Pt Y) (hg : ∀ d, g ≠ .listed d) :
    PInv S (t'.to s i g) pe := fun s' i' d c => by
  by_cases a : s' = s
  · subst a
    by_cases b : i' = i
    · subst b; simp only [QSt.to, put_self] at c; exact absurd c (hg d)
    · simp only [QSt.to, put_self, put_ne _ _ b, e] at c; exact h _ _ _ c
  · simp only [QSt.to, put_ne _ _ a, e] at c; exact h _ _ _ c

theorem step_ok {t : QSt Pt In X Y} {pe : Pre Pt In X} (h : PInv S t pe) (q : KA Pt In X X HX) :
    Ok S (offset (K := K) P pe q) (fun r => PInv S r.2 (keepE pe q r.1)) ((simCr (HY := HY) S P Z).step t (imgK S q)) := by
  have F : ∀ {α : Type} e (Q : α → Prop), Ok S e Q (Prog.fail : Prog (OA Pt In Y HX) (OC Pt In X Y HY) α) := fun _ _ b => b.elim
  rcases q with q | z | x
  · refine ok_map S _ _ ?_
    cases q with
    | appr => exact ⟨nofun, fun c => by cases c <;> first | exact h | exact F _ _⟩
    | name a => simp only [img, simNet]; split <;> exact h
    | pub =>
      simp only [img, simNet]; split
      · exact ⟨nofun, fun c => by cases c <;> first | exact h | exact F _ _⟩
      · exact h
    | give i =>
      simp only [img, simNet]; split
      · exact ⟨nofun, fun _ => h⟩
      · exact h
    | begin i s =>
      simp only [img, simNet]; split
      · refine ⟨nofun, fun c => ?_⟩
        cases c with
        | appr l => dsimp only; split; exact h.to S rfl s i _ nofun; exact h
        | _ => exact F _ _
      · exact h
    | list i s e =>
      simp only [img, simNet]; split
      · intro s' i' d c
        by_cases a : s' = s
        · subst a
          by_cases b : i' = i
          · subst b; simp only [QSt.to, put_self, keepE] at c ⊢; cases c; rfl
          · simp only [QSt.to, put_self, put_ne _ _ b, keepE] at c ⊢; exact h _ _ _ c
        · simp only [QSt.to, put_ne _ _ a, keepE] at c ⊢; exact h _ _ _ c
      · exact h
    | reveal i s =>
      simp only [img, simNet]; split
      · next d hd =>
        split
        · split
          · exact h.to S rfl s i _ nofun
          · refine ⟨fun m d' c => ?_, fun c => ?_⟩
            · cases c; rw [h s i d hd]; exact Con.phi_msum S _ _
            · cases c with
              | sig r z => exact fun u => h.to S (t' := { t with w := _ }) rfl s i _ nofun
              | _ => exact F _ _
        · exact h
      · exact h
    | resp i s =>
      simp only [img, simNet]; split
      · split
        · refine ⟨nofun, fun c => ?_⟩
          cases c with
          | pub y => exact ⟨nofun, fun c => by cases c <;> first | exact h.to S rfl s i _ nofun | exact F _ _⟩
          | _ => exact F _ _
        · exact h
      · exact h
  · exact z.elim
  · exact ⟨nofun, fun c => by cases c <;> first | exact h | exact F _ _⟩

noncomputable def simI : Res (SH Pt In HX) (SB (Pub Pt Y) HY) (KA Pt In X X HX) (KC Pt In X Y HY) :=
  { (simCr S P Z).on (offs S P uY) with adv := fun s q => ((simCr S P Z).on (offs S P uY)).adv s (imgK S q) }
def rename {α : Type} : Prog (SH Pt In HX ⊕ KA Pt In X X HX) (SB (Pub Pt Y) HY ⊕ KC Pt In X Y HY) α →
    Prog (SH Pt In HX ⊕ KA Pt In X Y HX) (SB (Pub Pt Y) HY ⊕ KC Pt In X Y HY) α
  | .ret a => .ret a
  | .coin d k => .coin d fun b => rename (k b)
  | .ask q k => .ask (match q with | .inl h => .inl h | .inr a => .inr (imgK S a)) fun c => rename (k c)
theorem out_rename {α : Type} (R : Res (SH Pt In HX) (SB (Pub Pt Y) HY) (KA Pt In X Y HX) (KC Pt In X Y HY)) (T) (g : α → Rat) :
    (Prog.out T (Res.sys { R with adv := fun s q => R.adv s (imgK S q) })).E g = ((rename S T).out R.sys).E g := by
  rw [E_out, E_out]
  refine E_congr _ fun s => ?_
  induction T generalizing s with
  | ret a => rfl
  | coin d k ih => exact (E_coin _ _ _ _ _).trans ((E_congr _ fun b => ih b s).trans (E_coin _ _ _ _ _).symm)
  | ask q k ih =>
    cases q with
    | inl h => exact (E_ask _ _ _ _ _).trans ((E_congr _ fun r => ih _ _).trans
        (E_ask R.sys.step (.inl h) (fun c => rename S (k c)) s fun r => g r.1).symm)
    | inr a => exact (E_ask _ _ _ _ _).trans ((E_congr _ fun r => ih _ _).trans
        (E_ask R.sys.step (.inr (imgK S a)) (fun c => rename S (k c)) s fun r => g r.1).symm)

theorem crK_offsP {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hZ : Z.Ok X P) : Realizes 0 (crK S P Z uY) (simK S P Z) (offsP S P uY) := by
  have a : Le 0 (crK S P Z uY) (simI S P Z uY) := fun α T g hg =>
    le2 (out_rename S _ T g) (congrArg (· + 0) (out_rename S _ T g)) (cr_realizes hS hY hZ α (rename S T) g hg)
  refine a.trans0 (Le.of_sim (R := simI S P Z uY) (R' := (simK S P Z).on (offsP S P uY))
    (fun u v => u.1 = v.1.1 ∧ u.2 = v.2 ∧ PInv S v.1.1 v.1.2) (fun f f' hf _ => ?_) (fun u v q h f f' hf _ => ?_) fun u v q h f f' hf _ => ?_)
  · exact le2 (E_map _ _ _) (E_map _ _ _) (E_mono _ fun s => hf _ _ ⟨rfl, rfl, fun _ _ _ => nofun⟩)
  · obtain ⟨t, s⟩ := u; obtain ⟨⟨t', pe⟩, s'⟩ := v; obtain ⟨rfl, rfl, h⟩ := h
    exact le2 (E_map _ _ _) (E_map _ _ _) (E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, h⟩)
  · obtain ⟨t, s⟩ := u; obtain ⟨⟨t', pe⟩, s'⟩ := v; obtain ⟨rfl, rfl, h⟩ := h
    exact le2 (E_wrap (simCr S P Z).step (oA S P uY) t s (imgK S q) f)
      ((E_wrap (simK S P Z).step (pA S P uY) (t, pe) s q f').trans (E_run_map _ _ _ _ _))
      (ok_le S P uY _ (step_ok S P Z h q) s _ _ fun a s c => hf _ _ _ ⟨rfl, rfl, c⟩)

/-- **With proofs of knowledge, commit and reveal realizes the single-party signer**, with no error. -/
theorem crK_realizes {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hZ : Z.Ok X P) :
    Realizes 0 (crK S P Z uY) ((simK S P Z).comp (simP S)) ((S.alg (Pt := Pt)).res P true uY) :=
  ((crK_offsP S P Z uY hS hY hZ).trans (offs_plain (S := S) (P := P) (uY := uY) hS.shift)).mono (by decide +kernel)

end Frm.Con
