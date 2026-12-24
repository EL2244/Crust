import Frm.AdStill
import Frm.AdDef
import Frm.RunRel
import Frm.KeyAff
namespace Frm.Ad.Ext
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run
open Frm.Key (Maps HP.All HP.map)
variable {Pt Pb In Sl X X' O O' HX HY A C : Type}

/-- Values and opened values are embedded by ι and ω, π undoes ω, and up extends a map to the larger values. -/
structure Lift (X X' O O' : Type) where
  ι : X → X'
  ω : O → O'
  π : O' → O
  up : ((Nat → X) → O) → (Nat → X') → O'
  back : ∀ y, π (ω y) = y
variable (E : Lift X X' O O')
/-- The program that opens the extended maps. -/
def Lift.prg (Γ : Prg Pt Pb In Sl X O HX HY) : Prg Pt Pb In Sl X' O' HX HY :=
  ⟨Γ.once, Γ.G, Γ.W, fun a p m vs => HP.map (Option.map E.up) (Γ.next a p m (vs.map E.π)), E.ω Γ.o0⟩
/-- The source with embedded values. -/
@[reducible] def Lift.src (S : Src Pt Pb X A C) : Src Pt Pb X' A C :=
  ⟨S.σ, S.init, fun s q => (S.hon s q).map fun r => (r.1.map fun z => (z.1, E.ι z.2), r.2), S.adv⟩
/-- On embedded values the extended map gives the embedded value. -/
def Lift.Extends (_ : List Nat) (φ : (Nat → X) → O) : Prop := ∀ v, E.up φ (fun g => E.ι (v g)) = E.ω (φ v)
def Lift.out : EC Pt Pb In O → EC Pt Pb In O'
  | .appr l => .appr l | .pub o => .pub o | .bit b => .bit b | .val o => .val (o.map E.ω)
/-- The simulator embeds the opened values. -/
@[reducible] def Lift.sim (A C : Type) : Simu (EA Pt In Sl ⊕ A) (EC Pt Pb In O' ⊕ C) (EA Pt In Sl ⊕ A) (EC Pt Pb In O ⊕ C) :=
  ⟨Unit, (), fun _ q => (call q).map fun a => (a.map E.out id, ())⟩
theorem Lift.fixed {S : Src Pt Pb X A C} {val} (h : Fixed S val) : Fixed (E.src S) fun s g => E.ι (val s g) :=
  ⟨fun s q r hr => by
    obtain ⟨y, hy, rfl⟩ := supp_map hr
    refine ⟨by simp only [(h.hon _ _ _ hy).1], fun z e => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
    exact congrArg E.ι ((h.hon _ _ _ hy).2 w hw), fun s a r hr => by simp only [h.adv _ _ _ hr]⟩

def cm (c : Cache Pb X) : Cache Pb X' := fun g => (c g).map fun z => (z.1, E.ι z.2)
def em (e : ESt Pt Pb In Sl X O) : ESt Pt Pb In Sl X' O' :=
  ⟨cm E e.c, e.appr, e.held, fun n => (e.ph n).map fun z => (z.1, z.2.map E.ω)⟩
theorem rd_cm (c : Cache Pb X) (g o) : rd (cm E c) g (o.map fun z => (z.1, E.ι z.2)) = ((rd c g o).1, cm E (rd c g o).2) := by
  cases o with
  | none => rfl
  | some x =>
    have : (cm E c).keep g (x.1, E.ι x.2) = cm E (c.keep g x) := by
      unfold Cache.keep; simp only [cm, Option.isSome_map]; split
      · rfl
      · funext j; simp only [put, cm]; split <;> rfl
    simp only [rd, Option.map_some, this, cm, Option.map_map]; rfl
theorem pubs_cm (c : Cache Pb X) : ∀ l, pubs (cm E c) l = pubs c l
  | [] => rfl
  | g :: l => by simp only [pubs, pubs_cm c l, cm]; cases c g <;> rfl
theorem val_cm (c : Cache Pb X) (x0 : X) : (cm E c).val (E.ι x0) = fun g => E.ι (c.val x0 g) := by
  funext g; simp only [Cache.val, cm]; cases c g <;> rfl
theorem E_all {α β : Type} {p : α → Prop} (f : α → β) (uY : List HY) (h : HP HX HY α) (a : HP.All p h) (τ : Table HX HY)
    {G : β × Table HX HY → Rat} {G' : α × Table HX HY → Rat} (k : ∀ o τ, p o → G (f o, τ) = G' (o, τ)) :
    ((HP.map f h).prog.run (lazy uY) τ).E G = (h.prog.run (lazy uY) τ).E G' := by
  induction h generalizing τ with
  | ret o => simp only [HP.map, HP.prog, E_ret]; exact k _ _ a
  | ask x c ih => simp only [HP.map, HP.prog, E_ask]; exact E_congr _ fun r => ih _ (a _) _
theorem E_rd (uY : List HY) (S : Src Pt Pb X A C) (c : Cache Pb X) (i g s τ) (G) :
    ((inL (read1 (cm E c) i g) : Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X') ⊕ HY) _).run (parH uY (E.src S)) (s, τ)).E G =
      ((inL (read1 c i g) : Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) _).run (parH uY S) (s, τ)).E
        fun r => G ((r.1.1, cm E r.1.2), r.2) := by
  rw [E_inL (fun s => (s, τ)) (par_l uY (E.src S) τ), E_inL (fun s => (s, τ)) (par_l uY S τ), E_read1, E_read1, E_map]
  exact E_congr _ fun r => by rw [rd_cm]

variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) (uY : List HY) (S : Src Pt Pb X A C)
noncomputable def xh (e : ESt Pt Pb In Sl X O) (q : SH Pt In HX) :
    Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) (SB Pb HY × ESt Pt Pb In Sl X O) := (exec Γ P x0).hon e q
noncomputable def xn (e : ESt Pt Pb In Sl X O) (q : EA Pt In Sl) :
    Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) (EC Pt Pb In O × ESt Pt Pb In Sl X O) := (exec Γ P x0).net e q
noncomputable def iH : Step (ES Γ S) (SH Pt In HX) (SB Pb HY) := (ideal Γ P x0 uY S).hon
noncomputable def iA : Step (ES Γ S) (IA Pt In Sl HX A) (IC Pt Pb In O HY C) := (ideal Γ P x0 uY S).adv
theorem iH_eq (e w q G) : (iH Γ P x0 uY S (e, w) q).E G = ((xh Γ P x0 e q).run (parH uY S) w).E fun r => G (r.1.1, (r.1.2, r.2)) :=
  E_wrap (xh Γ P x0) (parH uY S) e w q G
theorem iA_net (e w q G) : (iA Γ P x0 uY S (e, w) (.inl q)).E G =
    ((xn Γ P x0 e q).run (parH uY S) w).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap (xn Γ P x0) (parH uY S) e w q _)
theorem iA_low (e w q G) : (iA Γ P x0 uY S (e, w) (.inr q)).E G = (zA uY S w q).E fun r => G (.inr r.1, (e, r.2)) := E_map _ _ _
theorem hon_em (e s τ q G) : ((xh (E.prg Γ) P (E.ι x0) (em E e) q).run (parH uY (E.src S)) (s, τ)).E G =
    ((xh Γ P x0 e q).run (parH uY S) (s, τ)).E fun r => G ((r.1.1, em E r.1.2), r.2) := by
  unfold xh
  cases q with
  | hash x => simp only [exec, E_run_map, E_hp']
  | approve a => simp only [exec, E_ret]; rfl
  | key i => simp only [exec, E_run_map]; exact E_rd E uY S _ _ _ _ _ _
theorem net_em (h : Maps Γ E.Extends) (e s τ q G) : ((xn (E.prg Γ) P (E.ι x0) (em E e) q).run (parH uY (E.src S)) (s, τ)).E G =
    ((xn Γ P x0 e q).run (parH uY S) (s, τ)).E fun r => G ((E.out r.1.1, em E r.1.2), r.2) := by
  unfold xn
  cases q with
  | appr => simp only [exec, E_ret]; rfl
  | hold i g => simp only [exec, E_run_map]; exact E_rd E uY S _ _ _ _ _ _
  | bind a m =>
    have c : ((em E e).ph ((E.prg Γ).name a m) = none ∧ (em E e).Ready (E.prg Γ) P a m) ↔ (e.ph (Γ.name a m) = none ∧ e.Ready Γ P a m) := by
      simp only [em, ESt.Ready, pubs_cm, Option.map_eq_none_iff]; rfl
    simp only [exec, c]
    split
    · rw [E_ret, E_ret]; congr 3
      simp only [em]; congr 1; funext n; show put _ (Γ.name a m) _ n = _; unfold put; split <;> rfl
    · rw [E_ret, E_ret]; rfl
  | opn a m =>
    have e1 : (em E e).ph ((E.prg Γ).name a m) = (e.ph (Γ.name a m)).map fun z => (z.1, z.2.map E.ω) := rfl
    have e2 : pubs (em E e).c ((E.prg Γ).G a) = pubs e.c (Γ.G a) := pubs_cm E _ _
    simp only [exec, e1, e2]
    cases e.ph (Γ.name a m) with
    | none => simp only [Option.map_none, E_ret]; rfl
    | some z =>
      cases pubs e.c (Γ.G a) with
      | none => simp only [Option.map_some, E_ret]; rfl
      | some p =>
        have b : (z.2.map E.ω).map E.π = z.2 := by rw [List.map_map]; exact (List.map_congr_left fun y _ => E.back y).trans (List.map_id _)
        simp only [Option.map_some, E_run_map, E_hp', Lift.prg, b]
        refine E_all _ uY _ (h a p z.1 z.2) τ fun o τ' k => ?_
        cases o with
        | none => rfl
        | some φ =>
          have v : E.up φ ((em E e).c.val (E.ι x0)) = E.ω (φ (e.c.val x0)) := (congrArg _ (val_cm E _ _)).trans (k φ rfl _)
          simp only [Option.map_some, v]; congr 3
          simp only [em]; congr 1; funext n; show put _ (Γ.name a m) _ n = _; unfold put; split
          · simp
          · rfl

/-- **The ideal execution of the extended program on embedded values realizes that of the program**, with no error. -/
theorem lift_realizes (h : Maps Γ E.Extends) :
    Realizes 0 (ideal (E.prg Γ) P (E.ι x0) uY (E.src S)) (E.sim _ _) (ideal Γ P x0 uY S) := by
  refine Le.of_map' (R := (E.sim _ _).on (ideal Γ P x0 uY S)) (fun s : Unit × ES Γ S => ((em E s.2.1, s.2.2) : ES (E.prg Γ) (E.src S)))
    (fun (G : ES (E.prg Γ) (E.src S) → Rat) => ?_) (fun ⟨(u : Unit), (e : ESt Pt Pb In Sl X O), (s : S.σ), (τ : Table HX HY)⟩ q (G : _ × ES (E.prg Γ) (E.src S) → Rat) => ?_)
    fun ⟨(u : Unit), (e : ESt Pt Pb In Sl X O), (s : S.σ), (τ : Table HX HY)⟩ q (G : _ × ES (E.prg Γ) (E.src S) → Rat) => ?_
  · show ((S.par (oracle uY)).init.map fun w => (({} : ESt Pt Pb In Sl X' O'), w)).E G =
      (((S.par (oracle uY)).init.map fun w => (({} : ESt Pt Pb In Sl X O), w)).map fun w => ((), w)).E fun s => G (em E s.2.1, s.2.2)
    rw [E_map, E_map]; exact E_map _ _ _
  · show (iH (E.prg Γ) P (E.ι x0) uY (E.src S) (em E e, s, τ) q).E G =
      ((iH Γ P x0 uY S (e, s, τ) q).map fun r => (r.1, (u, r.2))).E fun r => G (r.1, (em E r.2.2.1, r.2.2.2))
    rw [E_map, iH_eq, iH_eq, hon_em]
  · show (iA (E.prg Γ) P (E.ι x0) uY (E.src S) (em E e, s, τ) q).E G =
      (wrap (E.sim (A ⊕ HX) (C ⊕ HY)).step (iA Γ P x0 uY S) (u, (e, s, τ)) q).E fun r => G (r.1, (em E r.2.2.1, r.2.2.2))
    rw [E_wrap]; simp only [E_run_map, E_call]
    cases q with
    | inl q => rw [iA_net, iA_net, net_em E Γ P x0 uY S h]; rfl
    | inr q => rw [iA_low, iA_low]; rfl

end Frm.Ad.Ext
