import Frm.AdStillStep
namespace Frm.Ad
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Run
variable {Pt Pb In Sl X O HX HY Out A C α : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (x0 : X) (uY : List HY) (S : Src Pt Pb X A C)

theorem E_hashA (p : Prog HX HY α) (c e) (z : ZT S HX HY) (G : α → Rat) :
    ((hashA p).run (sA Γ ok fit x0 uY S) (c, (e, z))).E (fun r => G r.1) = (p.run (lazy uY) z.2).E fun r => G r.1 := by
  induction p generalizing z with
  | ret x => simp only [hashA, E_ret]
  | coin d k ih => simp only [hashA, E_coin]; exact E_congr _ fun b => ih b z
  | ask x k ih =>
    simp only [hashA, E_ask, sA_hon, xH, exec, E_run_map, E_hp', E_call]
    exact E_congr _ fun r => ih r.1 (z.1, r.2)
theorem E_viaH (p : Prog HX HY α) (e) (z : ZT S HX HY) (G : α → Rat) :
    ((viaHash p).run (sB Γ ok x0 uY S) (e, z)).E (fun r => G r.1) = (p.run (lazy uY) z.2).E fun r => G r.1 := by
  induction p generalizing z with
  | ret x => simp only [viaHash, E_ret]
  | coin d k ih => simp only [viaHash, E_coin]; exact E_congr _ fun b => ih b z
  | ask x k ih =>
    simp only [viaHash, E_ask, sB_hon, xH, exec, E_run_map, E_hp', E_call]
    exact E_congr _ fun r => ih r.1 (z.1, r.2)
theorem excused {l l' : AL Pt In} {c : List Pt} {once : Bool} (h2 : ∀ x ∈ l', (once = true ∧ x.1 ∈ c) ∨ x ∈ l) {m}
    (h : (pol ok []).Signed once l' m) : Excused ok once (l, c) m := by
  obtain ⟨W, o, g⟩ := h
  refine ⟨W, o, ?_⟩
  unfold Pol.Gate at g ⊢
  cases once
  · obtain ⟨j, b1, b2, b3⟩ := g
    exact ⟨j, b1, b2, b3.imp (fun y => (h2 _ y).resolve_left (by simp)) fun y => (h2 _ y).resolve_left (by simp)⟩
  · intro j hj n
    have n' : j ∉ c := mem_false.1 n
    exact (g j hj (cor_nil ok j)).imp (fun y => (h2 _ y).resolve_left fun k => n' k.2) fun y => (h2 _ y).resolve_left fun k => n' k.2

noncomputable def finA (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool) (r : (Pt × In × Out) × (AL Pt In × List Pt)) :
    GP Pt Pb In HX HY A C Bool := .ask (.inl (.inl (.key r.1.1))) fun a => match a with
  | .inl (.inl (.key (some k))) => if Excused ok once r.2 r.1.2.1 then .ret false else hashA (vf k r.1.2.1 r.1.2.2)
  | _ => .ret false
noncomputable def finB (P : Pol Pt) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool) (r : (Pt × In × Out) × AL Pt In) :
    Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) Bool := .ask (.inl (.key r.1.1)) fun a => match a with
  | .inl (.key (some k)) => if P.Signed once r.2 r.1.2.1 then .ret false else viaHash (vf k r.1.2.1 r.1.2.2)
  | _ => .ret false
theorem fin_le (vf : Pb → In → Out → Prog HX HY Bool) (o a b) (h : Lk Γ S a b) :
    ((finA ok Γ.once vf (o, a.1)).run (sA Γ ok fit x0 uY S) a.2).E (fun x => ind (id x.1)) ≤
      ((finB (pol ok []) Γ.once vf (o, b.2.1)).run (sB Γ ok x0 uY S) b.2.2).E fun x => ind (id x.1) := by
  obtain ⟨l, c, e, z, l', rfl, rfl, _, h2⟩ := h
  simp only [finA, finB, E_ask, sA_hon, sB_hon, xH, exec, E_run_map, E_rd]
  refine E_mono _ fun r => ?_
  have nn : ∀ x : Bool × (ESt Pt Pb In Sl X O × ZT S HX HY), 0 ≤ ind (id x.1) := fun x => ind_nonneg _
  have w : (wa e l').c = e.c := rfl
  rw [w]
  generalize rd e.c 0 r.1 = y
  obtain ⟨_ | k, c'⟩ := y
  · simp only [E_ret]; exact Rat.le_refl
  · dsimp only
    by_cases x : Excused ok Γ.once (l, c) o.2.1
    · rw [if_pos x, E_ret]; exact E_nonneg _ nn
    · rw [if_neg x, if_neg fun y => x (excused ok h2 y)]
      exact le_of_eq' ((E_hashA Γ ok fit x0 uY S _ _ _ _ fun b => ind (id b)).trans (E_viaH Γ ok x0 uY S _ _ _ fun b => ind (id b)).symm)

theorem run_game {Q D σ Λ β : Type} (nt : Λ → Q → Prog Q D (D × Λ)) (st : Step σ Q D) (T : Prog Q D β) (l : Λ) (s : σ)
    (fin : β × Λ → Prog Q D Bool) (g : Bool → Rat) : (((T.via nt l).bind fin).run st s).E (fun r => g r.1) =
      (T.run (wrap nt st) (l, s)).E fun r => ((fin (r.1, r.2.1)).run st r.2.2).E fun x => g x.1 :=
  (E_run_bind _ _ _ _ _).trans (E_run_via nt st T l s fun r => ((fin (r.1, r.2.1)).run st r.2.2).E fun x => g x.1)
theorem run_inner {Q D Q' D' σ Λ β : Type} (impl : Λ → Q → Prog Q' D' (D × Λ)) (st : Step σ Q' D') (T : Prog Q D β) (l : Λ) (s : σ)
    (G : β × σ → Rat) : (((T.via impl l).map Prod.fst).run st s).E G =
      (T.run (wrap impl st) (l, s)).E fun r => G (r.1, r.2.2) :=
  (E_run_map _ _ _ _ _).trans (E_run_via impl st T l s fun r => G (r.1, r.2.2))

/-- **The forging probability against the ideal execution with adaptive corruptions is at most that of `toStill T` against the ideal execution with no corrupt party.** -/
theorem forgeA_still (vf : Pb → In → Out → Prog HX HY Bool) (T : Prog (QA Pt In Sl HX A) (AA Pt Pb In O HY C) (Pt × In × Out)) :
    forgeA ok Γ.once vf (idealA Γ ok fit x0 uY S) T ≤
      forge (pol ok []) Γ.once vf (ideal Γ (pol ok []) x0 uY S) (toStill Γ ok fit T) := by
  have key : ∀ z : ZT S HX HY,
      (((T.via noteA ([], [])).bind (finA ok Γ.once vf)).run (sA Γ ok fit x0 uY S) ([], ({}, z))).E (fun r => ind (id r.1)) ≤
      ((((toStill Γ ok fit T).via note []).bind (finB (pol ok []) Γ.once vf)).run (sB Γ ok x0 uY S) ({}, z)).E
        fun r => ind (id r.1) := fun z => by
    rw [run_game noteA _ T _ _ _ fun b => ind (id b), run_game note _ _ _ _ _ fun b => ind (id b), toStill, run_inner]
    exact run_sim (Lk Γ S) (fun s s' q h => still_step Γ ok fit x0 uY S s s' q h) T _ _
      ⟨[], [], {}, z, [], rfl, rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩ _ _
      (fun o t t' h => fin_le Γ ok fit x0 uY S vf o t t' h) fun r => E_nonneg _ fun x => ind_nonneg _
  have e1 : forgeA ok Γ.once vf (idealA Γ ok fit x0 uY S) T = (idealA Γ ok fit x0 uY S).sys.init.E fun s =>
      (((T.via noteA ([], [])).bind (finA ok Γ.once vf)).run (sA Γ ok fit x0 uY S) s).E fun r => ind (id r.1) :=
    E_out ((T.via noteA ([], [])).bind (finA ok Γ.once vf)) (idealA Γ ok fit x0 uY S).sys fun b => ind (id b)
  have e2 : forge (pol ok []) Γ.once vf (ideal Γ (pol ok []) x0 uY S) (toStill Γ ok fit T) =
      (ideal Γ (pol ok []) x0 uY S).sys.init.E fun s => ((((toStill Γ ok fit T).via note []).bind (finB (pol ok []) Γ.once vf)).run
        (sB Γ ok x0 uY S) s).E fun r => ind (id r.1) :=
    E_out (((toStill Γ ok fit T).via note []).bind (finB (pol ok []) Γ.once vf)) (ideal Γ (pol ok []) x0 uY S).sys fun b => ind (id b)
  rw [e1, e2]
  have i1 : ∀ G : List Pt × (ESt Pt Pb In Sl X O × ZT S HX HY) → Rat, (idealA Γ ok fit x0 uY S).sys.init.E G =
      (S.par (oracle uY)).init.E fun z => G ([], ({}, z)) := fun G => (E_map _ _ _).trans (E_map _ _ _)
  have i2 : ∀ G : ESt Pt Pb In Sl X O × ZT S HX HY → Rat, (ideal Γ (pol ok []) x0 uY S).sys.init.E G =
      (S.par (oracle uY)).init.E fun z => G ({}, z) := fun G => E_map _ _ _
  exact Rat.le_trans (le_of_eq' (i1 _)) (Rat.le_trans (E_mono _ key) (le_of_eq' (i2 fun s =>
    ((((toStill Γ ok fit T).via note []).bind (finB (pol ok []) Γ.once vf)).run (sB Γ ok x0 uY S) s).E fun r => ind (id r.1)).symm))

end Frm.Ad
