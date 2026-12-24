import Frm.RunParty
namespace Frm.Run
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C)

abbrev LS := (Pt → PSt Pt Pb In Sl X O) × RS Γ S
abbrev MS := (Phases Pt Pb In Sl X O × SBox Pt In Sl X O) × ES Γ S
structure Rel (s : LS Γ S) (s' : MS Γ S) : Prop where
  low : s.2 = rs Γ S (s'.1.2, s'.2)
  ph : ∀ i, (s.1 i).ph = s'.1.1 i
  ap : ∀ i, Approved (s.1 i).appr i = Approved s'.2.1.appr i
  core : Core Γ P B.x0 s'.2.1 s'.2.2.2 s'.1.2
  ok : ∀ i nm, PhOk Γ P s'.2.1 s'.2.2.2 s'.1.2.log i nm (s'.1.1 i nm)
noncomputable def Lres := scheme Γ P uY ((box (L := Lab Sl In) B).on S)
noncomputable def Mres := (simRun Γ P B A C).on (ideal Γ P B.x0 uY S)
variable {Γ P B uY S}

theorem leR {a b b' : Rat} (h : b' = b) (k : a ≤ b') : a ≤ b := h ▸ k
theorem Rel.grow {s : Pt → PSt Pt Pb In Sl X O} {l u e w} (h : Rel Γ P B S (s, l) (u, (e, w))) {s' e' w'} (g : Grow e e')
    (hp : e'.ph = e.ph) (x : TExt w.2 w'.2) (ph : ∀ i, (s' i).ph = (s i).ph) (ap : ∀ i, Approved (s' i).appr i = Approved e'.appr i) :
    Rel Γ P B S (s', rs Γ S (u.2, (e', w'))) (u, (e', w')) :=
  ⟨rfl, fun i => (ph i).trans (h.ph i), ap, h.core.mono g x hp, fun i nm => (h.ok i nm).mono g x (fun _ h => h) fun _ _ h _ => h⟩

theorem rel_init (f : LS Γ S → Rat) (f' : MS Γ S → Rat) (h : ∀ s s', Rel Γ P B S s s' → f s ≤ f' s') :
    (Lres Γ P B uY S).init.E f ≤ (Mres Γ P B uY S).init.E f' := by
  have l : (Lres Γ P B uY S).init.E f = S.init.E fun σ => f (fun _ => {}, ((⟨fun _ => none, [], []⟩, σ), [])) :=
    (on_init (run Γ P) _ _).trans ((ora_init _ uY _).trans (on_init (box B) S _))
  have r : (Mres Γ P B uY S).init.E f' = S.init.E fun σ => f' ((fun _ _ => .idle, {}), ({}, (σ, []))) :=
    (E_map _ _ _).trans ((on_init (exec Γ P B.x0) _ _).trans (ora_init S uY _))
  refine le2 l r ?_
  exact E_mono _ fun σ => h _ _ ⟨rfl, fun _ => rfl, fun _ => rfl, ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl,
    fun _ _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩, fun _ _ _ _ h => nomatch h⟩

noncomputable def eHon (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (e : ESt Pt Pb In Sl X O) (q : SH Pt In HX) :
    Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) (SB Pb HY × ESt Pt Pb In Sl X O) := (exec Γ P B.x0).hon e q
noncomputable def rHon (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (s : Pt → PSt Pt Pb In Sl X O) (q : SH Pt In HX) :
    RP Pt Pb In Sl X O HX HY (SB Pb HY × (Pt → PSt Pt Pb In Sl X O)) := (run Γ P).hon s q
theorem rel_hon (s : LS Γ S) (s' : MS Γ S) (q) (h : Rel Γ P B S s s') (f : SB Pb HY × LS Γ S → Rat) (f' : SB Pb HY × MS Γ S → Rat)
    (k : ∀ a t t', Rel Γ P B S t t' → f (a, t) ≤ f' (a, t')) :
    ((Lres Γ P B uY S).hon s q).E f ≤ ((Mres Γ P B uY S).hon s' q).E f' := by
  obtain ⟨s, l⟩ := s
  obtain ⟨u, e, σ, τ⟩ := s'
  obtain rfl : l = _ := h.low
  have a : ((Lres Γ P B uY S).hon (s, rs Γ S (u.2, (e, (σ, τ)))) q).E f =
      ((rHon Γ P s q).run (stR Γ B uY S) (rs Γ S (u.2, (e, (σ, τ))))).E fun r => f (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
  have b : ((Mres Γ P B uY S).hon (u, (e, (σ, τ))) q).E f' =
      ((eHon Γ P B e q).run (parH uY S) (σ, τ)).E fun r => f' (r.1.1, (u, (r.1.2, r.2))) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
  refine le2 a b ?_
  cases q with
  | hash x =>
    simp only [rHon, eHon, run, exec]
    rw [E_run_map, E_run_map, E_inR (fun τ => (σ, τ)) (par_r uY S σ), E_call]
    refine leL ((E_inR (st := stR Γ B uY S) (s1 := lazy uY) (fun τ => rs Γ S (u.2, (e, (σ, τ))))
      (fun s q G => E_map _ _ _) _ τ _).trans (E_call _ _ _ _)) ?_
    exact E_mono_supp fun r hr => k _ _ _ (h.grow Grow.refl rfl (lazy_ext hr).2 (fun _ => rfl) h.ap)
  | approve x =>
    simp only [rHon, eHon, run, exec, E_ret]
    refine k _ _ _ (h.grow (e' := { e with appr := x :: e.appr }) (w' := (σ, τ))
      ⟨CExt.refl _, fun _ m => List.mem_cons_of_mem _ m, fun _ m => m, Grow.refl.ph⟩ rfl (TExt.refl _) (fun i => ?_) fun i => ?_)
    · unfold put; split
      · next c => rw [c]
      · rfl
    · have := h.ap i
      funext W m
      have := congrFun (congrFun this W) m
      unfold put; split
      · next c => subst c; simp only [Approved, List.mem_cons, eq_iff_iff] at this ⊢; grind
      · next c =>
        simp only [Approved, List.mem_cons, eq_iff_iff] at this ⊢
        have n1 : (i, m, none) ≠ x := fun z => c (by rw [← z])
        have n2 : (i, m, some W) ≠ x := fun z => c (by rw [← z])
        grind
  | key i =>
    simp only [rHon, eHon, run, exec]
    rw [E_run_map, E_inL (fun s => (s, τ)) (par_l uY S τ), E_read1, E_ask, ← E_call]
    unfold rs; rw [E_hon]
    simp only [bHon, box]
    rw [E_run_map, E_read1]
    refine E_mono _ fun r => ?_
    rw [E_ret]
    exact k _ _ _ (h.grow (e' := { e with c := (rd e.c 0 r.1).2 }) (w' := (r.2, τ))
      ⟨rd_ext _ _ _, fun _ m => m, fun _ m => m, Grow.refl.ph⟩ rfl (TExt.refl _) (fun _ => rfl) h.ap)

abbrev LA := (Pt × Act Sl In) ⊕ ((BN Pt (Lab Sl In) X O ⊕ A) ⊕ HX)
abbrev LC := Unit ⊕ ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ HY)
noncomputable def sStep (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (A C : Type)
    (u : Phases Pt Pb In Sl X O × SBox Pt In Sl X O) (q : LA (Pt := Pt) (In := In) (Sl := Sl) (X := X) (O := O) (HX := HX) (A := A)) :
    IP Pt Pb In Sl O HX HY A C (LC (Pt := Pt) (In := In) (Sl := Sl) (X := X) (O := O) (HY := HY) (C := C) ×
      (Phases Pt Pb In Sl X O × SBox Pt In Sl X O)) := (simRun Γ P B A C).step u q
theorem rel_adv (hc : B.cor = P.cor) (hB : B.Reads) (s : LS Γ S) (s' : MS Γ S) (q) (h : Rel Γ P B S s s')
    (f : LC × LS Γ S → Rat) (f' : LC × MS Γ S → Rat) (k : ∀ a t t', Rel Γ P B S t t' → f (a, t) ≤ f' (a, t')) (n : ∀ r, 0 ≤ f' r) :
    ((Lres Γ P B uY S).adv s q).E f ≤ ((Mres Γ P B uY S).adv s' q).E f' := by
  obtain ⟨s, l⟩ := s
  obtain ⟨⟨ph, t⟩, e, σ, τ⟩ := s'
  obtain rfl : l = _ := h.low
  have b : ((Mres Γ P B uY S).adv ((ph, t), (e, (σ, τ))) q).E f' =
      ((sStep Γ P B A C (ph, t) q).run (iadv Γ P B uY S) (e, (σ, τ))).E fun r => f' (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
  refine leR b.symm ?_
  rcases q with ⟨i, x⟩ | ((_ | ⟨i, r⟩) | a) | x
  · have a : ((Lres Γ P B uY S).adv (s, rs Γ S (t, (e, (σ, τ)))) (.inl (i, x))).E f =
        ((if P.cor i then .ret ((), s) else (party Γ P.ok i (s i) x).map fun y => ((), put s i y) : RP Pt Pb In Sl X O HX HY _).run
          (stR Γ B uY S) (rs Γ S (t, (e, (σ, τ))))).E fun r => f (.inl r.1.1, (r.1.2, r.2)) := on_l (run Γ P) _ _ _ _ _
    refine leL a ?_; simp only [sStep, simRun]
    cases hi : P.cor i with
    | true => simp only [if_true, E_ret]; exact k _ _ _ h
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [E_ask, E_net]; simp only [eNet, exec, E_ret]
      rw [E_run_map, E_run_map, party_eq, party_eq, E_run_map]
      refine leR (E_run_via (impl Γ B) (iadv Γ P B uY S) _ t (e, (σ, τ))
        fun r : PSt Pt Pb In Sl X O × _ => f' (.inl (), ((put ph i r.1.ph, r.2.1), r.2.2))).symm ?_
      rw [E_run_map, h.ap i, h.ph i]
      refine sim_pstep (s := (t, (e, (σ, τ)))) hB x h.core hi (h.ok i _) _ _ (fun y s' w => k _ _ _ ⟨rfl, fun j => ?_, fun j => ?_, w.core, fun j nm => ?_⟩) fun _ => n _
      · unfold put; dsimp only; split; rfl; exact h.ph j
      · rw [w.ap]; unfold put; dsimp only; split
        · next c => rw [c]; exact h.ap i
        · exact h.ap j
      · have sub : ∀ z ∈ t.log, z ∈ s'.1.log := fun z m => by
          rcases w.log with c | ⟨_, _, c, _⟩ <;> rw [c]; exact m; exact List.mem_cons_of_mem _ m
        have old : (j = i → nm ≠ nmOf Γ x) → PhOk Γ P s'.2.1 s'.2.2.2 s'.1.log j nm (ph j nm) := fun ne =>
          (h.ok j nm).mono w.g w.x sub fun r v m z => by
            rcases w.log with c | ⟨r', v', c, d⟩ <;> rw [c] at m
            · exact m
            · rcases List.mem_cons.1 m with c | m
              · cases c; exact absurd (z.symm.trans d) (ne rfl)
              · exact m
        dsimp only
        by_cases c : j = i
        · subst c; rw [put_self]
          by_cases d : nm = nmOf Γ x
          · subst d; rw [put_self]; exact w.ph
          · rw [put_ne _ _ d]; exact old fun _ => d
        · rw [put_ne _ _ c]; exact old fun z => absurd z c
  · have a : ((Lres Γ P B uY S).adv (s, rs Γ S (t, (e, (σ, τ)))) (.inr (.inl (.inl .log)))).E f =
        f (.inr (.inl (.inl (.log t.log))), (s, rs Γ S (t, (e, (σ, τ))))) :=
      (on_r (run Γ P) _ _ _ _ _).trans ((padv_l ((box B).on S) (oracle uY) _ _ _ _).trans ((on_l (box B) S _ _ _ _).trans (E_ret _ _ _ _)))
    refine leL a ?_; simp only [sStep, simRun, E_ret]; exact k _ _ _ h
  · have a : ((Lres Γ P B uY S).adv (s, rs Γ S (t, (e, (σ, τ)))) (.inr (.inl (.inl (.allow i r))))).E f =
        ((if t.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → t.Asked j r then
          .ret (BD.bit true, (⟨e.c, t.log, (i, r) :: t.allowed⟩ : BSt Pt Pb (Lab Sl In) X O))
          else .ret (.bit false, ⟨e.c, t.log, t.allowed⟩) : SP Pt Pb X _).run S.hon σ).E
          fun z => f (.inr (.inl (.inl z.1.1)), (s, ((z.1.2, z.2), τ))) :=
      (on_r (run Γ P) _ _ _ _ _).trans ((padv_l ((box B).on S) (oracle uY) _ _ _ _).trans (on_l (box B) S _ _ _ _))
    refine leL a ?_; simp only [sStep, simRun]
    split
    · next c =>
      rw [E_ret, E_ret]
      refine k _ _ ((ph, { t with allowed := (i, r) :: t.allowed }), (e, (σ, τ))) ⟨rfl, h.ph, h.ap,
        ⟨h.core.entry, h.core.bound, h.core.vals, fun j r' m => ?_, h.core.one⟩, h.ok⟩
      rcases List.mem_cons.1 m with z | m
      · cases z; exact hc ▸ c
      · exact h.core.allowed j r' m
    · rw [E_ret, E_ret]; exact k _ _ _ h
  · have l : ((Lres Γ P B uY S).adv (s, rs Γ S (t, (e, (σ, τ)))) (.inr (.inl (.inr a)))).E f =
        (S.adv σ a).E fun z => f (.inr (.inl (.inr z.1)), (s, rs Γ S (t, (e, (z.2, τ))))) :=
      (on_r (run Γ P) _ _ _ _ _).trans ((padv_l ((box B).on S) (oracle uY) _ _ _ _).trans (on_r (box B) S _ _ _ _))
    have m : ∀ G, (iadv Γ P B uY S (e, (σ, τ)) (.inr (.inl a))).E G = (S.adv σ a).E fun z => G (.inr (.inl z.1), (e, (z.2, τ))) :=
      fun G => (E_map _ _ _).trans (E_map (fun z : C × S.σ => ((.inl z.1 : C ⊕ HY), (z.2, τ))) (S.adv σ a) _)
    refine leL l ?_; simp only [sStep, simRun, inR, inL, call]
    rw [E_run_map, E_ask, m]
    refine E_mono _ fun z => ?_
    simp only [inR, E_ret]
    exact k _ _ _ (h.grow (w' := (z.2, τ)) Grow.refl rfl (TExt.refl _) (fun _ => rfl) h.ap)
  · have l : ((Lres Γ P B uY S).adv (s, rs Γ S (t, (e, (σ, τ)))) (.inr (.inr x))).E f =
        (lazy uY τ x).E fun z => f (.inr (.inr z.1), (s, rs Γ S (t, (e, (σ, z.2))))) :=
      (on_r (run Γ P) _ _ _ _ _).trans (padv_r ((box B).on S) (oracle uY) _ _ _ _)
    refine leL l ?_; simp only [sStep, simRun]
    rw [E_run_map, E_hashI]
    exact E_mono_supp fun r hr => k _ _ _ (h.grow (w' := (σ, r.2)) Grow.refl rfl (lazy_ext hr).2 (fun _ => rfl) h.ap)

end Frm.Run
