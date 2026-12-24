import Frm.RunLiveDef
import Frm.SumRunsBase
import Frm.AdW
import Frm.AdWRun
import Frm.AdWLift
import Frm.AdAbs
import Frm.AdMain
import Frm.CmaAbs
namespace Frm.Ad.W
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Run
variable {Pt Pb In Sl X O HX HY K Out A C A' C' : Type} {δ ε : Rat}

noncomputable def vN (B : BoxPar Pt X O) (b : BSt Pt Pb (Lab Sl In) X O) (q : VN Pt (Lab Sl In) X O) :
    SP Pt Pb X (VD Pt (Lab Sl In) X O × BSt Pt Pb (Lab Sl In) X O) := (vbox B).net b q

theorem names_mem {l l' : Lg Pt In Sl X O} (h : Names l l') (j r) : (∃ v, (j, r, v) ∈ l) ↔ ∃ v, (j, r, v) ∈ l' := by
  have k : ∀ l : Lg Pt In Sl X O, (∃ v, (j, r, v) ∈ l) ↔ (j, r) ∈ l.map fun x => (x.1, x.2.1) := fun l =>
    ⟨fun ⟨v, m⟩ => List.mem_map.2 ⟨_, m, rfl⟩, fun m => by
      obtain ⟨⟨a, b, v⟩, m', e⟩ := List.mem_map.1 m; cases e; exact ⟨v, m'⟩⟩
  rw [k, k, h]
theorem names_all {l l' : Lg Pt In Sl X O} (h : Names l l') {cor r} : All cor l r ↔ All cor l' r := by
  unfold All; simp only [names_mem h]
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C)
structure Rel (s : LS Γ S) (s' : MS Γ S) : Prop where
  low : ∃ l, Names l s'.1.2.log ∧ s.2 = rv Γ S l (s'.1.2, s'.2)
  ph : ∀ i, (s.1 i).ph = s'.1.1 i
  ap : ∀ i, Approved (s.1 i).appr i = Approved s'.2.1.appr i
  core : Core Γ P B.x0 s'.2.1 s'.2.2.2 s'.1.2
  ok : ∀ i nm, PhOk Γ P s'.2.1 s'.2.2.2 s'.1.2.log i nm (s'.1.1 i nm)
noncomputable def Lres := scheme Γ P uY ((vbox (L := Lab Sl In) B).on S)
noncomputable def Mres := (simRun Γ P B A C).on (ideal Γ P B.x0 uY S)
noncomputable def sStep (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (A C : Type)
    (u : Phases Pt Pb In Sl X O × SBox Pt In Sl X O) (q : NA Pt In Sl X O HX A) :
    IP Pt Pb In Sl O HX HY A C (NC Pt In Sl X O HY C × (Phases Pt Pb In Sl X O × SBox Pt In Sl X O)) := (simRun Γ P B A C).step u q
variable {Γ P B uY S}
theorem Rel.grow {s : Pt → PSt Pt Pb In Sl X O} {l0 u e w l} (h : Rel Γ P B S (s, l0) (u, (e, w))) (nm : Names l u.2.log) {s' e' w'}
    (g : Grow e e') (hp : e'.ph = e.ph) (x : TExt w.2 w'.2) (ph : ∀ i, (s' i).ph = (s i).ph)
    (ap : ∀ i, Approved (s' i).appr i = Approved e'.appr i) : Rel Γ P B S (s', rv Γ S l (u.2, (e', w'))) (u, (e', w')) :=
  ⟨⟨l, nm, rfl⟩, fun i => (ph i).trans (h.ph i), ap, h.core.mono g x hp, fun i nm => (h.ok i nm).mono g x fun _ _ h _ => h⟩
theorem fetch {e : ESt Pt Pb In Sl X O} {τ t} (σ : S.σ) (hc : B.cor = P.cor) (c : Core Γ P B.x0 e τ t) {r} (a : All B.cor t.log r) :
    ∃ e' t', Grow e e' ∧ e'.c = e.c ∧ e'.appr = e.appr ∧ t'.log = t.log ∧ t'.allowed = t.allowed ∧ Core Γ P B.x0 e' τ t' ∧
      Known Γ B.x0 e' r ∧
      ∀ G, ((value Γ t r).run (iadv Γ P B uY S) (e, (σ, τ))).E G = G ((r.fn (e.c.val B.x0), t'), (e', (σ, τ))) := by
  obtain ⟨j, hj, n⟩ := a.2
  obtain ⟨v, m⟩ := a.1 j hj n
  obtain ⟨a', p, m', vs, ⟨k, st, pr⟩, rd⟩ := c.entry _ m
  refine E_value σ c k (hc ▸ n) st (fun _ i hi x => ?_) pr rd
  obtain ⟨v', z⟩ := a.1 i hi (hc ▸ x)
  have lab : r.lab = (a', m', vs.length + 1) := st.1
  exact ⟨r, v', z, by rw [nameR, lab], by rw [lab]⟩
theorem rel_hon (s : LS Γ S) (s' : MS Γ S) (q) (h : Rel Γ P B S s s') (f : SB Pb HY × LS Γ S → Rat) (f' : SB Pb HY × MS Γ S → Rat)
    (k : ∀ a t t', Rel Γ P B S t t' → f (a, t) ≤ f' (a, t')) :
    ((Lres Γ P B uY S).hon s q).E f ≤ ((Mres Γ P B uY S).hon s' q).E f' := by
  obtain ⟨s, l0⟩ := s
  obtain ⟨u, e, σ, τ⟩ := s'
  obtain ⟨l, nml, rfl⟩ := h.low
  have a : ((Lres Γ P B uY S).hon (s, rv Γ S l (u.2, (e, (σ, τ)))) q).E f =
      ((rHon Γ P s q).run (stR Γ B uY S) (rv Γ S l (u.2, (e, (σ, τ))))).E fun r => f (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
  have b : ((Mres Γ P B uY S).hon (u, (e, (σ, τ))) q).E f' =
      ((eHon Γ P B e q).run (parH uY S) (σ, τ)).E fun r => f' (r.1.1, (u, (r.1.2, r.2))) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
  refine le2 a b ?_
  cases q with
  | hash x =>
    simp only [rHon, eHon, Frm.run, exec]
    rw [E_run_map, E_run_map, E_inR (fun τ => (σ, τ)) (par_r uY S σ), E_call]
    refine leL ((E_inR (st := stR Γ B uY S) (s1 := lazy uY) (fun τ => rv Γ S l (u.2, (e, (σ, τ))))
      (fun s q G => E_map _ _ _) _ τ _).trans (E_call _ _ _ _)) ?_
    exact E_mono_supp fun r hr => k _ _ _ (h.grow nml Grow.refl rfl (lazy_ext hr).2 (fun _ => rfl) h.ap)
  | approve x =>
    simp only [rHon, eHon, Frm.run, exec, E_ret]
    refine k _ _ _ (h.grow nml (e' := { e with appr := x :: e.appr }) (w' := (σ, τ))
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
    simp only [rHon, eHon, Frm.run, exec]
    rw [E_run_map, E_inL (fun s => (s, τ)) (par_l uY S τ), E_read1, E_ask, ← E_call]
    unfold rv; rw [E_hon]
    simp only [bHon, Frm.box]
    rw [E_run_map, E_read1]
    refine E_mono _ fun r => ?_
    rw [E_ret]
    exact k _ _ _ (h.grow nml (e' := { e with c := (rd e.c 0 r.1).2 }) (w' := (r.2, τ))
      ⟨rd_ext _ _ _, fun _ m => m, fun _ m => m, Grow.refl.ph⟩ rfl (TExt.refl _) (fun _ => rfl) h.ap)

theorem rel_adv (hc : B.cor = P.cor) (hB : B.Reads) (s : LS Γ S) (s' : MS Γ S) (q) (h : Rel Γ P B S s s')
    (f : NC Pt In Sl X O HY C × LS Γ S → Rat) (f' : NC Pt In Sl X O HY C × MS Γ S → Rat) (k : ∀ a t t', Rel Γ P B S t t' → f (a, t) ≤ f' (a, t')) (n : ∀ r, 0 ≤ f' r) :
    ((Lres Γ P B uY S).adv s q).E f ≤ ((Mres Γ P B uY S).adv s' q).E f' := by
  obtain ⟨s, l0⟩ := s
  obtain ⟨⟨ph, t⟩, e, σ, τ⟩ := s'
  obtain ⟨l, nml, rfl⟩ := h.low
  have b : ((Mres Γ P B uY S).adv ((ph, t), (e, (σ, τ))) q).E f' =
      ((sStep Γ P B A C (ph, t) q).run (iadv Γ P B uY S) (e, (σ, τ))).E fun r => f' (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
  refine leR b.symm ?_
  have net : ∀ q, ((Lres Γ P B uY S).adv (s, rv Γ S l (t, (e, (σ, τ)))) (.inr (.inl (.inl q)))).E f =
      ((Ad.W.vN B ⟨e.c, l, t.allowed⟩ q).run S.hon σ).E fun z => f (.inr (.inl (.inl z.1.1)), (s, ((z.1.2, z.2), τ))) := fun q =>
    (on_r (run Γ P) _ _ _ _ _).trans ((padv_l ((vbox B).on S) (oracle uY) _ _ _ _).trans (on_l (vbox B) S _ _ _ _))
  rcases q with ⟨i, x⟩ | ((_ | ⟨i, r⟩ | r) | a) | x
  · have a : ((Lres Γ P B uY S).adv (s, rv Γ S l (t, (e, (σ, τ)))) (.inl (i, x))).E f =
        ((if P.cor i then .ret ((), s) else (party Γ P.ok i (s i) x).map fun y => ((), put s i y) : RP Pt Pb In Sl X O HX HY _).run
          (stR Γ B uY S) (rv Γ S l (t, (e, (σ, τ))))).E fun r => f (.inl r.1.1, (r.1.2, r.2)) := on_l (run Γ P) _ _ _ _ _
    refine leL a ?_; simp only [sStep, simRun]
    cases hi : P.cor i with
    | true => simp only [if_true, E_ret]; exact k _ _ _ h
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [E_ask, E_net]; simp only [eNet, exec, E_ret]
      rw [E_run_map, E_run_map, party, party, E_run_map]
      refine leR (E_run_via (impl Γ B) (iadv Γ P B uY S) _ t (e, (σ, τ))
        fun r : PSt Pt Pb In Sl X O × _ => f' (.inl (), ((put ph i r.1.ph, r.2.1), r.2.2))).symm ?_
      rw [E_run_map, h.ap i, h.ph i]
      refine sim_pstep (s := (t, (e, (σ, τ)))) hB x h.core (h.ok i _) l nml _ _ (fun y l' s' nm' w => k _ _ _ ⟨⟨l', nm', rfl⟩, fun j => ?_, fun j => ?_, w.core, fun j nm => ?_⟩) fun _ => n _
      · unfold put; dsimp only; split; rfl; exact h.ph j
      · rw [w.ap]; unfold put; dsimp only; split
        · next c => rw [c]; exact h.ap i
        · exact h.ap j
      · have old : (j = i → nm ≠ nmOf Γ x) → PhOk Γ P s'.2.1 s'.2.2.2 s'.1.log j nm (ph j nm) := fun ne =>
          (h.ok j nm).mono w.g w.x fun r v m z => by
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
  · refine leL (net .log) ?_; simp only [sStep, simRun, Ad.W.vN, vbox, E_ret]
    rw [show (l.map fun x => (x.1, x.2.1)) = _ from nml]; exact k _ _ _ h
  · refine leL (net (.allow i r)) ?_; simp only [sStep, simRun, Ad.W.vN, vbox]
    by_cases c : t.Asked i r ∧ All B.cor t.log r
    · obtain ⟨e', t', g, c1, c2, c3, c4, co, kn, ev⟩ := fetch (uY := uY) σ hc h.core c.2
      rw [if_pos c, if_pos (show BSt.Asked (⟨e.c, l, t.allowed⟩ : BSt Pt Pb (Lab Sl In) X O) i r ∧ All B.cor l r from ⟨(names_mem nml _ _).2 c.1, (names_all nml).2 c.2⟩),
        E_ret, E_run_map, ev]
      refine k _ _ ((ph, { t' with allowed := (i, r) :: t'.allowed }), (e', (σ, τ))) ⟨⟨l, c3 ▸ nml, by simp only [rv, c1, c4]⟩, h.ph,
        c2 ▸ h.ap, ⟨co.entry, co.bound, co.vals, fun j r' m => ?_, co.one⟩, fun j nm => c3 ▸ (h.ok j nm).mono g (TExt.refl _) fun _ _ m _ => m⟩
      rcases List.mem_cons.1 m with z | m
      · cases z; exact kn
      · exact co.allowed j r' m
    · rw [if_neg c, if_neg (show ¬ (BSt.Asked (⟨e.c, l, t.allowed⟩ : BSt Pt Pb (Lab Sl In) X O) i r ∧ All B.cor l r) from fun z => c ⟨(names_mem nml _ _).1 z.1, (names_all nml).1 z.2⟩),
        E_ret, E_ret]; exact k _ _ _ h
  · refine leL (net (.look r)) ?_; simp only [sStep, simRun, Ad.W.vN, vbox, E_ret]
    by_cases c : All B.cor t.log r
    · obtain ⟨e', t', g, c1, c2, c3, c4, co, kn, ev⟩ := fetch (uY := uY) σ hc h.core c
      rw [if_pos c, if_pos ((names_all nml).2 c), E_run_map, ev]
      exact k _ _ ((ph, t'), (e', (σ, τ))) ⟨⟨l, c3 ▸ nml, by simp only [rv, c1, c4]⟩, h.ph, c2 ▸ h.ap, co,
        fun j nm => c3 ▸ (h.ok j nm).mono g (TExt.refl _) fun _ _ m _ => m⟩
    · rw [if_neg c, if_neg fun z => c ((names_all nml).1 z), E_ret]; exact k _ _ _ h
  · have l1 : ((Lres Γ P B uY S).adv (s, rv Γ S l (t, (e, (σ, τ)))) (.inr (.inl (.inr a)))).E f =
        (S.adv σ a).E fun z => f (.inr (.inl (.inr z.1)), (s, rv Γ S l (t, (e, (z.2, τ))))) :=
      (on_r (run Γ P) _ _ _ _ _).trans ((padv_l ((vbox B).on S) (oracle uY) _ _ _ _).trans (on_r (vbox B) S _ _ _ _))
    have m : ∀ G, (iadv Γ P B uY S (e, (σ, τ)) (.inr (.inl a))).E G = (S.adv σ a).E fun z => G (.inr (.inl z.1), (e, (z.2, τ))) :=
      fun G => (E_map _ _ _).trans (E_map (fun z : C × S.σ => ((.inl z.1 : C ⊕ HY), (z.2, τ))) (S.adv σ a) _)
    refine leL l1 ?_; simp only [sStep, simRun, inR, inL, call]
    rw [E_run_map, E_ask, m]
    refine E_mono _ fun z => ?_
    simp only [inR, E_ret]
    exact k _ _ _ (h.grow nml (w' := (z.2, τ)) Grow.refl rfl (TExt.refl _) (fun _ => rfl) h.ap)
  · have l1 : ((Lres Γ P B uY S).adv (s, rv Γ S l (t, (e, (σ, τ)))) (.inr (.inr x))).E f =
        (lazy uY τ x).E fun z => f (.inr (.inr z.1), (s, rv Γ S l (t, (e, (σ, z.2))))) :=
      (on_r (run Γ P) _ _ _ _ _).trans (padv_r ((vbox B).on S) (oracle uY) _ _ _ _)
    refine leL l1 ?_; simp only [sStep, simRun]
    rw [E_run_map, E_hashI]
    exact E_mono_supp fun r hr => k _ _ _ (h.grow nml (w' := (σ, r.2)) Grow.refl rfl (lazy_ext hr).2 (fun _ => rfl) h.ap)

theorem rel_fall {ok : List Pt → Prop} {c : List Pt} {i : Pt} {s s'} (h : Rel Γ (pol ok c) (par B c) S s s') :
    Rel Γ (pol ok (i :: c)) (par B (i :: c)) S s s' := by
  refine ⟨h.low, h.ph, h.ap, ⟨fun x m => ?_, fun nm m V e => ?_, h.core.vals, h.core.allowed, h.core.one⟩, fun j nm => ?_⟩
  · obtain ⟨a, p, m, vs, w, r⟩ := h.core.entry x m; exact ⟨a, p, m, vs, ⟨ctx_fall w.1, w.2⟩, r⟩
  · obtain ⟨a, p, W, h1, h2, h3, h4, h5⟩ := h.core.bound nm m V e
    exact ⟨a, p, W, h1, h2, h3, fun o j hj n => h4 o j hj (mem_tail n), h5⟩
  · have k := h.ok j nm
    generalize s'.1.1 j nm = y at k ⊢
    cases y with
    | idle => exact k
    | done => trivial
    | wait p m vs r => obtain ⟨⟨a, h1, w⟩, h4⟩ := k; exact ⟨⟨a, h1, ctx_fall w.1, w.2⟩, h4⟩

/-- **Over verified sums the parties need no echo**: every program realizes its ideal execution under adaptive corruptions, with no error. -/
theorem noEcho_adaptive (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (hB : BoxPar.Reads B) (uY : List HY)
    (S : Src Pt Pb X A C) :
    Realizes 0 (schemeA Γ ok uY (vboxA fit B S)) (simA Γ ok B A C) (idealA Γ ok fit B.x0 uY S) :=
  lift Γ ok fit B uY S (fun c => Rel Γ (pol ok c) (par B c) S)
    (fun _ => ⟨⟨[], rfl, rfl⟩, fun _ => rfl, fun _ => rfl, ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl,
      fun _ _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩, fun _ _ _ _ h => nomatch h⟩)
    (fun c s s' q h f f' k _ => rel_hon (P := pol ok c) (B := par B c) (uY := uY) s s' q h f f' k)
    (fun c s s' q h f f' k n => rel_adv (P := pol ok c) (B := par B c) (uY := uY) rfl hB s s' q h f f' k n)
    (fun _ _ _ _ h => rel_fall h) fun _ _ _ i h => h.ph i

/-- An MPC layer for verified sums with adaptive corruptions (δ) and the static scheme reduction (ε) bound forgery with no echo. -/
theorem noEcho_cma (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (hB : BoxPar.Reads B) (uY : List HY)
    {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O ⊕ Pt) (BB Pb O ⊕ Unit) A' C'} {σ} (h : Realizes δ R σ (vboxA fit B S))
    (F : Alg K Pb In Out HX HY) {τ} (h' : Realizes ε (ideal Γ (pol ok []) B.x0 uY S) τ (F.res (pol ok []) Γ.once uY))
    (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forgeA ok Γ.once vf (schemeA Γ ok uY R) T ≤ cma F vf uY (Ev.toCma (τ.absorb (toStill Γ ok fit
      ((((σ.left HX HY).right _ _).comp (simA Γ ok B A C)).absorb T)))) + (δ + ε) := by
  have h0 := (h.parL (oracle uY)).serial (runA Γ ok) (noEcho_adaptive Γ ok fit B hB uY S)
  rw [Rat.add_zero] at h0
  have h1 := forgeA_mono ok Γ.once vf h0 T
  rw [forgeA_absorb] at h1
  exact ar3 h1 (forgeA_still Γ ok fit B.x0 uY S vf _) (Ev.realizes_cma _ _ vf F uY h' _)

end Frm.Ad.W
