import Frm.AdWStatic
namespace Frm.Ad.W
open Skel.Prog Skel.Dist Comp Classical
open Frm.Run
variable {Pt Pb In Sl L X O HX HY A C A' C' : Type} {δ : Rat}

/-- A sum is revealed after the requests of all honest members, an opening after the request of one. -/
def Shown (sum : L → Bool) (cor : Pt → Bool) (l : List (Pt × Req Pt L X O × O)) (r : Req Pt L X O) : Prop :=
  if sum r.lab then All cor l r else ∃ j ∈ r.W, cor j = false ∧ ∃ v, (j, r, v) ∈ l
/-- **Verified sums and openings on one source.** The label of a request says which of the two it is. -/
noncomputable def mbox (sum : L → Bool) (B : BoxPar Pt X O) :
    Proto (BH Pt L X O) (BB Pb O) (VN Pt L X O) (VD Pt L X O) (Pt × Nat) (Option (Pb × X)) where
  τ := BSt Pt Pb L X O
  t0 := ⟨fun _ => none, [], []⟩
  hon := (Frm.box B).hon
  net s q := match q with
    | .look r => .ret (.val (if Shown sum B.cor s.log r then some (r.fn (s.c.val B.x0)) else none), s)
    | q => (vbox B).net s q
/-- As simRun, and it opens the ideal execution when a value is revealed. -/
noncomputable def simMix (sum : Lab Sl In → Bool) (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (A C : Type) :
    Simu ((Pt × Act Sl In) ⊕ ((BN Pt (Lab Sl In) X O ⊕ A) ⊕ HX)) (Unit ⊕ ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ HY))
      (IA Pt In Sl HX A) (IC Pt Pb In O HY C) where
  τ := Phases Pt Pb In Sl X O × SBox Pt In Sl X O
  t0 := (fun _ _ => .idle, {})
  step s q := match q with
    | .inr (.inl (.inl (.look r))) =>
      if Shown sum B.cor s.2.log r then (value Γ s.2 r).map fun x => (.inr (.inl (.inl (.val (some x.1)))), (s.1, x.2))
      else .ret (.inr (.inl (.inl (.val none))), s)
    | q => (simRun Γ P B A C).step s q

variable {sum : Lab Sl In → Bool} {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
theorem names_shown {l l' : Lg Pt In Sl X O} (h : Names l l') {cor r} : Shown sum cor l r ↔ Shown sum cor l' r := by
  unfold Shown; simp only [names_all h, names_mem h]
theorem fetch' {e : ESt Pt Pb In Sl X O} {τ t} (σ : S.σ) (hc : B.cor = P.cor) (h1 : Γ.once = true → ∀ a m, sum (a, m, 1) = true)
    (c : Core Γ P B.x0 e τ t) {r} (a : Shown sum B.cor t.log r) :
    ∃ e' t', Grow e e' ∧ e'.c = e.c ∧ e'.appr = e.appr ∧ t'.log = t.log ∧ t'.allowed = t.allowed ∧ Core Γ P B.x0 e' τ t' ∧
      Known Γ B.x0 e' r ∧
      ∀ G, ((value Γ t r).run (iadv Γ P B uY S) (e, (σ, τ))).E G = G ((r.fn (e.c.val B.x0), t'), (e', (σ, τ))) := by
  unfold Shown at a; split at a
  · exact fetch σ hc c a
  · next ns =>
    obtain ⟨j, -, n, v, m⟩ := a
    obtain ⟨a', p, m', vs, ⟨k, st, pr⟩, rd⟩ := c.entry _ m
    refine E_value σ c k (hc ▸ n) st (fun o => ?_) pr rd
    have lab : r.lab = (a', m', vs.length + 1) := st.1
    obtain ⟨V, hp, -⟩ := pr.resolve_left fun z => ns (by rw [lab, z]; exact h1 o _ _)
    obtain ⟨a2, p2, W, nm, pb, w, ec, -⟩ := c.bound _ _ _ hp
    obtain rfl := name_fst nm
    obtain rfl : p2 = p := Option.some.inj (pb.symm.trans k.pb)
    obtain rfl : W = r.W := Option.some.inj (w.symm.trans k.hW)
    exact ec o

/-- **A verified sum first, openings after it**: the parties need no echo if step 1 on a one-time slot is a sum. -/
theorem mix_realizes (sum : Lab Sl In → Bool) (Γ : Prg Pt Pb In Sl X O HX HY) (h1 : Γ.once = true → ∀ a m, sum (a, m, 1) = true)
    (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (uY : List HY) (S : Src Pt Pb X A C) :
    Realizes 0 (scheme Γ P uY ((mbox sum B).on S)) (simMix sum Γ P B A C) (ideal Γ P B.x0 uY S) := by
  refine Le.of_sim (R := scheme Γ P uY ((mbox sum B).on S)) (R' := (simMix sum Γ P B A C).on (ideal Γ P B.x0 uY S)) (Rel Γ P B S)
    (fun f f' h _ => ?_) (fun s s' q h f f' k _ => rel_hon (uY := uY) s s' q h f f' k) fun s s' q h f f' k n => ?_
  · have l : (Lres Γ P B uY S).init.E f = S.init.E fun σ => f (fun _ => {}, ((⟨fun _ => none, [], []⟩, σ), [])) :=
      (on_init (run Γ P) _ _).trans ((ora_init _ uY _).trans (on_init (vbox B) S _))
    have r : (Mres Γ P B uY S).init.E f' = S.init.E fun σ => f' ((fun _ _ => .idle, {}), ({}, (σ, []))) :=
      (E_map _ _ _).trans ((on_init (exec Γ P B.x0) _ _).trans (ora_init S uY _))
    refine le2 l r ?_
    exact E_mono _ fun σ => h _ _ ⟨⟨[], rfl, rfl⟩, fun _ => rfl, fun _ => rfl, ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl,
      fun _ _ h => (nomatch h), fun _ _ _ _ _ h => nomatch h⟩, fun _ _ _ _ h => nomatch h⟩
  have old := rel_adv (uY := uY) hc hB s s' q h f f' k n
  rcases q with x | ((_ | ⟨i, r⟩ | r) | a) | x
  · exact old
  · exact old
  · exact old
  · clear old
    obtain ⟨s, l0⟩ := s
    obtain ⟨⟨ph, t⟩, e, σ, τ⟩ := s'
    obtain ⟨l, nml, rfl⟩ := h.low
    refine le2 ((on_r (run Γ P) _ _ _ _ _).trans ((padv_l ((mbox sum B).on S) (oracle uY) _ _ _ _).trans (on_l (mbox sum B) S _ _ _ _)))
      (E_wrap (simMix sum Γ P B A C).step (iadv Γ P B uY S) (ph, t) (e, (σ, τ)) _ f') ?_
    simp only [simMix, mbox, E_ret]
    by_cases c : Shown sum B.cor t.log r
    · obtain ⟨e', t', g, c1, c2, c3, c4, co, kn, ev⟩ := fetch' (uY := uY) σ hc h1 h.core c
      rw [if_pos c, if_pos ((names_shown nml).2 c), E_run_map, ev]
      exact k _ _ ((ph, t'), (e', (σ, τ))) ⟨⟨l, c3 ▸ nml, by simp only [rv, c1, c4]; rfl⟩, h.ph, c2 ▸ h.ap, co,
        fun j nm => c3 ▸ (h.ok j nm).mono g (TExt.refl _) fun _ _ m _ => m⟩
    · rw [if_neg c, if_neg fun z => c ((names_shown nml).1 z), E_ret]; exact k _ _ _ h
  · exact old
  · exact old
/-- The same on any MPC layer for this resource. -/
theorem mix_engine (sum : Lab Sl In → Bool) (Γ : Prg Pt Pb In Sl X O HX HY) (h1 : Γ.once = true → ∀ a m, sum (a, m, 1) = true)
    (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (uY : List HY) {S : Src Pt Pb X A C}
    {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((mbox sum B).on S)) :
    Realizes δ (scheme Γ P uY R) (((σ.left HX HY).right _ _).comp (simMix sum Γ P B A C)) (ideal Γ P B.x0 uY S) := by
  have := ((h.parL (oracle uY)).serial (run Γ P) (mix_realizes sum Γ h1 P B hc hB uY S))
  rwa [Rat.add_zero] at this

end Frm.Ad.W
