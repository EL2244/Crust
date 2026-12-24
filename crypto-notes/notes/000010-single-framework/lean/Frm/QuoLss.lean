import Frm.LssInst
import Frm.LateCor
namespace Frm.Quo
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
open Frm.Late (QN qbox Arrives)
variable {Pt R K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O]

/-- A list of opening shares of the parties in V for the request r, delivered to party i. -/
abbrev QD (Pt R L X O : Type) := Pt × Req Pt L X O × List Pt × (Pt → R → O)
def Tests (S : Par Pt R K) (quo : List Pt → List Pt → Prop) (i : Pt) (r : Req Pt L X O) (V : List Pt) (e : Pt → R → O) : Prop :=
  i ∈ V ∧ V ⊆ r.W ∧ quo r.W V ∧ ∃ v, S.Code (S.com i) V e v
noncomputable def take (Pb : Type) (S : Par Pt R K) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (s : Pt → St Pt R Pb L X O) :
    QD Pt R L X O → Prog (Lss.LH Pt R L X O) (LB Pb R X) (Bool × (Pt → St Pt R Pb L X O))
  | (i, r, V, e) => if B.cor i = false ∧ (r, e i) ∈ (s i).own ∧ Tests S quo i r V e then
      (inR (checkEach (fun j => (r, e j)) (V.filter (· ≠ i)))).map fun b =>
        (b, if b then put s i { s i with got := (r, S.value (S.com i) V e) :: (s i).got } else s)
    else .ret (false, s)
noncomputable def parties (S : Par Pt R K) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) :
    Proto (BH Pt L X O) (BB Pb O) (QD Pt R L X O) Bool (Lss.LH Pt R L X O) (LB Pb R X) :=
  ⟨Pt → St Pt R Pb L X O, fun _ => {}, paH S B, take Pb S B quo⟩
abbrev QA (Pt R L X O A : Type) := QD Pt R L X O ⊕ (A ⊕ Unit)
/-- **The MPC layer** on a source of shares Y. A party accepts a list from any quorum that holds its own opening share. -/
noncomputable def engine (S : Par Pt R K) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (Y : Src Pt Pb (R → X) A C) :
    Res (BH Pt L X O) (BB Pb O) (QA Pt R L X O A) (Lss.EC Pt R L X O C) := (parties S B quo).on (Y.par (tags B.cor (Msg Pt R L X O)))
def qLog : Prog (QN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) (List (Pt × Req Pt L X O × O)) :=
  .ask (.inl .log) fun a => match a with | .inl (.log l) => .ret l | _ => Prog.fail
noncomputable def step (S : Par Pt R K) (cor : Pt → Bool) (quo : List Pt → List Pt → Prop) (A C : Type) (v : Vis X) :
    QA Pt R L X O (DN Pt X ⊕ A) → Prog (QN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) (Lss.EC Pt R L X O (Option (R → X) ⊕ C) × Vis X)
  | .inl (i, r, V, e) => qLog.bind fun T =>
      if (cor i = false ∧ (i, r, e i) ∈ T.map (S.entry v) ∧ Tests S quo i r V e) ∧
          ∀ j ∈ V.filter (· ≠ i), cor j = true ∨ (j, r, e j) ∈ T.map (S.entry v) then
        .ask (.inl (.allow i r V)) fun _ => .ret (.inl true, v)
      else .ret (.inl false, v)
  | .inr (.inl (.inl (.set g c ρ))) =>
      if v (g, c) = none then .ret (.inr (.inl (.inl none)), put v (g, c) (some ρ)) else Prog.fail
  | .inr (.inl (.inl (.peek g j))) => if cor j then
      .ret (.inr (.inl (.inl (some fun k => if k ∈ S.rows j then S.row (S.com j) 0 (v.at K (g, S.com j)) k else 0))),
        v.fix K (g, S.com j))
      else .ret (.inr (.inl (.inl none)), v)
  | .inr (.inl (.inr a)) => (inR (call a)).map fun c => (.inr (.inl (.inr c)), v)
  | .inr (.inr _) => qLog.map fun T => (.inr (.inr (T.map (S.entry v))), v)
noncomputable def sim (S : Par Pt R K) (cor : Pt → Bool) (quo : List Pt → List Pt → Prop) (A C : Type) :
    Simu (QA Pt R L X O (DN Pt X ⊕ A)) (Lss.EC Pt R L X O (Option (R → X) ⊕ C)) (QN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) :=
  ⟨Vis X, fun _ => none, step S cor quo A C⟩
/-- Each quorum lies in one committee, and rows of its honest parties determine the secret. -/
def Enough (S : Par Pt R K) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) : Prop :=
  S.Quorum B.cor fun V => ∃ W, B.Q W ∧ quo W V

variable {S : Par Pt R K} {B : BoxPar Pt X O} {quo : List Pt → List Pt → Prop} (st : SS σ Pt Pb X) (ad : Step σ A C)
theorem passes (hQ : Enough S B quo) {ps c v T sv} {b : BSt Pt Pb L X O} (h : Inv S B ps c v T sv b) {i r V e}
    (hi : (i, r, e i) ∈ T) (ht : Tests S quo i r V e) (hj : ∀ j ∈ V.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T) :
    Arrives B.cor quo b i r V ∧ S.value (S.com i) V e = r.fn (c.val B.x0) := by
  have all : ∀ j ∈ V, B.cor j = false → (j, r, e j) ∈ T := fun j m hc => by
    by_cases e' : j = i
    · subst e'; exact hi
    · exact (hj j (List.mem_filter.2 ⟨m, by simpa using e'⟩)).resolve_left (by simp [hc])
  refine ⟨⟨⟨_, (h.of_tag hi).1⟩, ht.1, ht.2.1, ht.2.2.1, fun j m hc => ⟨_, (h.of_tag (all j m hc)).1⟩⟩, ?_⟩
  obtain ⟨hr, -, hq, _, _⟩ := h.log _ (h.of_tag hi).1
  simp only at hr hq
  obtain ⟨k, hk, Bs, a, hB, ha⟩ := hQ V ⟨_, hq, ht.2.2.1⟩
  have hf := ht.2.2.2
  rw [hk i ht.1] at hf ⊢
  refine value_true hr (fun x hx => ⟨(hB x hx).1, (hB x hx).2.2⟩) ha (ρ := fun g => v.at K (g, k)) (fun x hx => ?_) hf
  obtain ⟨a1, a2⟩ := h.of_tag (all x.1 (hB x hx).1 (hB x hx).2.1)
  rw [a2, Par.ent, if_pos (hB x hx).2.2, h.core.row hr (h.log _ a1).2.2.2.1 (hB x hx).2.2, hk x.1 (hB x hx).1]

noncomputable def qN (Pb : Type) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) :
    BSt Pt Pb L X O → QN Pt L X O → SP Pt Pb X (BD Pt L X O × BSt Pt Pb L X O) := (qbox B quo).net
theorem qN_allow (b : BSt Pt Pb L X O) (i r V) : qN Pb B quo b (.allow i r V) = if Arrives B.cor quo b i r V then
    .ret (.bit true, { b with allowed := (i, r) :: b.allowed }) else .ret (.bit false, b) := rfl
theorem E_qLog (b : BSt Pt Pb L X O) (s : σ) (G) :
    ((qLog (A := A) (C := C)).run (onAdv (qN Pb B quo) st ad) (b, s)).E G = G (b.log, (b, s)) := by
  simp only [qLog, Prog.run, onAdv, wrap, qN, qbox, E_bind, E_map, E_pure]
theorem q_adv (hS : S.Hides B.cor) (hQ : Enough S B quo) (s : Lss.RS Pt R Pb L X O σ) (s' : Lss.IS Pt Pb L X O σ)
    (q : QA Pt R L X O (DN Pt X ⊕ A)) (h : Lss.Rel S B s s') (f : Lss.EC Pt R L X O (Option (R → X) ⊕ C) × Lss.RS Pt R Pb L X O σ → Rat)
    (f' : Lss.EC Pt R L X O (Option (R → X) ⊕ C) × Lss.IS Pt Pb L X O σ → Rat)
    (hf : ∀ a t t', Lss.Rel S B t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (onAdv (take Pb S B quo) (both (wrap (dlH S B.cor B.x0) st) (tgH B.cor)) (both (onAdv (dlN Pb S B.cor B.x0) st ad) tgA) s q).E f ≤
      (wrap (step S B.cor quo A C) (onAdv (qN Pb B quo) st ad) s' q).E f' := by
  obtain ⟨ps, ⟨⟨c, v⟩, t⟩, T⟩ := s
  obtain ⟨sv, b, t'⟩ := s'
  obtain ⟨e, h⟩ := h
  simp only at e h
  subst e
  rcases q with ⟨i, r, V, e⟩ | ((⟨g, k, u⟩ | ⟨g, j⟩) | a) | _
  · simp only [onAdv, wrap, take, step, E_map, E_run_bind, E_qLog, h.own, ← h.tags]
    by_cases h1 : B.cor i = false ∧ (i, r, e i) ∈ T ∧ Tests S quo i r V e
    · simp only [eq_true h1, true_and, if_true, E_run_map, E_bothR, E_checkEach]
      by_cases h2 : ∀ j ∈ V.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T
      · obtain ⟨p1, p2⟩ := passes hQ h h1.2.1 h1.2.2 h2
        simp only [eq_true h2, decide_true, if_true, Prog.run, onAdv, wrap, qN_allow, if_pos p1, E_bind, E_map, E_pure, p2]
        exact hf _ _ _ ⟨rfl, h.take p1.1⟩
      · simp only [eq_false h2, decide_false, Bool.false_eq_true, if_false, Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
    · simp only [eq_false h1, false_and, if_false, Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
  · simp only [onAdv, both, wrap, step, dlN_set, E_map]
    by_cases hv : v (g, k) = none
    · simp only [hv, h.core.unset _ hv, if_true, Prog.run, E_pure]
      exact hf _ _ _ ⟨rfl, h.set (k := (g, k)) u hv⟩
    · simp only [hv, if_false, E_run_fail]
      exact E_nonneg _ fun _ => h0 _
  · simp only [onAdv, both, wrap, step, dlN_peek, E_map]
    by_cases hj : B.cor j = true
    · simp only [hj, if_true, Prog.run, E_pure, hS.peek hj, h.core.link]
      exact hf _ _ _ ⟨rfl, h.fix _⟩
    · simp only [hj, if_false, Bool.false_eq_true, Prog.run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_onAdvR, call, Prog.run, E_bind, E_pure]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun _ => hf _ _ _ ⟨rfl, h⟩
  · simp only [wrap, step, E_map, E_run_map, E_qLog, ← h.tags]
    simp only [onAdv, both, tgA, E_map, E_pure]
    exact hf _ _ _ ⟨rfl, h⟩

/-- **Openings from a quorum of opening shares realize F_open with quorum delivery**, on any source, for linear maps into any module. -/
theorem quorum_lss (S : Par Pt R K) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (hS : S.Hides B.cor) (hQ : Enough S B quo)
    (hL : Linear K B) (Z : Src Pt Pb X A C) :
    Realizes 0 (engine (L := L) S B quo ((deal S B.cor B.x0).on Z)) (sim S B.cor quo A C) ((qbox B quo).on Z) :=
  Le.of_sim (Lss.Rel (σ := Z.σ) S B) (fun f f' hf _ => sim_init Z.init f f' hf)
    (fun s s' q h f f' hf _ => sim_hon Z.hon hL s s' q h f f' hf)
    fun s s' q h f f' hf h0 => by
      have e1 : (engine (L := L) S B quo ((deal S B.cor B.x0).on Z)).adv = onAdv (take Pb S B quo)
          (both (wrap (dlH S B.cor B.x0) Z.hon) (tgH B.cor)) (both (onAdv (dlN Pb S B.cor B.x0) Z.hon Z.adv) tgA) := by
        refine (on_adv _ _).trans ?_
        rw [par_hon, par_adv, on_adv]; rfl
      have e2 := on_adv (qbox (L := L) (Pb := Pb) B quo) Z
      show ((engine S B quo ((deal S B.cor B.x0).on Z)).adv s q).E f ≤ (wrap (step S B.cor quo A C) ((qbox B quo).on Z).adv s' q).E f'
      rw [e1, e2]
      exact q_adv Z.hon Z.adv hS hQ s s' q h f f' hf h0
/-- The same on any source of shares that realizes the dealt source. -/
theorem quorum_lss_of {δ : Rat} {A' C' : Type} (S : Par Pt R K) (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop)
    (hS : S.Hides B.cor) (hQ : Enough S B quo) (hL : Linear K B) {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X) A' C'} {τ}
    (h : Realizes δ Y τ ((deal S B.cor B.x0).on Z)) :
    Realizes δ (engine (L := L) S B quo Y) (((τ.left _ _).right _ _).comp (sim S B.cor quo A C)) ((qbox B quo).on Z) :=
  Le.mono (Realizes.serial (parties S B quo) (h.parL _) (quorum_lss S B quo hS hQ hL Z)) (le_of_eq' (Rat.add_zero δ))

/-- V lists at least T distinct members of W. -/
def atLeast (T : Nat) (W V : List Pt) : Prop := V.Nodup ∧ V ⊆ W ∧ T ≤ V.length
theorem honest_len {cor : Pt → Bool} {H V : List Pt} {f : Nat} (hn : V.Nodup) (hs : V ⊆ H) (hf : (H.filter cor).length ≤ f) :
    V.length ≤ (V.filter fun j => !cor j).length + f := by
  have a := Comp.Late.len_split V cor
  have b := Comp.Late.len_le (m := H.filter cor) (hn.filter cor) fun j hj =>
    List.mem_filter.2 ⟨hs (List.mem_filter.1 hj).1, (List.mem_filter.1 hj).2⟩
  omega

end Frm.Quo
