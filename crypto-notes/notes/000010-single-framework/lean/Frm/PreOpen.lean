import Frm.PreStep
namespace Frm.Pre
open Skel Skel.Prog Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out HX HY : Type} {uY : List HY}
  {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {P : Pol Pt} {d n : Nat} {x0 : X}
  {sim : Nat → List Pb → In → Out → Prog HX HY (List O)}
  {e : ESt Pt Pb In Nat X O} {s : PSt Pt Pp X} {τ : Table HX HY} {t : MSt Pt Pb In O} {u : GSt Pt Pp In X HX HY}

theorem name_eq (hs : Shape Γ d) (g m) : Γ.name g m = (g, none) := by unfold Prg.name; rw [hs.once]; rfl
theorem pubs_eq (hs : Shape Γ d) {c : Cache Pb X} {g a b} (h0 : c 0 = some a) (h1 : c (g + 1) = some b) :
    pubs c (Γ.G g) = some [a.1, b.1] := by rw [hs.groups]; simp [pubs, h0, h1]
theorem ne_pair {g g' : Nat} (c : g' ≠ g) : ((g', none) : Nat × Option In) ≠ (g, none) := fun z => c (Prod.mk.inj z).1

theorem Inv.phase (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) (g : Nat) (m : In) (vs : List O) (q : Option (List O)) (U : List Nat)
    (hU : ∀ b, b ≠ g → b ∉ u.used → b ∉ U) (h1 : P.Signed true e.appr m ∧ (e.c 0).isSome ∧ (e.c (g + 1)).isSome)
    (h2 : q = none → g ∉ U ∧ vs = []) (h3 : ∀ l, q = some l → ∃ w, s.slot g = some w ∧
      ev τ (trace Γ g [F.pub s.k, mk w.1 w.2.1] m (two s.k w.2.2) (d - vs.length) vs) = some l) :
    Inv Γ F mk P d n ({ e with ph := put e.ph (g, none) (some (m, vs)) }, (s, τ))
      ({ t with ph := put t.ph g (some (m, vs)), tr := put t.tr g q }, { u with used := U }) :=
  { h with
    ph := fun b => by
      by_cases c : b = g
      · subst c; simp only [put_self]
      · simp only [put_ne _ _ c, put_ne _ _ (ne_pair c)]; exact h.ph b
    run := fun b m' vs' a => by
      by_cases c : b = g
      · subst c; simp only [put_self] at a; cases a; exact h1
      · simp only [put_ne _ _ (ne_pair c)] at a; exact h.run b m' vs' a
    fresh := fun b a => by
      by_cases c : b = g
      · subst c; simp only [put_self] at a ⊢; exact ⟨(h2 a).1, fun _ _ z => by cases z; exact (h2 a).2⟩
      · simp only [put_ne _ _ c, put_ne _ _ (ne_pair c)] at a ⊢; exact ⟨hU b c (h.fresh b a).1, (h.fresh b a).2⟩
    tr := fun b l a => by
      by_cases c : b = g
      · subst c; simp only [put_self] at a ⊢; obtain ⟨w, x, y⟩ := h3 l a; exact ⟨m, vs, w, rfl, x, y⟩
      · simp only [put_ne _ _ c, put_ne _ _ (ne_pair c)] at a ⊢; exact h.tr b l a }
theorem put_same {α β : Type} (f : α → β) (a) {b} (h : f a = b) : put f a b = f := funext fun z => by
  unfold put; split
  · next c => rw [c, h]
  · rfl

theorem bind_step (hs : Shape Γ d) (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) (g m) (f : _ → Rat) (f' : _ → Rat) (c : Rat)
    (hf : ∀ a l r, Inv Γ F mk P d n l r → r.2.used = u.used → f (a, l) ≤ f' (a, r) + c) :
    (lAdv Γ F mk P x0 n uY (e, (s, τ)) (.inl (.bind g m))).E f ≤ (rAdv Γ F mk P n uY sim (t, u) (.inl (.bind g m))).E f' + c := by
  have k' : u.k = s.k := h.k
  have hh : t.held = e.held := h.held
  have ha : u.appr = e.appr := h.appr
  have hp : t.ph g = e.ph (g, none) := h.ph g
  have w : t.ws g = (s.slot g).map fun z => (z.1, mk z.1 z.2.1) := h.ws g
  rw [l_net, r_net, simE, E_getPub, E_getAppr, k', ha, hh, hp]
  have key : e.Ready Γ P g m ↔ (∃ w W, t.ws g = some w ∧ Γ.W g [F.pub s.k, w.2] = some W) ∧ P.Signed true e.appr m ∧
      ∃ i, P.cor i = false ∧ (i, 0) ∈ e.held ∧ (i, g + 1) ∈ e.held := by
    unfold ESt.Ready; rw [hs.once]
    constructor
    · rintro ⟨p, W, a, b, c, i, x, y⟩
      rw [hs.groups] at y
      obtain ⟨z, z1, z2, z3⟩ := h.both (h.hc i 0 (y 0 (by simp))) (h.hc i (g + 1) (y _ (by simp)))
      rw [pubs_eq hs z2 z3] at a; cases a
      exact ⟨⟨_, W, by rw [w, z1]; rfl, b⟩, c, i, x, y 0 (by simp), y _ (by simp)⟩
    · rintro ⟨⟨v, W, a, b⟩, c, i, x, y0, y1⟩
      obtain ⟨z, z1, z2, z3⟩ := h.both (h.hc i 0 y0) (h.hc i (g + 1) y1)
      rw [w, z1] at a; cases a
      refine ⟨_, W, pubs_eq hs z2 z3, b, c, i, x, fun g' a => ?_⟩
      rw [hs.groups] at a; simp only [List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl <;> assumption
  have hn : (exec Γ P x0).net e (.bind g m) = if e.ph (g, none) = none ∧ e.Ready Γ P g m then
      .ret (.bit true, { e with ph := put e.ph (g, none) (some (m, [])) }) else .ret (.bit false, e) := by
    rw [← name_eq hs g m]; rfl
  rw [hn]
  by_cases c1 : e.ph (g, none) = none ∧ e.Ready Γ P g m
  · rw [if_pos c1, if_pos ⟨c1.1, key.1 c1.2⟩, E_ret, E_ret]
    obtain ⟨-, sg, i, -, y0, y1⟩ := key.1 c1.2
    have tr0 : t.tr g = none := by
      cases z : t.tr g with
      | none => rfl
      | some l => obtain ⟨_, _, _, a, -⟩ := h.tr g l z; have : e.ph (g, none) = _ := a; rw [c1.1] at this; cases this
    have := h.phase g m [] none u.used (fun _ _ => id) ⟨sg, h.hc i 0 y0, h.hc i _ y1⟩ (fun _ => ⟨(h.fresh g tr0).1, rfl⟩)
      fun _ z => by cases z
    rw [put_same t.tr g tr0, hh] at this
    exact hf _ _ _ this rfl
  · rw [if_neg c1, if_neg fun z => c1 ⟨z.1, key.2 z.2⟩, E_ret, E_ret]; exact hf _ _ _ h rfl

noncomputable def ans (x0 : X) (e : ESt Pt Pb In Nat X O) (g : Nat) (m : In) (vs : List O) :
    Option ((Nat → X) → O) → EC Pt Pb In O × ESt Pt Pb In Nat X O
  | some φ => (.val (some (φ (e.c.val x0))), { e with ph := put e.ph (g, none) (some (m, vs ++ [φ (e.c.val x0)])) })
  | none => (.val none, e)
theorem E_opn (hs : Shape Γ d) {g m' m vs p} (he : e.ph (g, none) = some (m, vs)) (hp : pubs e.c (Γ.G g) = some p) (f) :
    (lAdv Γ F mk P x0 n uY (e, (s, τ)) (.inl (.opn g m'))).E f = ((Γ.next g p m vs).prog.run (lazy uY) τ).E fun r =>
      f (.inl (ans x0 e g m vs r.1).1, ((ans x0 e g m vs r.1).2, (s, r.2))) := by
  have hn : (exec Γ P x0).net e (.opn g m') = (inR (Γ.next g p m vs).prog).map (ans x0 e g m vs) := by
    show (match e.ph (Γ.name g m'), pubs e.c (Γ.G g) with | some (m', vs), some p => _ | _, _ => _) = _
    rw [name_eq hs, he, hp]
    exact congrArg (Prog.map · _) (funext fun o => by cases o <;> rfl)
  rw [l_net, hn]
  exact (E_run_map _ _ _ _ _).trans (E_hash _ _ _ _)

theorem replay_step (hs : Shape Γ d) (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) {g m vs w l} (he : e.ph (g, none) = some (m, vs))
    (hw : s.slot g = some w) (U : List Nat) (hU : ∀ b, b ≠ g → b ∉ u.used → b ∉ U)
    (hl : ev τ (trace Γ g [F.pub s.k, mk w.1 w.2.1] m (two s.k w.2.2) (d - vs.length) vs) = some l) :
    ∃ o, ev τ (Γ.next g [F.pub s.k, mk w.1 w.2.1] m vs) = some o ∧ (ans x0 e g m vs o).1 = (replay t g m vs l).1 ∧
      Inv Γ F mk P d n ((ans x0 e g m vs o).2, (s, τ)) ((replay t g m vs l).2, { u with used := U }) := by
  have r := h.run g m vs he
  obtain ⟨z, z1, z2, z3⟩ := h.both r.2.1 r.2.2
  rw [hw] at z1; cases z1
  rcases ev_step hs hl with ⟨a, b⟩ | ⟨φ, a, b, c⟩
  · refine ⟨_, a, by simp only [ans, replay, b], ?_⟩
    have := h.phase g m vs (some l) U hU r (fun z => by cases z) fun _ z => by cases z; exact ⟨w, hw, hl⟩
    rw [put_same e.ph _ he, put_same t.ph g ((h.ph g).trans he)] at this
    simp only [ans, replay, b]; exact this
  · have v : φ (e.c.val x0) = φ (two s.k w.2.2) := ev_all (hs.reads _ _ _ _) a φ rfl _ _ fun g' hg => by
      rw [hs.groups] at hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp only [Cache.val, z2]; rfl
      · simp only [Cache.val, z3]; rfl
    refine ⟨_, a, by simp only [ans, replay, b, v], ?_⟩
    simp only [ans, replay, b, v]
    exact h.phase g m _ (some l) U hU r (fun z => by cases z) fun _ z => by cases z; exact ⟨w, hw, c⟩

end Frm.Pre
