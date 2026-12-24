import Frm.SumBase
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {x0 : X}

theorem pubsP_of {c : Cache Pb X} {t : Nat → Option Pb} (h : ∀ g p, t g = some p → (c g).map (·.1) = some p) :
    ∀ {G}, (∀ g ∈ G, (t g).isSome) → ∃ p, pubsP t G = some p ∧ pubs c G = some p
  | [], _ => ⟨[], rfl, rfl⟩
  | g :: l, hs => by
    obtain ⟨p, a, b⟩ := pubsP_of h (G := l) fun x hx => hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (hs g (List.mem_cons_self ..))
    have := h g q e
    cases x : c g with
    | none => rw [x] at this; cases this
    | some y => rw [x] at this; cases this; exact ⟨_, by simp only [pubsP, e, a]; rfl, by simp only [pubs, x, b]; rfl⟩
theorem pubsP_mono {t t' : Nat → Option Pb} (h : ∀ g p, t g = some p → t' g = some p) : ∀ {G p}, pubsP t G = some p → pubsP t' G = some p
  | [], _, e => e
  | g :: l, p, e => by
    simp only [pubsP] at e ⊢
    cases x : t g with
    | none => rw [x] at e; cases e
    | some y =>
      rw [x] at e; rw [h _ _ x]
      cases z : pubsP t l with
      | none => rw [z] at e; cases e
      | some q => rw [z] at e; rw [pubsP_mono h z]; exact e

def LineOk (Γ : Prg Pt Pb In Sl X O HX HY) (x0 : X) (τ : Table HX HY) (t : FSt Pt Pb In Sl X O) (e : ESt Pt Pb In Sl X O) (a : Sl) :
    Option (Line In X O) → Prop
  | none => e.ph (a, none) = none
  | some l => ∃ p, pubsP t.c (Γ.G a) = some p ∧ pubs e.c (Γ.G a) = some p ∧ det τ (Γ.next a p l.m (vals l.cl)) = some l.cur ∧
      e.ph (a, none) ≠ none ∧ (l.ok = true → match t.tv a with
        | none => e.ph (a, none) = some (l.m, vals l.cl)
        | some v => e.ph (a, none) = some (l.m, vals l.cl ++ [v]) ∧ ∃ φ, l.cur = some φ ∧ v = φ (e.c.val x0))
structure FInv (Γ : Prg Pt Pb In Sl X O HX HY) (x0 : X) (τ : Table HX HY) (u : TSt Pt Pb In Sl X O) (t : FSt Pt Pb In Sl X O)
    (e : ESt Pt Pb In Sl X O) : Prop where
  c : u.e.c = e.c
  appr : u.e.appr = e.appr
  held : u.e.held = e.held
  ln : t.ln = u.ln
  pb : ∀ g p, t.c g = some p → (e.c g).map (·.1) = some p
  seen : ∀ x ∈ e.held, (t.c x.2).isSome
  line : ∀ a, LineOk Γ x0 τ t e a (u.ln a)
theorem LineOk.mono (hL : Local Γ) {τ τ' : Table HX HY} {t t' : FSt Pt Pb In Sl X O} {e e' : ESt Pt Pb In Sl X O} {a : Sl}
    (x : TExt τ τ') (c : CExt e.c e'.c) (hc : ∀ g p, t.c g = some p → t'.c g = some p) (tv : t'.tv a = t.tv a)
    (ph : e'.ph (a, none) = e.ph (a, none)) : ∀ {o}, LineOk Γ x0 τ t e a o → LineOk Γ x0 τ' t' e' a o
  | none, h => ph.trans h
  | some l, ⟨p, h1, h2, h3, h4, h5⟩ => ⟨p, pubsP_mono hc h1, Run.pubs_mono c h2, Run.det_mono x h3, ph ▸ h4, fun o => by
      have := h5 o; rw [tv, ph]
      cases y : t.tv a with
      | none => rw [y] at this; exact this
      | some v =>
        rw [y] at this; obtain ⟨a1, φ, a2, a3⟩ := this
        exact ⟨a1, φ, a2, a3.trans (rd_ext c x0 h2 (hL _ _ _ _ _ (det_yields (a2 ▸ h3)))).symm⟩⟩
theorem LineOk.mono' {τ : Table HX HY} {t t' : FSt Pt Pb In Sl X O} {e e' : ESt Pt Pb In Sl X O} {a : Sl}
    (tv : t'.tv a = t.tv a) (ph : e'.ph (a, none) = e.ph (a, none)) (c : e'.c = e.c := by rfl) (hc : t'.c = t.c := by rfl) :
    ∀ {o}, LineOk Γ x0 τ t e a o → LineOk Γ x0 τ t' e' a o
  | none, h => ph.trans h
  | some l, h => by unfold LineOk at h ⊢; rw [tv, ph, c, hc]; exact h
theorem map_ext {c c' : Cache Pb X} (x : CExt c c') {g p} (h : (c g).map (·.1) = some p) : (c' g).map (·.1) = some p := by
  cases y : c g with
  | none => rw [y] at h; cases h
  | some z => rw [x _ _ y, ← h, y]

variable (S : Src Pt Pb X A C) (uY : List HY)
noncomputable def idl (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) :
    Step (ESt Pt Pb In Sl X O × (S.σ × Table HX HY)) (IA Pt In Sl HX A) (IC Pt Pb In O HY C) := (ideal Γ P x0 uY S).adv
noncomputable def exN (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) : ESt Pt Pb In Sl X O → EA Pt In Sl →
    Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) (EC Pt Pb In O × ESt Pt Pb In Sl X O) := (exec Γ P x0).net
theorem idl_net (e : ESt Pt Pb In Sl X O) (z) (q : EA Pt In Sl) (G) : (idl S uY Γ P x0 (e, z) (.inl q)).E G =
    ((exN Γ P x0 e q).run (low S uY) z).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem idl_hash (Q : Prog HX HY α) (e : ESt Pt Pb In Sl X O) (s τ) (G) :
    ((inR (inR Q)).run (idl S uY Γ P x0) (e, (s, τ))).E G = (Q.run (lazy uY) τ).E fun r => G (r.1, (e, (s, r.2))) :=
  (E_inR (st := idl S uY Γ P x0) (s1 := lowA S uY) (fun z => (e, z)) (fun _ _ _ => E_map _ _ _) _ (s, τ) G).trans
    (E_inR (st := lowA S uY) (fun τ => (s, τ)) (fun _ _ _ => E_map _ _ _) Q τ _)
theorem truth_ok (h1 : Γ.once = true) {τ u t e} (h : FInv Γ x0 τ u t e) {a l φ} (hl : u.ln a = some l) (hφ : l.cur = some φ) (s : S.σ) :
    ∃ y t' e', (l.ok = true → y = φ (e.c.val x0) ∧ t'.tv a = some y) ∧ FInv Γ x0 τ u t' e' ∧ e'.c = e.c ∧ t'.c = t.c ∧ ∀ G,
      ((if l.ok then truth t a l.m else .ret (Γ.o0, t)).run (idl S uY Γ P x0) (e, (s, τ))).E G = G ((y, t'), (e', (s, τ))) := by
  have hn : Γ.name a l.m = (a, none) := by simp [Prg.name, h1]
  have L := h.line a; rw [hl] at L; obtain ⟨p, a1, a2, a3, a4, a5⟩ := L
  by_cases o : l.ok = true
  · have a5 := a5 o
    rw [if_pos o]
    cases y : t.tv a with
    | some v =>
      rw [y] at a5; obtain ⟨_, ψ, b2, b3⟩ := a5
      obtain rfl : ψ = φ := Option.some.inj (b2.symm.trans hφ)
      exact ⟨v, t, e, fun _ => ⟨b3, y⟩, h, rfl, rfl, fun G => by simp only [truth, y, E_ret]⟩
    | none =>
      rw [y] at a5; dsimp only at a5
      refine ⟨φ (e.c.val x0), { t with tv := put t.tv a (some (φ (e.c.val x0))) },
        { e with ph := put e.ph (a, none) (some (l.m, vals l.cl ++ [φ (e.c.val x0)])) }, fun _ => ⟨rfl, put_self _ _ _⟩,
        ⟨h.c, h.appr, h.held, h.ln, h.pb, h.seen, fun b => ?_⟩, rfl, rfl, fun G => ?_⟩
      · by_cases c : b = a
        · subst c; rw [hl]
          exact ⟨p, a1, a2, a3, by simp [put_self], fun _ => by simp only [put_self]; exact ⟨trivial, φ, hφ, rfl⟩⟩
        · exact LineOk.mono' (t := t) (e := e) (by exact put_ne _ _ c) (by exact put_ne _ _ fun z => c (Prod.mk.inj z).1) (by rfl) (by rfl) (h.line b)
      · simp only [truth, y, E_ask, idl_net, exN, exec, hn, a5, a2, E_run_map, E_lowR]
        rw [Run.E_det (hφ ▸ a3)]; simp only [E_ret]
  · exact ⟨Γ.o0, t, e, fun z => absurd z o, h, rfl, rfl, fun G => by rw [if_neg o, E_ret]⟩

end Frm.Sum
