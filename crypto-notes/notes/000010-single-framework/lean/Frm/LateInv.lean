import Frm.RunInv
import Frm.Late
namespace Frm.Late
open Skel Comp Classical
variable {Pt Pb In Sl X O HX HY α σ : Type}

def At (τ : Table HX HY) : HP HX HY α → α → Prop
  | .ret a, b => a = b
  | .ask x k, b => ∃ y, look τ x = some y ∧ At τ (k y) b
theorem At.uniq {τ : Table HX HY} {h : HP HX HY α} {a b : α} (x : At τ h a) (y : At τ h b) : a = b := by
  induction h with
  | ret c => exact x.symm.trans y
  | ask q k ih => obtain ⟨u, e, x⟩ := x; obtain ⟨v, e', y⟩ := y; rw [e] at e'; cases e'; exact ih _ x y
theorem At.mono {τ τ' : Table HX HY} (s : TExt τ τ') {h : HP HX HY α} {a : α} (x : At τ h a) : At τ' h a := by
  induction h with
  | ret c => exact x
  | ask q k ih => obtain ⟨u, e, x⟩ := x; exact ⟨u, s _ _ e, ih _ x⟩
theorem At.run {uY : List HY} {τ : Table HX HY} {h : HP HX HY α} {a : α} (x : At τ h a) (G : α × Table HX HY → Rat) :
    (h.prog.run (lazy uY) τ).E G = G (a, τ) := by
  induction h with
  | ret c => cases x; exact E_ret _ _ _ _
  | ask q k ih => obtain ⟨u, e, x⟩ := x; rw [HP.prog, E_ask, E_lazy_some e]; exact ih _ x

abbrev Wd (Pt Pb In Sl X O HX HY σ : Type) := SB' Pt In Sl X O × (ESt Pt Pb In Sl X O × (σ × Table HX HY))
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P P' : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O)
def Asked (t : SB' Pt In Sl X O) (j : Pt) (r : Req Pt (Lab Sl In) X O) : Prop := ∃ v, (j, r, v) ∈ t.log
def Pass (t : SB' Pt In Sl X O) (a : Sl) (m : In) : Prop := Γ.once = true →
  ∃ W V, Z.quo W V ∧ V ⊆ W ∧ (∃ i ∈ V, P.cor i = false) ∧ ∀ j ∈ V, P.cor j = false → Asked t j (echo Γ a W m)
structure Inv (w : Wd Pt Pb In Sl X O HX HY σ) : Prop where
  vs : ∀ n, w.1.vs n = ((w.2.1.ph n).map (·.2)).getD []
  log : ∀ j r v, (j, r, v) ∈ w.1.log → P.cor j = false ∧ v = r.fn (w.2.1.c.val B.x0) ∧ B.adm r.G r.fn ∧ ∀ g ∈ r.G, (w.2.1.c g).isSome
  allow : ∀ i r, (i, r) ∈ w.1.allowed → ∃ V, Asked w.1 i r ∧ i ∈ V ∧ V ⊆ r.W ∧ Z.quo r.W V ∧ ∀ j ∈ V, P.cor j = false → Asked w.1 j r
  echo : ∀ j r v, (j, r, v) ∈ w.1.log → r.lab.2.2 = 0 → r = echo Γ r.lab.1 r.W r.lab.2.1 ∧ P.ok r.W ∧
    Z.Approved w.2.1.appr j r.W r.lab.2.1 ∧ ∃ p H, pubs w.2.1.c (Γ.G r.lab.1) = some p ∧ Γ.W r.lab.1 p = some H ∧ Z.use H r.W
  one : ∀ j r v r' v', Z.res j = false → (j, r, v) ∈ w.1.log → (j, r', v') ∈ w.1.log → r.lab.2.2 = 0 → r'.lab.2.2 = 0 →
    r.lab.1 = r'.lab.1 → r = r'
  step : ∀ j r v a m k, (j, r, v) ∈ w.1.log → r.lab = (a, m, k + 1) → ∃ u, w.2.1.ph (Γ.name a m) = some (m, u) ∧ u[k]? = some v
  line : ∀ n m u, w.2.1.ph n = some (m, u) → n = Γ.name n.1 m ∧ Pass Γ P Z w.1 n.1 m ∧ ∃ p, pubs w.2.1.c (Γ.G n.1) = some p ∧
    ∀ k v, u[k]? = some v → ∃ φ, At w.2.2.2 (Γ.next n.1 p m (u.take k)) (some φ) ∧ B.adm (Γ.G n.1) φ ∧ v = φ (w.2.1.c.val B.x0)
structure Ext (w w' : Wd Pt Pb In Sl X O HX HY σ) : Prop where
  log : w.1.log ⊆ w'.1.log
  c : CExt w.2.1.c w'.2.1.c
  held : w.2.1.held ⊆ w'.2.1.held
  τ : TExt w.2.2.2 w'.2.2.2
  appr : w.2.1.appr ⊆ w'.2.1.appr
  ph : ∀ n m u, w.2.1.ph n = some (m, u) → ∃ u', w'.2.1.ph n = some (m, u') ∧ u <+: u'
def Go (w : Wd Pt Pb In Sl X O HX HY σ) (a : Sl) (m : In) (vs : List O) : Prop :=
  Pass Γ P Z w.1 a m ∧ P'.Signed Γ.once w.2.1.appr m ∧ (vs = [] ∨ ∃ u, w.2.1.ph (Γ.name a m) = some (m, u) ∧ vs <+: u)
def Has (w : Wd Pt Pb In Sl X O HX HY σ) (i : Pt) (a : Sl) (p : List Pb) : Prop :=
  pubs w.2.1.c (Γ.G a) = some p ∧ (∀ g ∈ Γ.G a, (i, g) ∈ w.2.1.held) ∧ ∃ H, Γ.W a p = some H
def Good (w : Wd Pt Pb In Sl X O HX HY σ) (i : Pt) (n : Sl × Option In) : Phase Pt Pb In Sl X O → Prop
  | .wait p m vs r => n = Γ.name n.1 m ∧ Has Γ w i n.1 p ∧ ((Γ.once = true ∧ r = echo Γ n.1 r.W m) ∨
      (r.lab = (n.1, m, vs.length + 1) ∧ Go Γ P P' Z w n.1 m vs))
  | _ => True

variable {Γ P P' Z B} {w w' w'' : Wd Pt Pb In Sl X O HX HY σ}
theorem Ext.refl (w : Wd Pt Pb In Sl X O HX HY σ) : Ext w w :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ _ h => ⟨_, h, List.prefix_refl _⟩⟩
theorem Ext.trans (a : Ext w w') (b : Ext w' w'') : Ext w w'' :=
  ⟨fun _ h => b.log (a.log h), fun _ _ h => b.c _ _ (a.c _ _ h), fun _ h => b.held (a.held h), fun _ _ h => b.τ _ _ (a.τ _ _ h),
   fun _ h => b.appr (a.appr h), fun n m u h => by
    obtain ⟨u', h', p⟩ := a.ph n m u h; obtain ⟨u'', h'', q⟩ := b.ph n m u' h'; exact ⟨u'', h'', p.trans q⟩⟩
theorem Pass.mono {t t' : SB' Pt In Sl X O} (s : t.log ⊆ t'.log) {a m} (h : Pass Γ P Z t a m) : Pass Γ P Z t' a m := fun o => by
  obtain ⟨W, V, x, y, z, u⟩ := h o; exact ⟨W, V, x, y, z, fun j b c => let ⟨v, e⟩ := u j b c; ⟨v, s e⟩⟩
theorem approved_mono {l l' : List (Appr Pt In)} (s : l ⊆ l') {i W m} (h : Z.Approved l i W m) : Z.Approved l' i W m :=
  h.imp (fun x => s x) fun x => ⟨x.1, s x.2⟩
theorem signed_mono {l l' : List (Appr Pt In)} (s : l ⊆ l') {b m} (h : P'.Signed b l m) : P'.Signed b l' m := by
  obtain ⟨W, o, g⟩ := h
  refine ⟨W, o, ?_⟩
  unfold Pol.Gate at g ⊢; split
  · next e => rw [if_pos e] at g; exact fun i x y => (g i x y).imp (fun z => s z) fun z => s z
  · next e => rw [if_neg e] at g; obtain ⟨i, x, y, z⟩ := g; exact ⟨i, x, y, z.imp (fun z => s z) fun z => s z⟩
theorem Go.mono (e : Ext w w') {a m vs} (h : Go Γ P P' Z w a m vs) : Go Γ P P' Z w' a m vs :=
  ⟨h.1.mono e.log, signed_mono e.appr h.2.1, h.2.2.imp id fun ⟨u, x, y⟩ => let ⟨u', x', y'⟩ := e.ph _ _ _ x; ⟨u', x', y.trans y'⟩⟩
theorem Has.mono (e : Ext w w') {i a p} (h : Has Γ w i a p) : Has Γ w' i a p :=
  ⟨Run.pubs_mono e.c h.1, fun g x => e.held (h.2.1 g x), h.2.2⟩
theorem Good.mono (e : Ext w w') {i n} : ∀ {x}, Good Γ P P' Z w i n x → Good Γ P P' Z w' i n x
  | .wait .., h => ⟨h.1, h.2.1.mono e, h.2.2.imp id fun x => ⟨x.1, x.2.mono e⟩⟩
  | .idle, _ => trivial
  | .done, _ => trivial

theorem Inv.quiet (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) (e : Ext w w') (l : w'.1.log = w.1.log) (a : w'.1.allowed = w.1.allowed)
    (v : w'.1.vs = w.1.vs) (p : w'.2.1.ph = w.2.1.ph) : Inv Γ P Z B w' where
  vs n := by rw [v, p]; exact h.vs n
  log j r x m := by
    rw [l] at m; obtain ⟨c, y, z, u⟩ := h.log j r x m
    exact ⟨c, y.trans (hB _ _ z _ _ fun g b => e.c.val _ (u g b)), z, fun g b => e.c.some (u g b)⟩
  allow i r m := by
    rw [a] at m; obtain ⟨V, x, y⟩ := h.allow i r m
    exact ⟨V, x.imp fun _ z => e.log z, y.1, y.2.1, y.2.2.1, fun j b c => (y.2.2.2 j b c).imp fun _ z => e.log z⟩
  echo j r x m z := by
    rw [l] at m; obtain ⟨c, y, u, q, H, b, d⟩ := h.echo j r x m z
    exact ⟨c, y, approved_mono e.appr u, q, H, Run.pubs_mono e.c b, d⟩
  one := by rw [l]; exact h.one
  step := by rw [l, p]; exact h.step
  line n m u x := by
    rw [p] at x; obtain ⟨c, y, q, b, d⟩ := h.line n m u x
    refine ⟨c, y.mono e.log, q, Run.pubs_mono e.c b, fun k z s => ?_⟩
    obtain ⟨φ, i, j, o⟩ := d k z s
    exact ⟨φ, i.mono e.τ, j, o.trans (hB _ _ j _ _ fun g t => e.c.val _ (pubs_some b g t))⟩

theorem Inv.uniq (hM : Meets Γ P Z) (h : Inv Γ P Z B w) {a m m'} (x : Pass Γ P Z w.1 a m) (y : Pass Γ P Z w.1 a m')
    (e : Γ.name a m = Γ.name a m') : m = m' := by
  cases o : Γ.once with
  | false => simpa [Prg.name, o] using e
  | true =>
    obtain ⟨W, V, q, s, ⟨i, iV, ci⟩, all⟩ := x o
    obtain ⟨W', V', q', s', ⟨i', iV', ci'⟩, all'⟩ := y o
    obtain ⟨v, m1⟩ := all i iV ci; obtain ⟨v', m2⟩ := all' i' iV' ci'
    obtain ⟨-, ok, -, p, H, b, d, u⟩ := h.echo _ _ _ m1 rfl
    obtain ⟨-, ok', -, p', H', b', d', u'⟩ := h.echo _ _ _ m2 rfl
    simp only [Late.echo] at ok ok' b b' d d' u u'
    rw [b] at b'; cases b'; rw [d] at d'; cases d'
    obtain ⟨j, jV, jV', cj, rj⟩ := hM o a p H V V' d ⟨W, ok, u, q, s, i, iV, ci⟩ ⟨W', ok', u', q', s', i', iV', ci'⟩
    obtain ⟨z, n1⟩ := all j jV cj; obtain ⟨z', n2⟩ := all' j jV' cj
    exact congrArg (·.lab.2.1) (h.one j _ _ _ _ rj n1 n2 rfl rfl rfl)

end Frm.Late
