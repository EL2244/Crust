import Frm.LateSum
import Frm.LateCor
namespace Frm.Late.Sum
open Comp
open Frm.Ad (All)
variable {Pt Pb In Sl X O HX HY A C σ : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O)

def Ctx (w : Wd Pt Pb In Sl X O HX HY σ) (i : Pt) (a : Sl) (p : List Pb) (W : List Pt) (m : In) : Prop :=
  pubs w.2.1.c (Γ.G a) = some p ∧ (∀ g ∈ Γ.G a, (i, g) ∈ w.2.1.held) ∧ (∃ H, Γ.W a p = some H ∧ Z.use H W) ∧ P.ok W ∧ i ∈ W ∧
    Z.Approved w.2.1.appr i W m
def Prior (w : Wd Pt Pb In Sl X O HX HY σ) (a : Sl) (m : In) (vs : List O) : Prop :=
  vs = [] ∨ ∃ u, w.2.1.ph (Γ.name a m) = some (m, u) ∧ vs <+: u
def Entry (w : Wd Pt Pb In Sl X O HX HY σ) (j : Pt) (r : Req Pt (Lab Sl In) X O) : Prop :=
  P.cor j = false ∧ B.adm r.G r.fn ∧ ∃ a p m vs, r.lab = (a, m, vs.length + 1) ∧ r.G = Γ.G a ∧ Ctx Γ P Z w j a p r.W m ∧
    At w.2.2.2 (Γ.next a p m vs) (some r.fn) ∧ Prior Γ w a m vs
def Known (w : Wd Pt Pb In Sl X O HX HY σ) (r : Req Pt (Lab Sl In) X O) : Prop :=
  B.adm r.G r.fn ∧ (∀ g ∈ r.G, (w.2.1.c g).isSome) ∧ ∃ u, w.2.1.ph (Γ.name r.lab.1 r.lab.2.1) = some (r.lab.2.1, u) ∧
    u[r.lab.2.2 - 1]? = some (r.fn (w.2.1.c.val B.x0))
def Pass (t : SB' Pt In Sl X O) (a : Sl) (m : In) : Prop := Γ.once = true → ∃ r, r.lab = (a, m, 1) ∧ All P.cor t.log r
structure Inv (w : Wd Pt Pb In Sl X O HX HY σ) : Prop where
  vs : ∀ n, w.1.vs n = ((w.2.1.ph n).map (·.2)).getD []
  log : ∀ j r v, (j, r, v) ∈ w.1.log → Entry Γ P Z B w j r
  allow : ∀ i r, (i, r) ∈ w.1.allowed → Known Γ B w r
  one : ∀ j r v r' v', Γ.once = true → Z.res j = false → (j, r, v) ∈ w.1.log → (j, r', v') ∈ w.1.log → r.lab.2.2 = 1 → r'.lab.2.2 = 1 →
    r.lab.1 = r'.lab.1 → r = r'
  line : ∀ n m u, w.2.1.ph n = some (m, u) → n = Γ.name n.1 m ∧ Pass Γ P w.1 n.1 m ∧ ∃ p, pubs w.2.1.c (Γ.G n.1) = some p ∧
    ∀ k v, u[k]? = some v → ∃ φ, At w.2.2.2 (Γ.next n.1 p m (u.take k)) (some φ) ∧ B.adm (Γ.G n.1) φ ∧ v = φ (w.2.1.c.val B.x0)
def Good (w : Wd Pt Pb In Sl X O HX HY σ) (i : Pt) (n : Sl × Option In) : Phase Pt Pb In Sl X O → Prop
  | .wait p m vs r => n = Γ.name n.1 m ∧ Ctx Γ P Z w i n.1 p r.W m ∧ r.lab = (n.1, m, vs.length + 1) ∧ Prior Γ w n.1 m vs
  | _ => True

variable {Γ P Z B} {w w' : Wd Pt Pb In Sl X O HX HY σ}
theorem Ctx.mono (e : Ext w w') {i a p W m} (h : Ctx Γ P Z w i a p W m) : Ctx Γ P Z w' i a p W m :=
  ⟨Run.pubs_mono e.c h.1, fun g x => e.held (h.2.1 g x), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, approved_mono e.appr h.2.2.2.2.2⟩
theorem Prior.mono (e : Ext w w') {a m vs} (h : Prior Γ w a m vs) : Prior Γ w' a m vs :=
  h.imp id fun ⟨_, x, y⟩ => let ⟨u', x', y'⟩ := e.ph _ _ _ x; ⟨u', x', y.trans y'⟩
theorem Entry.mono (e : Ext w w') {j r} (h : Entry Γ P Z B w j r) : Entry Γ P Z B w' j r :=
  let ⟨c, d, a, p, m, vs, h1, h2, h3, h4, h5⟩ := h; ⟨c, d, a, p, m, vs, h1, h2, h3.mono e, h4.mono e.τ, h5.mono e⟩
theorem Known.mono (hB : BoxPar.Reads B) (e : Ext w w') {r} (h : Known Γ B w r) : Known Γ B w' r := by
  obtain ⟨a, c, u, x, y⟩ := h
  obtain ⟨_, x', z, rfl⟩ := e.ph _ _ _ x
  refine ⟨a, fun g b => e.c.some (c g b), _, x', ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 y).1, y, hB _ _ a _ _ fun g b => e.c.val _ (c g b)]
theorem Pass.mono {t t' : SB' Pt In Sl X O} (s : t.log ⊆ t'.log) {a m} (h : Pass Γ P t a m) : Pass Γ P t' a m := fun o =>
  let ⟨r, x, y, z⟩ := h o; ⟨r, x, fun j b c => (y j b c).imp fun _ q => s q, z⟩
theorem Good.mono (e : Ext w w') {i n} : ∀ {x}, Good Γ P Z w i n x → Good Γ P Z w' i n x
  | .wait .., h => ⟨h.1, h.2.1.mono e, h.2.2.1, h.2.2.2.mono e⟩
  | .idle, _ => trivial
  | .done, _ => trivial
theorem Inv.grow (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) (e : Ext w w') (v : w'.1.vs = w.1.vs) (p : w'.2.1.ph = w.2.1.ph)
    (l : ∀ j r x, (j, r, x) ∈ w'.1.log → (j, r, x) ∈ w.1.log ∨ Entry Γ P Z B w' j r)
    (a : ∀ i r, (i, r) ∈ w'.1.allowed → (i, r) ∈ w.1.allowed ∨ Known Γ B w' r)
    (o : ∀ j r v r' v', Γ.once = true → Z.res j = false → (j, r, v) ∈ w'.1.log → (j, r', v') ∈ w'.1.log → r.lab.2.2 = 1 →
      r'.lab.2.2 = 1 → r.lab.1 = r'.lab.1 → r = r') : Inv Γ P Z B w' where
  vs n := by rw [v, p]; exact h.vs n
  log j r x m := (l j r x m).elim (fun y => (h.log j r x y).mono e) id
  allow i r m := (a i r m).elim (fun y => (h.allow i r y).mono hB e) id
  one := o
  line n m u x := by
    rw [p] at x; obtain ⟨c, y, q, b, d⟩ := h.line n m u x
    refine ⟨c, y.mono e.log, q, Run.pubs_mono e.c b, fun k z s => ?_⟩
    obtain ⟨φ, i, j, o⟩ := d k z s
    exact ⟨φ, i.mono e.τ, j, o.trans (hB _ _ j _ _ fun g t => e.c.val _ (pubs_some b g t))⟩
theorem Inv.quiet (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) (e : Ext w w') (l : w'.1.log = w.1.log) (a : w'.1.allowed = w.1.allowed)
    (v : w'.1.vs = w.1.vs) (p : w'.2.1.ph = w.2.1.ph) : Inv Γ P Z B w' :=
  h.grow hB e v p (fun _ _ _ x => .inl (l ▸ x)) (fun _ _ x => .inl (a ▸ x)) (by rw [l]; exact h.one)

theorem Inv.uniq (hq : Z.quo = whole) (hM : Meets Γ P Z) (h : Inv Γ P Z B w) {a m m'} (x : Pass Γ P w.1 a m) (y : Pass Γ P w.1 a m')
    (e : Γ.name a m = Γ.name a m') : m = m' := by
  cases o : Γ.once with
  | false => simpa [Prg.name, o] using e
  | true =>
    obtain ⟨r, l, all, i, iW, ci⟩ := x o
    obtain ⟨r', l', all', i', iW', ci'⟩ := y o
    obtain ⟨v, m1⟩ := all i iW ci; obtain ⟨v', m2⟩ := all' i' iW' ci'
    obtain ⟨-, -, a1, p, _, _, e1, -, ⟨b, -, ⟨H, d, u⟩, ok, -⟩, -⟩ := h.log _ _ _ m1
    obtain ⟨-, -, a2, p', _, _, e2, -, ⟨b', -, ⟨H', d', u'⟩, ok', -⟩, -⟩ := h.log _ _ _ m2
    obtain rfl : a1 = a := (congrArg (·.1) (e1.symm.trans l) :)
    obtain rfl : a2 = a1 := (congrArg (·.1) (e2.symm.trans l') :)
    rw [b] at b'; cases b'; rw [d] at d'; cases d'
    obtain ⟨j, jV, jV', cj, rj⟩ := hM o a2 p H r.W r'.W d ⟨r.W, ok, u, hq ▸ rfl, fun _ z => z, i, iW, ci⟩
      ⟨r'.W, ok', u', hq ▸ rfl, fun _ z => z, i', iW', ci'⟩
    obtain ⟨z, n1⟩ := all j jV cj; obtain ⟨z', n2⟩ := all' j jV' cj
    have := h.one j _ _ _ _ o rj n1 n2 (by rw [l]) (by rw [l']) (by rw [l, l'])
    exact (congrArg (·.2.1) (l.symm.trans (this ▸ l')) :)

variable {uY : List HY} {S : Src Pt Pb X A C}
theorem fetch (hq : Z.quo = whole) (hB : BoxPar.Reads B) (hM : Meets Γ P Z) {t e s τ} (h : Inv Γ P Z B (t, (e, ((s : S.σ), τ)))) {j r v}
    (lg : (j, r, v) ∈ t.log) (first : Γ.once = true → r.lab.2.2 = 1 → All P.cor t.log r) :
    ∃ vs' ph', Inv Γ P Z B ({ t with vs := vs' }, ({ e with ph := ph' }, (s, τ))) ∧
      Ext (t, (e, (s, τ))) ({ t with vs := vs' }, ({ e with ph := ph' }, (s, τ))) ∧
      Known Γ B ({ t with vs := vs' }, ({ e with ph := ph' }, (s, τ))) r ∧ ∀ F,
      ((value Γ t.vs r.lab).run (iad Γ P B uY S) (e, (s, τ))).E F = F ((r.fn (e.c.val B.x0), vs'), ({ e with ph := ph' }, (s, τ))) := by
  obtain ⟨cj, ad, a, p, m, vs, lab, hG, ⟨hp, hd, ⟨H, hH, -⟩, ok, jW, ap⟩, hτ, pr⟩ := h.log _ _ _ lg
  dsimp only at hp hd hτ ap
  have got : ∀ g ∈ r.G, (e.c g).isSome := hG ▸ pubs_some hp
  have pass : vs = [] → Pass Γ P t a m := fun z o => ⟨r, by rw [lab, z]; rfl, first o (by rw [lab, z]; rfl)⟩
  have own : ∀ m' u, e.ph (Γ.name a m) = some (m', u) → m' = m ∧ vs <+: u := fun m' u x => by
    rcases pr with z | ⟨u', y, z⟩
    · obtain ⟨n, ps, -⟩ := h.line _ _ _ x
      exact ⟨h.uniq hq hM ps (pass z) n.symm, z ▸ List.nil_prefix⟩
    · cases x.symm.trans y; exact ⟨rfl, z⟩
  have hv := h.vs (Γ.name a m)
  dsimp only at hv
  have kn : ∀ vs' ph' u, ph' (Γ.name a m) = some (m, u) → u[vs.length]? = some (r.fn (e.c.val B.x0)) →
      Known Γ B (({ t with vs := vs' }, ({ e with ph := ph' }, (s, τ))) : Wd Pt Pb In Sl X O HX HY S.σ) r :=
    fun _ _ u x y => ⟨ad, got, u, by rw [lab]; exact x, by rw [lab]; exact y⟩
  rw [lab]
  cases hk : (t.vs (Γ.name a m))[vs.length]? with
  | some v =>
    cases hx : e.ph (Γ.name a m) with
    | none => simp only [hx, Option.map_none, Option.getD_none] at hv; rw [hv] at hk; cases hk
    | some x =>
      obtain ⟨m', u⟩ := x
      obtain ⟨rfl, z, rfl⟩ := own m' u hx
      simp only [hx, Option.map_some, Option.getD_some] at hv
      obtain ⟨-, -, p', b, d⟩ := h.line _ _ _ hx
      obtain rfl : p' = p := Option.some.inj (b.symm.trans hp)
      obtain ⟨φ', x1, -, rfl⟩ := d _ v (hv ▸ hk)
      rw [List.take_left' rfl] at x1
      obtain rfl : φ' = r.fn := Option.some.inj (x1.uniq hτ)
      exact ⟨t.vs, e.ph, h, .refl _, kn _ _ _ hx (hv ▸ hk), fun F => by rw [value, hk]; exact E_ret _ _ _ _⟩
  | none =>
    have cur : e.ph (Γ.name a m) = some (m, vs) ∨ (e.ph (Γ.name a m) = none ∧ vs = [] ∧ e.Ready Γ P a m) := by
      cases hx : e.ph (Γ.name a m) with
      | none =>
        have z : vs = [] := pr.elim id fun ⟨u, y, _⟩ => by cases hx.symm.trans y
        refine .inr ⟨rfl, z, p, H, hp, hH, ⟨r.W, ok, ?_⟩, j, cj, hd⟩
        unfold Pol.Gate; split
        · next o =>
          intro k kW ck
          obtain ⟨_, y⟩ := (first o (by rw [lab, z]; rfl)).1 k kW ck
          obtain ⟨-, -, _, _, m', _, l', -, c, -⟩ := h.log _ _ _ y
          obtain rfl : m' = m := (congrArg (·.2.1) (l'.symm.trans lab) :)
          exact c.2.2.2.2.2.imp_right (·.2)
        · exact ⟨j, jW, cj, ap.imp_right (·.2)⟩
      | some x =>
        obtain ⟨m', u⟩ := x
        obtain ⟨rfl, z, rfl⟩ := own m' u hx
        simp only [hx, Option.map_some, Option.getD_some] at hv
        rw [hv, List.getElem?_eq_none_iff] at hk
        obtain rfl : z = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hk; omega)
        exact .inl (by rw [List.append_nil])
    have tv : t.vs (Γ.name a m) = vs := by
      rcases cur with y | ⟨y, z, -⟩
      · simpa only [y, Option.map_some, Option.getD_some] using hv
      · simpa only [y, z, Option.map_none, Option.getD_none] using hv
    have ex : Ext (t, (e, (s, τ))) (({ t with vs := put t.vs (Γ.name a m) (t.vs (Γ.name a m) ++ [r.fn (e.c.val B.x0)]) },
        ({ e with ph := put e.ph (Γ.name a m) (some (m, vs ++ [r.fn (e.c.val B.x0)])) }, (s, τ))) : Wd Pt Pb In Sl X O HX HY S.σ) :=
      ⟨fun _ x => x, fun _ _ x => x, fun _ x => x, fun _ _ x => x, fun _ x => x, fun n m' u x => by
        by_cases c : n = Γ.name a m
        · subst c
          rcases cur with y | ⟨y, -⟩
          · cases y.symm.trans x; exact ⟨_, put_self _ _ _, List.prefix_append _ _⟩
          · cases y.symm.trans x
        · exact ⟨u, (put_ne _ _ c).trans x, List.prefix_refl _⟩⟩
    refine ⟨put t.vs (Γ.name a m) (t.vs (Γ.name a m) ++ [r.fn (e.c.val B.x0)]),
      put e.ph (Γ.name a m) (some (m, vs ++ [r.fn (e.c.val B.x0)])), ⟨fun n => ?_, fun j r v x => (h.log j r v x).mono ex, fun i r x => (h.allow i r x).mono hB ex, h.one,
      fun n m' u x => ?_⟩, ex, kn _ _ _ (put_self _ _ _) (by simp), E_next _ hp hk hτ cur⟩
    · dsimp only
      by_cases c : n = Γ.name a m
      · subst c; rw [put_self, put_self, tv]; rfl
      · rw [put_ne _ _ c, put_ne _ _ c]; exact h.vs n
    · dsimp only at x
      by_cases c : n = Γ.name a m
      · subst c; rw [put_self] at x; cases x
        refine ⟨rfl, cur.elim (fun y => (h.line _ _ _ y).2.1) fun y => pass y.2.1, p, hp, fun k v z => ?_⟩
        by_cases c : k < vs.length
        · rw [List.getElem?_append_left c] at z
          rcases cur with y | ⟨-, rfl, -⟩
          · obtain ⟨-, -, p', b, d⟩ := h.line _ _ _ y
            obtain rfl : p' = p := Option.some.inj (b.symm.trans hp)
            rw [List.take_append_of_le_length (Nat.le_of_lt c)]; exact d k v z
          · cases c
        · obtain rfl : k = vs.length := by
            have := (List.getElem?_eq_some_iff.1 z).1; simp at this; omega
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at z
          exact ⟨r.fn, by rw [List.take_left']; exact hτ; rfl, hG ▸ ad, z.symm⟩
      · rw [put_ne _ _ c] at x; exact h.line n m' u x

end Frm.Late.Sum
