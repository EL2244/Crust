import Frm.RunSim
namespace Frm.Run
open Skel Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY α : Type}

theorem det_mono {τ τ' : Table HX HY} (e : TExt τ τ') {h : HP HX HY α} {o} (d : det τ h = some o) : det τ' h = some o := by
  induction h with
  | ret a => exact d
  | ask x k ih =>
    simp only [det] at d ⊢
    cases l : look τ x with
    | none => rw [l] at d; cases d
    | some y => rw [l] at d; rw [e _ _ l]; exact ih y d
theorem lazy_ext {uY : List HY} {τ : Table HX HY} {x : HX} {r} (h : (lazy uY τ x).Supp r) : look r.2 x = some r.1 ∧ TExt τ r.2 := by
  unfold lazy at h
  split at h
  · next y l => obtain rfl := supp_pure h; exact ⟨l, TExt.refl _⟩
  · next l =>
    obtain ⟨y, _, rfl⟩ := supp_map h
    refine ⟨by simp [look], fun z w e => ?_⟩
    simp only [look]; split
    · next c => subst c; rw [l] at e; cases e
    · exact e
theorem E_det {uY : List HY} {τ : Table HX HY} {h : HP HX HY α} {o} (d : det τ h = some o) (G : α × Table HX HY → Rat) :
    (h.prog.run (lazy uY) τ).E G = G (o, τ) := by
  induction h with
  | ret a => cases d; exact E_ret _ _ _ _
  | ask x k ih =>
    simp only [det] at d
    cases l : look τ x with
    | none => rw [l] at d; cases d
    | some y => rw [l] at d; simp only [HP.prog]; rw [E_ask, E_lazy_some l]; exact ih y d
theorem E_hp {uY : List HY} (h : HP HX HY α) (τ : Table HX HY) {G G' : α × Table HX HY → Rat}
    (e : ∀ o τ', det τ' h = some o → TExt τ τ' → G (o, τ') ≤ G' (o, τ')) :
    (h.prog.run (lazy uY) τ).E G ≤ (h.prog.run (lazy uY) τ).E G' := by
  induction h generalizing τ with
  | ret a => simp only [HP.prog, E_ret]; exact e _ _ rfl (TExt.refl _)
  | ask x k ih =>
    simp only [HP.prog, E_ask]
    refine E_mono_supp fun r hr => ih r.1 r.2 fun o τ' d x' => e o τ' ?_ ((lazy_ext hr).2.trans x')
    simp only [det]; rw [x' _ _ (lazy_ext hr).1]; exact d

theorem keep_ext (c : Cache Pb X) (g : Nat) (x : Pb × X) : CExt c (c.keep g x) := fun g' y e => by
  unfold Cache.keep; split
  · exact e
  · next n => rw [put_ne]; exact e; rintro rfl; simp [e] at n
theorem pubs_mono {c c' : Cache Pb X} (e : CExt c c') : ∀ {G p}, pubs c G = some p → pubs c' G = some p
  | [], _, h => h
  | g :: l, p, h => by
    simp only [pubs] at h ⊢
    cases x : c g with
    | none => rw [x] at h; cases h
    | some y =>
      rw [x] at h; rw [e _ _ x]
      cases z : pubs c l with
      | none => rw [z] at h; cases h
      | some q => rw [z] at h; rw [pubs_mono e z]; exact h
theorem val_ext {c c' : Cache Pb X} (e : CExt c c') (x0 : X) : ∀ {G p}, pubs c G = some p → ∀ g ∈ G, c.val x0 g = c'.val x0 g
  | g :: l, p, h, g', m => by
    simp only [pubs] at h
    cases x : c g with
    | none => rw [x] at h; cases h
    | some y =>
      rw [x] at h
      cases z : pubs c l with
      | none => rw [z] at h; cases h
      | some q =>
        rcases List.mem_cons.1 m with rfl | m
        · simp only [Cache.val, x, e _ _ x]
        · exact val_ext e x0 z _ m

abbrev Rq (Pt In Sl X O : Type) := Req Pt (Lab Sl In) X O
abbrev Lg (Pt In Sl X O : Type) := List (Pt × Rq Pt In Sl X O × O)
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X)
def echoR (a : Sl) (m : In) (W : List Pt) : Rq Pt In Sl X O := ⟨(a, m, 0), W, [], fun _ => Γ.o0⟩
def nameR (r : Rq Pt In Sl X O) : Sl × Option In := Γ.name r.lab.1 r.lab.2.1
structure Ctx (e : ESt Pt Pb In Sl X O) (i : Pt) (a : Sl) (p : List Pb) (W : List Pt) (m : In) : Prop where
  pb : pubs e.c (Γ.G a) = some p
  hW : Γ.W a p = some W
  ok : P.ok W
  mem : i ∈ W
  appr : Approved e.appr i W m
  held : ∀ g ∈ Γ.G a, (i, g) ∈ e.held
def Echoed (l : Lg Pt In Sl X O) (a : Sl) (W : List Pt) (m : In) : Prop :=
  Γ.once = true → ∀ j ∈ W, P.cor j = false → (j, echoR Γ a m W, Γ.o0) ∈ l
def Pre (e : ESt Pt Pb In Sl X O) (a : Sl) (m : In) (vs : List O) : Prop :=
  vs = [] ∨ ∃ V, e.ph (Γ.name a m) = some (m, V) ∧ vs <+: V
def StepR (τ : Table HX HY) (a : Sl) (p : List Pb) (W : List Pt) (m : In) (vs : List O) (r : Rq Pt In Sl X O) : Prop :=
  r.lab = (a, m, vs.length + 1) ∧ r.W = W ∧ r.G = Γ.G a ∧ det τ (Γ.next a p m vs) = some (some r.fn)
def Waits (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (l : Lg Pt In Sl X O) (i : Pt) (nm : Sl × Option In) (p : List Pb) (m : In)
    (vs : List O) (r : Rq Pt In Sl X O) : Prop :=
  ∃ a, nm = Γ.name a m ∧ Ctx Γ P e i a p r.W m ∧
    ((Γ.once = true ∧ r = echoR Γ a m r.W ∧ vs = []) ∨ (StepR Γ τ a p r.W m vs r ∧ Echoed Γ P l a r.W m ∧ Pre Γ e a m vs))
def Entry (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (x : Pt × Rq Pt In Sl X O × O) : Prop :=
  ∃ p, Ctx Γ P e x.1 x.2.1.lab.1 p x.2.1.W x.2.1.lab.2.1 ∧ x.2.2 = x.2.1.fn (e.c.val x0) ∧
    ((Γ.once = true ∧ x.2.1 = echoR Γ x.2.1.lab.1 x.2.1.lab.2.1 x.2.1.W) ∨
     (∃ V n, x.2.1.lab.2.2 = n + 1 ∧ e.ph (nameR Γ x.2.1) = some (x.2.1.lab.2.1, V) ∧ V[n]? = some x.2.2 ∧
       x.2.1.G = Γ.G x.2.1.lab.1 ∧ Rd x.2.1.G x.2.1.fn))
def Bound (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (l : Lg Pt In Sl X O) (nm : Sl × Option In) (m : In) (V : List O) : Prop :=
  ∃ a p W, nm = Γ.name a m ∧ pubs e.c (Γ.G a) = some p ∧ Γ.W a p = some W ∧ Echoed Γ P l a W m ∧
    ∀ n v, V[n]? = some v → ∃ φ, det τ (Γ.next a p m (V.take n)) = some (some φ) ∧ Rd (Γ.G a) φ ∧ v = φ (e.c.val x0)
structure Core (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (t : SBox Pt In Sl X O) : Prop where
  entry : ∀ x ∈ t.log, Entry Γ P x0 e τ x
  bound : ∀ nm m V, e.ph nm = some (m, V) → Bound Γ P x0 e τ t.log nm m V
  vals : ∀ nm, t.vals nm = ((e.ph nm).map (·.2)).getD []
  allowed : ∀ i r, (i, r) ∈ t.allowed → t.Asked i r ∧ ∀ j ∈ r.W, P.cor j = false → t.Asked j r
  one : ∀ j r v r' v', (j, r, v) ∈ t.log → (j, r', v') ∈ t.log → nameR Γ r = nameR Γ r' → r.lab.2.1 = r'.lab.2.1
def PhOk (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (l : Lg Pt In Sl X O) (i : Pt) (nm : Sl × Option In) :
    Phase Pt Pb In Sl X O → Prop
  | .idle => ∀ r v, (i, r, v) ∈ l → nameR Γ r ≠ nm
  | .wait p m vs r => Waits Γ P e τ l i nm p m vs r ∧ ∀ r' v, (i, r', v) ∈ l → nameR Γ r' = nm → r'.lab.2.1 = m
  | .done => True

structure Grow (e e' : ESt Pt Pb In Sl X O) : Prop where
  c : CExt e.c e'.c
  appr : ∀ x ∈ e.appr, x ∈ e'.appr
  held : ∀ x ∈ e.held, x ∈ e'.held
  ph : ∀ nm m V, e.ph nm = some (m, V) → ∃ V', e'.ph nm = some (m, V') ∧ V <+: V'
variable {Γ P x0} {e e' e'' : ESt Pt Pb In Sl X O} {τ τ' : Table HX HY}
theorem Grow.refl : Grow e e := ⟨CExt.refl _, fun _ h => h, fun _ h => h, fun _ _ V h => ⟨V, h, List.prefix_refl _⟩⟩
theorem Grow.trans (g : Grow e e') (g' : Grow e' e'') : Grow e e'' :=
  ⟨g.c.trans g'.c, fun _ h => g'.appr _ (g.appr _ h), fun _ h => g'.held _ (g.held _ h), fun _ _ _ h =>
    let ⟨_, a, b⟩ := g.ph _ _ _ h; let ⟨V, c, d⟩ := g'.ph _ _ _ a; ⟨V, c, b.trans d⟩⟩
theorem Ctx.mono (g : Grow e e') {i a p W m} (h : Ctx Γ P e i a p W m) : Ctx Γ P e' i a p W m :=
  ⟨pubs_mono g.c h.pb, h.hW, h.ok, h.mem, h.appr.imp (g.appr _) (g.appr _), fun x hx => g.held _ (h.held x hx)⟩
theorem Pre.mono (g : Grow e e') {a m vs} (h : Pre Γ e a m vs) : Pre Γ e' a m vs :=
  h.imp id fun ⟨_, a, b⟩ => let ⟨V, c, d⟩ := g.ph _ _ _ a; ⟨V, c, b.trans d⟩
theorem Echoed.mono {l l' : Lg Pt In Sl X O} (s : ∀ x ∈ l, x ∈ l') {a W m} (h : Echoed Γ P l a W m) : Echoed Γ P l' a W m :=
  fun o j hj c => s _ (h o j hj c)
theorem get_prefix {V V' : List O} (h : V <+: V') {n : Nat} {v : O} (e : V[n]? = some v) : V'[n]? = some v := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
theorem Entry.mono (g : Grow e e') {x} (h : Entry Γ P x0 e τ x) : Entry Γ P x0 e' τ' x := by
  obtain ⟨p, c, v, k⟩ := h
  refine ⟨p, c.mono g, ?_, ?_⟩
  · rcases k with ⟨_, k⟩ | ⟨V, n, _, _, _, hG, rd⟩
    · rw [v, k]; rfl
    · rw [v]; exact rd _ _ (by rw [hG]; exact val_ext g.c x0 c.pb)
  · refine k.imp id fun ⟨V, n, a, b, d, f⟩ => ?_
    obtain ⟨V', b', s⟩ := g.ph _ _ _ b
    exact ⟨V', n, a, b', get_prefix s d, f⟩
theorem Bound.mono (g : Grow e e') (x : TExt τ τ') {l l' : Lg Pt In Sl X O} (s : ∀ x ∈ l, x ∈ l') {nm m V}
    (h : Bound Γ P x0 e τ l nm m V) : Bound Γ P x0 e' τ' l' nm m V := by
  obtain ⟨a, p, W, n, pb, w, ec, ch⟩ := h
  refine ⟨a, p, W, n, pubs_mono g.c pb, w, ec.mono s, fun k v hv => ?_⟩
  obtain ⟨φ, d, rd, ev⟩ := ch k v hv
  exact ⟨φ, det_mono x d, rd, ev.trans (rd _ _ (val_ext g.c x0 pb))⟩
theorem Waits.mono (g : Grow e e') (x : TExt τ τ') {l l' : Lg Pt In Sl X O} (s : ∀ x ∈ l, x ∈ l') {i nm p m vs r}
    (h : Waits Γ P e τ l i nm p m vs r) : Waits Γ P e' τ' l' i nm p m vs r :=
  let ⟨a, n, c, k⟩ := h
  ⟨a, n, c.mono g, k.imp id fun ⟨⟨u, v, w, d⟩, ec, pr⟩ => ⟨⟨u, v, w, det_mono x d⟩, ec.mono s, pr.mono g⟩⟩
theorem PhOk.mono (g : Grow e e') (x : TExt τ τ') {l l' : Lg Pt In Sl X O} (s : ∀ x ∈ l, x ∈ l') {i nm}
    (n : ∀ r v, (i, r, v) ∈ l' → nameR Γ r = nm → (i, r, v) ∈ l) : ∀ {y}, PhOk Γ P e τ l i nm y → PhOk Γ P e' τ' l' i nm y
  | .idle, h => fun r v m q => h r v (n r v m q) q
  | .wait .., h => ⟨h.1.mono g x s, fun r v m q => h.2 r v (n r v m q) q⟩
  | .done, _ => trivial
theorem Core.mono (g : Grow e e') (x : TExt τ τ') (hp : e'.ph = e.ph) {t} (h : Core Γ P x0 e τ t) : Core Γ P x0 e' τ' t :=
  ⟨fun y m => (h.entry y m).mono g, fun nm m V k => (h.bound nm m V (hp ▸ k)).mono g x fun _ h => h,
   fun nm => by rw [hp]; exact h.vals nm, h.allowed, h.one⟩

end Frm.Run
