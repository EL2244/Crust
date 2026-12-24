import Frm.AdW
namespace Frm.Ad.W
open Skel Comp
open Frm.Run
variable {Pt Pb In Sl X O HX HY A C : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X)
def Echoed (l : Lg Pt In Sl X O) (a : Sl) (W : List Pt) (m : In) : Prop :=
  Γ.once = true → ∀ j ∈ W, P.cor j = false → ∃ r v, (j, r, v) ∈ l ∧ nameR Γ r = Γ.name a m ∧ r.lab.2.1 = m
def Waits (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (i : Pt) (a : Sl) (p : List Pb) (m : In) (vs : List O) (r : Run.Rq Pt In Sl X O) :
    Prop := Ctx Γ P e i a p r.W m ∧ StepR Γ τ a p r.W m vs r ∧ Pre Γ e a m vs
def Entry (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (x : Pt × Run.Rq Pt In Sl X O × O) : Prop :=
  ∃ a p m vs, Waits Γ P e τ x.1 a p m vs x.2.1 ∧ Rd (Γ.G a) x.2.1.fn
def Bound (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (l : Lg Pt In Sl X O) (nm : Sl × Option In) (m : In) (V : List O) : Prop :=
  ∃ a p W, nm = Γ.name a m ∧ pubs e.c (Γ.G a) = some p ∧ Γ.W a p = some W ∧ Echoed Γ P l a W m ∧
    ∀ n v, V[n]? = some v → ∃ φ, det τ (Γ.next a p m (V.take n)) = some (some φ) ∧ Rd (Γ.G a) φ ∧ v = φ (e.c.val x0)
def Known (e : ESt Pt Pb In Sl X O) (r : Run.Rq Pt In Sl X O) : Prop :=
  ∃ V p, e.ph (nameR Γ r) = some (r.lab.2.1, V) ∧ V[r.lab.2.2 - 1]? = some (r.fn (e.c.val x0)) ∧ pubs e.c r.G = some p ∧ Rd r.G r.fn
structure Core (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (t : SBox Pt In Sl X O) : Prop where
  entry : ∀ x ∈ t.log, Entry Γ P e τ x
  bound : ∀ nm m V, e.ph nm = some (m, V) → Bound Γ P x0 e τ t.log nm m V
  vals : ∀ nm, t.vals nm = ((e.ph nm).map (·.2)).getD []
  allowed : ∀ i r, (i, r) ∈ t.allowed → Known Γ x0 e r
  one : ∀ j r v r' v', (j, r, v) ∈ t.log → (j, r', v') ∈ t.log → nameR Γ r = nameR Γ r' → r.lab.2.1 = r'.lab.2.1
def PhOk (e : ESt Pt Pb In Sl X O) (τ : Table HX HY) (l : Lg Pt In Sl X O) (i : Pt) (nm : Sl × Option In) :
    Phase Pt Pb In Sl X O → Prop
  | .idle => ∀ r v, (i, r, v) ∈ l → nameR Γ r ≠ nm
  | .wait p m vs r => (∃ a, nm = Γ.name a m ∧ Waits Γ P e τ i a p m vs r) ∧ ∀ r' v, (i, r', v) ∈ l → nameR Γ r' = nm → r'.lab.2.1 = m
  | .done => True
variable {Γ P x0} {e e' : ESt Pt Pb In Sl X O} {τ τ' : Table HX HY} {t : SBox Pt In Sl X O}
theorem Echoed.mono {l l' : Lg Pt In Sl X O} (s : ∀ x ∈ l, x ∈ l') {a W m} (h : Echoed Γ P l a W m) : Echoed Γ P l' a W m :=
  fun o j hj c => let ⟨r, v, a, b⟩ := h o j hj c; ⟨r, v, s _ a, b⟩
theorem Waits.mono (g : Grow e e') (x : TExt τ τ') {i a p m vs r} (h : Waits Γ P e τ i a p m vs r) : Waits Γ P e' τ' i a p m vs r :=
  let ⟨c, ⟨u, v, w, d⟩, pr⟩ := h; ⟨c.mono g, ⟨u, v, w, det_mono x d⟩, pr.mono g⟩
theorem Entry.mono (g : Grow e e') (x : TExt τ τ') {y} (h : Entry Γ P e τ y) : Entry Γ P e' τ' y :=
  let ⟨a, p, m, vs, w, r⟩ := h; ⟨a, p, m, vs, w.mono g x, r⟩
theorem Bound.mono (g : Grow e e') (x : TExt τ τ') {l l' : Lg Pt In Sl X O} (s : ∀ x ∈ l, x ∈ l') {nm m V}
    (h : Bound Γ P x0 e τ l nm m V) : Bound Γ P x0 e' τ' l' nm m V := by
  obtain ⟨a, p, W, n, pb, w, ec, ch⟩ := h
  refine ⟨a, p, W, n, pubs_mono g.c pb, w, ec.mono s, fun k v hv => ?_⟩
  obtain ⟨φ, d, rd, ev⟩ := ch k v hv
  exact ⟨φ, det_mono x d, rd, ev.trans (rd _ _ (val_ext g.c x0 pb))⟩
theorem Known.mono (g : Grow e e') {r} (h : Known Γ x0 e r) : Known Γ x0 e' r := by
  obtain ⟨V, p, a, b, c, d⟩ := h
  obtain ⟨V', a', s⟩ := g.ph _ _ _ a
  exact ⟨V', p, a', (d _ _ (val_ext g.c x0 c)) ▸ get_prefix s b, pubs_mono g.c c, d⟩
theorem PhOk.mono (g : Grow e e') (x : TExt τ τ') {l l' : Lg Pt In Sl X O} {i nm}
    (n : ∀ r v, (i, r, v) ∈ l' → nameR Γ r = nm → (i, r, v) ∈ l) : ∀ {y}, PhOk Γ P e τ l i nm y → PhOk Γ P e' τ' l' i nm y
  | .idle, h => fun r v m q => h r v (n r v m q) q
  | .wait .., ⟨⟨a, u, w⟩, h⟩ => ⟨⟨a, u, w.mono g x⟩, fun r v m q => h r v (n r v m q) q⟩
  | .done, _ => trivial
theorem Core.mono (g : Grow e e') (x : TExt τ τ') (hp : e'.ph = e.ph) (h : Core Γ P x0 e τ t) : Core Γ P x0 e' τ' t :=
  ⟨fun y m => (h.entry y m).mono g x, fun nm m V k => (h.bound nm m V (hp ▸ k)).mono g x fun _ h => h,
   fun nm => by rw [hp]; exact h.vals nm, fun i r m => (h.allowed i r m).mono g, h.one⟩
theorem same_input (c : Core Γ P x0 e τ t) {i a p W m m' V} (k : Ctx Γ P e i a p W m) (hi : P.cor i = false)
    (ec : Echoed Γ P t.log a W m) (b : e.ph (Γ.name a m) = some (m', V)) : m' = m ∧ ∀ n v, V[n]? = some v →
      ∃ φ, det τ (Γ.next a p m (V.take n)) = some (some φ) ∧ Rd (Γ.G a) φ ∧ v = φ (e.c.val x0) := by
  obtain ⟨a', p', W', nm, pb, w, ec', ch⟩ := c.bound _ _ _ b
  obtain rfl := name_fst nm
  obtain rfl : p' = p := Option.some.inj (pb.symm.trans k.pb)
  obtain rfl : W' = W := Option.some.inj (w.symm.trans k.hW)
  have : m' = m := by
    by_cases o : Γ.once = true
    · obtain ⟨r1, v1, a1, b1, c1⟩ := ec' o i k.mem hi
      obtain ⟨r2, v2, a2, b2, c2⟩ := ec o i k.mem hi
      exact c1.symm.trans ((c.one i _ _ _ _ a1 a2 (b1.trans (nm.symm.trans b2.symm))).trans c2)
    · exact (name_free o nm).symm
  subst this; exact ⟨rfl, ch⟩
theorem ready (c : Core Γ P x0 e τ t) {i a p W m} (k : Ctx Γ P e i a p W m) (hi : P.cor i = false)
    (ec : Echoed Γ P t.log a W m) : e.Ready Γ P a m := by
  refine ⟨p, W, k.pb, k.hW, ⟨W, k.ok, ?_⟩, i, hi, k.held⟩
  unfold Pol.Gate; split
  · next o =>
    intro j hj h
    obtain ⟨r, v, a1, b1, c1⟩ := ec o j hj h
    obtain ⟨a', p', m', vs, ⟨x, ⟨lab, -⟩, -⟩, -⟩ := c.entry _ a1
    dsimp only at lab x
    obtain rfl : m' = m := by rw [lab] at c1; exact c1
    obtain rfl : a' = a := by rw [nameR, lab] at b1; exact name_fst b1
    obtain rfl : p' = p := Option.some.inj (x.pb.symm.trans k.pb)
    rw [← Option.some.inj (x.hW.symm.trans k.hW)]; exact x.appr
  · exact ⟨i, k.mem, hi, k.appr⟩
theorem Core.log (c : Core Γ P x0 e τ t) {i r v} (en : Entry Γ P e τ (i, r, v))
    (mine : ∀ r' v', (i, r', v') ∈ t.log → nameR Γ r' = nameR Γ r → r'.lab.2.1 = r.lab.2.1) :
    Core Γ P x0 e τ { t with log := (i, r, v) :: t.log } where
  entry x m := by rcases List.mem_cons.1 m with rfl | m; exact en; exact c.entry x m
  bound nm m V h := (c.bound nm m V h).mono Grow.refl (TExt.refl _) fun _ h => List.mem_cons_of_mem _ h
  vals := c.vals
  allowed := c.allowed
  one j r1 v1 r2 v2 h1 h2 n := by
    rcases List.mem_cons.1 h1 with e1 | h1 <;> rcases List.mem_cons.1 h2 with e2 | h2
    · cases e1; cases e2; rfl
    · cases e1; exact (mine _ _ h2 n.symm).symm
    · cases e2; exact mine _ _ h1 n
    · exact c.one j _ _ _ _ h1 h2 n
theorem Core.push (c : Core Γ P x0 e τ t) {nm m V} (g : Grow e (setPh e nm m V)) (b : Bound Γ P x0 e τ t.log nm m V) :
    Core Γ P x0 (setPh e nm m V) τ { t with vals := put t.vals nm V } where
  entry x h := (c.entry x h).mono g (TExt.refl _)
  bound nm' m' V' h := by
    by_cases k : nm' = nm
    · subst k; cases (put_self e.ph nm' _).symm.trans h; exact b.mono g (TExt.refl _) fun _ h => h
    · exact (c.bound nm' m' V' ((put_ne e.ph _ k).symm.trans h)).mono g (TExt.refl _) fun _ h => h
  vals nm' := by
    by_cases k : nm' = nm
    · subst k; simp [setPh, put_self]
    · simp only [setPh, put_ne _ _ k]; exact c.vals nm'
  allowed i r h := (c.allowed i r h).mono g
  one := c.one

variable {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
theorem E_value (σ : S.σ) (c : Core Γ P B.x0 e τ t) {i a p m vs r} (k : Ctx Γ P e i a p r.W m) (hi : P.cor i = false)
    (st : StepR Γ τ a p r.W m vs r) (ec : Echoed Γ P t.log a r.W m) (pr : Pre Γ e a m vs) (rd : Rd (Γ.G a) r.fn) :
    ∃ e' t', Grow e e' ∧ e'.c = e.c ∧ e'.appr = e.appr ∧ t'.log = t.log ∧ t'.allowed = t.allowed ∧ Core Γ P B.x0 e' τ t' ∧
      Known Γ B.x0 e' r ∧
      ∀ G, ((value Γ t r).run (iadv Γ P B uY S) (e, (σ, τ))).E G = G ((r.fn (e.c.val B.x0), t'), (e', (σ, τ))) := by
  obtain ⟨lab, -, hG, d⟩ := st
  have l1 : r.lab.1 = a := by rw [lab]
  have l2 : r.lab.2.1 = m := by rw [lab]
  have l3 : r.lab.2.2 = vs.length + 1 := by rw [lab]
  have ent : ∀ e' V, Grow e e' → e'.c = e.c → e'.ph (Γ.name a m) = some (m, V) → V[vs.length]? = some (r.fn (e.c.val B.x0)) →
      Known Γ B.x0 e' r := fun e' V g hc hp hv =>
    ⟨V, p, by rw [nameR, l1, l2]; exact hp, by rw [l3, hc]; exact hv, by rw [hG]; exact (k.mono g).pb, by rw [hG]; exact rd⟩
  have val : ∀ G, ((value Γ t r).run (iadv Γ P B uY S) (e, (σ, τ))).E G = ((match (t.vals (Γ.name a m))[vs.length]? with
      | some v => .ret (v, t)
      | none => .ask (.inl (.bind a m)) fun _ => .ask (.inl (.opn a m)) fun x => match x with
        | .inl (.val (some v)) => .ret (v, { t with vals := put t.vals (Γ.name a m) (t.vals (Γ.name a m) ++ [v]) })
        | _ => Prog.fail : IP Pt Pb In Sl O HX HY A C _).run (iadv Γ P B uY S) (e, (σ, τ))).E G := fun G => by
    unfold value; rw [l3, l1, l2]; rfl
  have push : ∀ e1, Grow e e1 → e1.c = e.c → e1.appr = e.appr → Core Γ P B.x0 e1 τ t → e1.ph (Γ.name a m) = some (m, vs) →
      t.vals (Γ.name a m) = vs → (∀ G, ∃ b, (iadv Γ P B uY S (e, (σ, τ)) (.inl (.bind a m))).E G = G (b, (e1, (σ, τ)))) →
      ∃ e' t', Grow e e' ∧ e'.c = e.c ∧ e'.appr = e.appr ∧ t'.log = t.log ∧ t'.allowed = t.allowed ∧ Core Γ P B.x0 e' τ t' ∧
      Known Γ B.x0 e' r ∧
      ∀ G, ((value Γ t r).run (iadv Γ P B uY S) (e, (σ, τ))).E G = G ((r.fn (e.c.val B.x0), t'), (e', (σ, τ))) := by
    intro e1 g hc ha c1 hp hv hb
    have g2 : Grow e1 (setPh e1 (Γ.name a m) m (vs ++ [r.fn (e.c.val B.x0)])) :=
      setPh_grow fun m' V' x => by cases hp.symm.trans x; exact ⟨rfl, List.prefix_append _ _⟩
    have ch := (same_input c1 (k.mono g) hi ec hp).2
    refine ⟨_, { t with vals := put t.vals (Γ.name a m) (vs ++ [r.fn (e.c.val B.x0)]) }, g.trans g2, hc, ha, rfl, rfl,
      c1.push g2 ⟨a, p, r.W, rfl, (k.mono g).pb, k.hW, ec, fun n v x => ?_⟩, ent _ _ (g.trans g2) hc (put_self _ _ _) (by simp), fun G => ?_⟩
    · by_cases q : n < vs.length
      · rw [List.getElem?_append_left q] at x; rw [List.take_append_of_le_length (Nat.le_of_lt q)]; exact ch n v x
      · have : n = vs.length := by have := (List.getElem?_eq_some_iff.1 x).1; simp at this; omega
        subst this
        simp only [List.getElem?_concat_length, Option.some.injEq] at x
        exact ⟨r.fn, by rw [List.take_left']; exact d; rfl, rd, by rw [hc]; exact x.symm⟩
    · rw [val, hv, List.getElem?_eq_none (Nat.le_refl _)]
      dsimp only
      obtain ⟨b, eb⟩ := hb _
      rw [E_ask, eb]; dsimp only
      rw [E_ask, E_opnI σ hp (k.mono g).pb d, hc]; exact E_ret _ _ _ _
  cases hp : e.ph (Γ.name a m) with
  | none =>
    have z : vs = [] := pr.elim id fun ⟨_, x, _⟩ => by rw [hp] at x; cases x
    have hv : t.vals (Γ.name a m) = [] := by rw [c.vals, hp]; rfl
    have g : Grow e (setPh e (Γ.name a m) m []) := setPh_grow fun _ _ x => by rw [hp] at x; cases x
    have c1 := c.push g ⟨a, p, r.W, rfl, k.pb, k.hW, ec, fun n v x => by simp at x⟩
    rw [← hv, put_id] at c1
    exact push _ g rfl rfl (hv ▸ c1) (z ▸ put_self _ _ _) (z ▸ hv) fun G => ⟨_, by rw [E_bindI, if_pos ⟨hp, ready c k hi ec⟩]⟩
  | some y =>
    obtain ⟨m', V⟩ := y
    obtain ⟨rfl, ch⟩ := same_input c k hi ec hp
    have hv : t.vals (Γ.name a m') = V := by rw [c.vals, hp]; rfl
    have pre : vs <+: V := pr.elim (fun z => z ▸ List.nil_prefix) fun ⟨_, x, y⟩ => by cases hp.symm.trans x; exact y
    cases q : V[vs.length]? with
    | some v =>
      obtain ⟨φ, dφ, -, ev⟩ := ch _ _ q
      rw [← List.prefix_iff_eq_take.1 pre, d] at dφ
      cases dφ; subst ev
      exact ⟨e, t, Grow.refl, rfl, rfl, rfl, rfl, c, ent e V Grow.refl rfl hp q, fun G => by rw [val, hv, q]; exact E_ret _ _ _ _⟩
    | none =>
      obtain rfl : vs = V := pre.eq_of_length_le (List.getElem?_eq_none_iff.1 q)
      exact push e Grow.refl rfl rfl c hp hv fun G => ⟨_, by rw [E_bindI, if_neg fun x => by rw [hp] at x; cases x.1]⟩

end Frm.Ad.W
