import Frm.RunCall
namespace Frm.Run
open Skel Skel.Prog Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
variable {x0 : X} {e : ESt Pt Pb In Sl X O} {τ : Table HX HY} {t : SBox Pt In Sl X O}

theorem name_fst {a a' : Sl} {m m' : In} (h : Γ.name a m = Γ.name a' m') : a = a' := congrArg Prod.fst h
theorem name_once (o : Γ.once = true) (a : Sl) (m m' : In) : Γ.name a m = Γ.name a m' := by simp [Prg.name, o]
theorem name_free (o : ¬ Γ.once = true) {a a' : Sl} {m m' : In} (h : Γ.name a m = Γ.name a' m') : m = m' := by
  simp only [Prg.name, o] at h; exact Option.some.inj (congrArg Prod.snd h)
theorem same_input (c : Core Γ P x0 e τ t) {i a p W m m' V} (k : Ctx Γ P e i a p W m) (hi : P.cor i = false)
    (ec : Echoed Γ P t.log a W m) (b : e.ph (Γ.name a m) = some (m', V)) : m' = m ∧ ∀ n v, V[n]? = some v →
      ∃ φ, det τ (Γ.next a p m (V.take n)) = some (some φ) ∧ Rd (Γ.G a) φ ∧ v = φ (e.c.val x0) := by
  obtain ⟨a', p', W', nm, pb, w, ec', ch⟩ := c.bound _ _ _ b
  obtain rfl := name_fst nm
  obtain rfl : p' = p := Option.some.inj (pb.symm.trans k.pb)
  obtain rfl : W' = W := Option.some.inj (w.symm.trans k.hW)
  have : m' = m := by
    by_cases o : Γ.once = true
    · exact c.one i _ _ _ _ (ec' o i k.mem hi) (ec o i k.mem hi) (name_once o _ _ _)
    · exact (name_free o nm).symm
  subst this; exact ⟨rfl, ch⟩
theorem ready (c : Core Γ P x0 e τ t) {i a p W m} (k : Ctx Γ P e i a p W m) (hi : P.cor i = false)
    (ec : Echoed Γ P t.log a W m) : e.Ready Γ P a m := by
  refine ⟨p, W, k.pb, k.hW, ⟨W, k.ok, ?_⟩, i, hi, k.held⟩
  unfold Pol.Gate; split
  · next o => intro j hj h; obtain ⟨_, x, _⟩ := c.entry _ (ec o j hj h); exact x.appr
  · exact ⟨i, k.mem, hi, k.appr⟩

theorem Core.log (c : Core Γ P x0 e τ t) {i r v} (en : Entry Γ P x0 e τ (i, r, v))
    (mine : ∀ r' v', (i, r', v') ∈ t.log → nameR Γ r' = nameR Γ r → r'.lab.2.1 = r.lab.2.1) :
    Core Γ P x0 e τ { t with log := (i, r, v) :: t.log } where
  entry x m := by rcases List.mem_cons.1 m with rfl | m; exact en; exact c.entry x m
  bound nm m V h := (c.bound nm m V h).mono Grow.refl (TExt.refl _) fun _ h => List.mem_cons_of_mem _ h
  vals := c.vals
  allowed j r' h := let ⟨⟨v, a⟩, b⟩ := c.allowed j r' h
    ⟨⟨v, List.mem_cons_of_mem _ a⟩, fun k hk x => let ⟨v, a⟩ := b k hk x; ⟨v, List.mem_cons_of_mem _ a⟩⟩
  one j r1 v1 r2 v2 h1 h2 n := by
    rcases List.mem_cons.1 h1 with e1 | h1 <;> rcases List.mem_cons.1 h2 with e2 | h2
    · cases e1; cases e2; rfl
    · cases e1; exact (mine _ _ h2 n.symm).symm
    · cases e2; exact mine _ _ h1 n
    · exact c.one j _ _ _ _ h1 h2 n

noncomputable def setPh (e : ESt Pt Pb In Sl X O) (nm : Sl × Option In) (m : In) (V : List O) : ESt Pt Pb In Sl X O :=
  { e with ph := put e.ph nm (some (m, V)) }
theorem setPh_grow {nm m V} (h : ∀ m' V', e.ph nm = some (m', V') → m' = m ∧ V' <+: V) : Grow e (setPh e nm m V) :=
  ⟨CExt.refl _, fun _ h => h, fun _ h => h, fun nm' m' V' k => by
    by_cases c : nm' = nm
    · subst c; obtain ⟨rfl, p⟩ := h _ _ k; exact ⟨V, put_self _ _ _, p⟩
    · exact ⟨V', (put_ne _ _ c).trans k, List.prefix_refl _⟩⟩
theorem Core.push (c : Core Γ P x0 e τ t) {nm m V} (g : Grow e (setPh e nm m V)) (b : Bound Γ P x0 e τ t.log nm m V) :
    Core Γ P x0 (setPh e nm m V) τ { t with vals := put t.vals nm V } where
  entry x h := (c.entry x h).mono g
  bound nm' m' V' h := by
    by_cases k : nm' = nm
    · subst k; cases (put_self e.ph nm' _).symm.trans h; exact b.mono g (TExt.refl _) fun _ h => h
    · exact (c.bound nm' m' V' ((put_ne e.ph _ k).symm.trans h)).mono g (TExt.refl _) fun _ h => h
  vals nm' := by
    by_cases k : nm' = nm
    · subst k; simp [setPh, put_self]
    · simp only [setPh, put_ne _ _ k]; exact c.vals nm'
  allowed := c.allowed
  one := c.one

theorem E_bindI (σ : S.σ) (a m G) : (iadv Γ P B uY S (e, (σ, τ)) (.inl (.bind a m))).E G =
    if e.ph (Γ.name a m) = none ∧ e.Ready Γ P a m then G (.inl (.bit true), (setPh e (Γ.name a m) m [], (σ, τ)))
    else G (.inl (.bit false), (e, (σ, τ))) := by
  rw [E_net]; simp only [eNet, exec]; split <;> exact E_ret _ _ _ _
theorem E_opnI (σ : S.σ) {a m vs p φ} (h : e.ph (Γ.name a m) = some (m, vs)) (pb : pubs e.c (Γ.G a) = some p)
    (d : det τ (Γ.next a p m vs) = some (some φ)) (G) : (iadv Γ P B uY S (e, (σ, τ)) (.inl (.opn a m))).E G =
    G (.inl (.val (some (φ (e.c.val B.x0)))), (setPh e (Γ.name a m) m (vs ++ [φ (e.c.val B.x0)]), (σ, τ))) := by
  rw [E_net]; simp only [eNet, exec, h, pb]
  rw [E_run_map, E_inR (fun τ => (σ, τ)) (par_r uY S σ), E_det d]; rfl

theorem E_value (σ : S.σ) (c : Core Γ P B.x0 e τ t) {i a p m vs r} (k : Ctx Γ P e i a p r.W m) (hi : P.cor i = false)
    (st : StepR Γ τ a p r.W m vs r) (ec : Echoed Γ P t.log a r.W m) (pr : Pre Γ e a m vs) (rd : Rd (Γ.G a) r.fn) :
    ∃ e' t', Grow e e' ∧ e'.c = e.c ∧ e'.appr = e.appr ∧ t'.log = t.log ∧ t'.allowed = t.allowed ∧ Core Γ P B.x0 e' τ t' ∧
      Entry Γ P B.x0 e' τ (i, r, r.fn (e.c.val B.x0)) ∧
      ∀ G, ((value Γ t r).run (iadv Γ P B uY S) (e, (σ, τ))).E G = G ((r.fn (e.c.val B.x0), t'), (e', (σ, τ))) := by
  obtain ⟨lab, -, hG, d⟩ := st
  have l1 : r.lab.1 = a := by rw [lab]
  have l2 : r.lab.2.1 = m := by rw [lab]
  have l3 : r.lab.2.2 = vs.length + 1 := by rw [lab]
  have ent : ∀ e' V, Grow e e' → e'.c = e.c → e'.ph (Γ.name a m) = some (m, V) → V[vs.length]? = some (r.fn (e.c.val B.x0)) →
      Entry Γ P B.x0 e' τ (i, r, r.fn (e.c.val B.x0)) := fun e' V g hc hp hv =>
    ⟨p, by dsimp only; rw [l1, l2]; exact k.mono g, by rw [hc], .inr ⟨V, vs.length, l3, by
      dsimp only [nameR]; rw [l1, l2]; exact hp, hv, by dsimp only; rw [l1]; exact hG, by dsimp only; rw [hG]; exact rd⟩⟩
  have val : ∀ G, ((value Γ t r).run (iadv Γ P B uY S) (e, (σ, τ))).E G = ((match (t.vals (Γ.name a m))[vs.length]? with
      | some v => .ret (v, t)
      | none => .ask (.inl (.bind a m)) fun _ => .ask (.inl (.opn a m)) fun x => match x with
        | .inl (.val (some v)) => .ret (v, { t with vals := put t.vals (Γ.name a m) (t.vals (Γ.name a m) ++ [v]) })
        | _ => Prog.fail : IP Pt Pb In Sl O HX HY A C _).run (iadv Γ P B uY S) (e, (σ, τ))).E G := fun G => by
    unfold value; rw [l3, l1, l2]; rfl
  have push : ∀ e1, Grow e e1 → e1.c = e.c → e1.appr = e.appr → Core Γ P B.x0 e1 τ t → e1.ph (Γ.name a m) = some (m, vs) →
      t.vals (Γ.name a m) = vs → (∀ G, ∃ b, (iadv Γ P B uY S (e, (σ, τ)) (.inl (.bind a m))).E G = G (b, (e1, (σ, τ)))) →
      ∃ e' t', Grow e e' ∧ e'.c = e.c ∧ e'.appr = e.appr ∧ t'.log = t.log ∧ t'.allowed = t.allowed ∧ Core Γ P B.x0 e' τ t' ∧
      Entry Γ P B.x0 e' τ (i, r, r.fn (e.c.val B.x0)) ∧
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

structure Sent (i : Pt) (r : Rq Pt In Sl X O) (s s' : IS Γ S) : Prop where
  core : Core Γ P B.x0 s'.2.1 s'.2.2.2 s'.1
  g : Grow s.2.1 s'.2.1
  ap : s'.2.1.appr = s.2.1.appr
  x : TExt s.2.2.2 s'.2.2.2
  log : s'.1.log = s.1.log ∨ ∃ v, s'.1.log = (i, r, v) :: s.1.log
theorem sim_opn (hB : B.Reads) {i nm p m vs r} {s : IS Γ S} (c : Core Γ P B.x0 s.2.1 s.2.2.2 s.1) (hi : P.cor i = false)
    (w : Waits Γ P s.2.1 s.2.2.2 s.1.log i nm p m vs r) (mine : ∀ r' v, (i, r', v) ∈ s.1.log → nameR Γ r' = nm → r'.lab.2.1 = m) :
    Sim Γ P B uY S (opn i r) s fun _ s' => Sent (P := P) (B := B) i r s s' := by
  refine Sim.ask (Q := fun _ s' => Sent (P := P) (B := B) i r s s') (fun f f' h _ => ?_) fun _ _ q => Sim.ret q
  obtain ⟨t, e, σ, τ⟩ := s
  obtain ⟨a, rfl, k, w⟩ := w
  unfold rs; rw [E_hon, E_impl]
  simp only [bHon, box, impl]
  split
  · next adm =>
    rw [E_run_map, E_run_bind]
    refine all_le Γ P B uY S i t τ r.G e σ _ _ fun b e' σ' q => ?_
    have c' := c.mono q.g q.x q.ph
    cases b with
    | false => simp only [Bool.false_eq_true, if_false, E_ret]; exact h _ (t, (e', (σ', τ))) ⟨c', q.g, q.ap, q.x, .inl rfl⟩
    | true =>
      simp only [if_true]
      rw [E_run_map]
      rcases w with ⟨o, er, -⟩ | ⟨st, ec, pr⟩
      · have lab : r.lab = (a, m, 0) := by rw [er]; rfl
        have : value (A := A) (C := C) Γ t r = .ret (Γ.o0, t) := by unfold value; rw [lab]
        rw [this, E_ret, show r.fn (e'.c.val B.x0) = Γ.o0 by rw [er]; rfl]
        refine h _ ({ t with log := (i, r, Γ.o0) :: t.log }, (e', (σ', τ))) ⟨c'.log ⟨p, ?_, ?_, .inl ⟨o, ?_⟩⟩ ?_, q.g, q.ap, q.x, .inr ⟨_, rfl⟩⟩
        · dsimp only; rw [lab]; exact k.mono q.g
        · dsimp only; rw [er]; rfl
        · dsimp only; rw [lab]; exact er
        · intro r' v' x y; rw [lab]; exact mine r' v' x (by rw [y, nameR, lab])
      · obtain ⟨e2, t2, g, hc, ha, hl, hw, c2, en, ev⟩ := E_value (uY := uY) σ' c' (k.mono q.g) hi st ec (pr.mono q.g)
          (st.2.2.1 ▸ hB _ _ adm.2.2.2)
        rw [ev]
        have := h (.inl (.bit true)) ({ t2 with log := (i, r, r.fn (e'.c.val B.x0)) :: t2.log }, (e2, (σ', τ)))
          ⟨c2.log en fun r' v' x y => by rw [st.1]; exact mine r' v' (hl ▸ x) (by rw [y, nameR, st.1]),
           q.g.trans g, ha.trans q.ap, q.x, .inr ⟨_, by rw [hl]⟩⟩
        simpa only [rs, hc, hl, hw] using this
  · rw [E_ret, E_ret]; exact h _ (t, (e, (σ, τ))) ⟨c, Grow.refl, rfl, TExt.refl _, .inl rfl⟩

end Frm.Run
