import LedgerRules.PaymentKeyOrigin
import LedgerRules.PrivacyCoalitionKnows
import LedgerRules.LiveDuty
/-! PkO for the recursive design, and what it gives for the inputs of two plays. -/
namespace LedgerRules.Criterion.PaymentKeys
open LedgerRules.ChainCircuits LedgerRules.Criterion.AccountWord
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles} {O : Term → Prop}
structure KI (p : KP P two R accts roles) (O : Term → Prop) (u : KW p) : Prop where
  kn : ∀ x ∈ u.K, Qo O x
  hk : u.hkeys = []
  plans : ∀ x, some x ∈ u.plans → PI (box.au (symOps p.lt) (.seed x.p)) x.plan
  packs : ∀ k, some k ∈ u.packs → (dPack k.pack).Cl (Qo O)
  inbox : ∀ y ∈ u.inbox, (Inert (Note.psi y.2.1) ∧ Inert (Note.rcm y.2.1)) ∧ acct p (Note.pk y.2.1) = some y.1
  bad : ∀ a ∈ u.bad, O (.seed a)
theorem acct_val {x a} (h : acct p x = some a) : a ∈ accts ∧ Val p (.pk a) x :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.1 (List.find?_some h :) ▸ .pk a⟩
theorem pk_ky {x a} (h : Val p (.pk a) x) : Ky x := by cases h; exact pk_ind (fun _ _ => .h) .num (.seed _) _
theorem pk_der {x a} (h : acct p x = some a) (s : O (.seed a.1)) : Der O x := by
  cases (acct_val h).2; exact pk_ind (fun g _ _ => .h g) .num (.base s) _
theorem one_ev {f : Ev → Bool} {x : List Ev} {j : Nat} {e} (h : x.all f = true) (m : x[j]? = some e) : [e].all f = true := by
  simp [List.all_eq_true.1 h e (List.mem_of_getElem? m)]
variable {j : Nat} {u v : KW p} {m e}
theorem at_cs (a : At p j u m v e) (ca : calm p.x = true) : ∃ w, v = World.emit w e (ent p j) ∧ Cs (env p) u w m.input e (ent p j) := by
  obtain ⟨w, e', d, rfl, c⟩ := step_ct fl_K a.step
  cases (List.cons.inj a.ev.2.1).1; cases (List.cons.inj a.view.1).1
  exact ⟨w, rfl, c (one_ev ca a.ev.1)⟩
theorem KI.note (i : KI p O u) {n h} (m : n ∈ madeBy u h) : Inert (Note.psi n) ∧ Inert (Note.rcm n) :=
  let ⟨r, x, a, _, b⟩ := mem_madeBy.1 m; (i.plans x (mem_plans.2 ⟨r, a⟩)).made _ n b
theorem KI.step (hv : P.vt.on = false) (a : At p j u m v e) (ca : calm p.x = true) (nh : noHk p.x = true)
    (o : ordEv e = true → ∀ x ∈ ow (ent p j), Ky x → O x) (i : KI p O u) : KI p O v := by
  obtain ⟨w, ev, c⟩ := at_cs a ca
  obtain ⟨G, I⟩ := Upto.inv (p := p) a.pre
  obtain ⟨w', _, d, _, _, _, ev', t, -⟩ := step_tr rfl (fun x y z => by
    subst z; have s := a.step; cases (ite_none s).2; cases (List.cons.inj a.ev.2.1).1; cases (one_ev ca a.ev.1)) a.step
  have kn : ∀ {d : Doc Term}, can (env p) u.K d = true → d.Cl (Qo O) := fun g x m => qo_der i.kn (der_of_known (can_iff.1 g x m))
  have nt : ∀ {n : Note Term}, Inert n.psi ∧ Inert n.rcm → Der O n.pk → (dNote n).Cl (Qo O) := fun g k => cl_note.2 ⟨fun _ => k, g.1.qo, g.2.qo⟩
  refine ⟨fun x mx => ?_, ev ▸ c.hk (one_ev nh a.ev.1) i.hk, fun x mx => ?_, fun k mk => ?_, fun y my => ?_, fun b mb => ?_⟩
  · have : x ∈ (ent p j).words ∨ x ∈ u.K := by
      subst ev'; cases (List.cons.inj a.view.1).1; exact (mem_emit.1 mx).imp_right fun z => t.K ▸ z
    refine this.elim (fun mx => (c.words x mx).elim (fun z k => .base (o z.1 x z.2 k)) fun z => ?_) (i.kn x)
    cases z with
    | rel _ _ z => exact z ▸ Inert.qo trivial
    | pack k z => exact i.packs _ k x z
    | owed k h z =>
      simp only [hostileKey, i.hk, List.contains_nil, Bool.false_or, Option.any_eq_true, List.contains_iff_mem] at h
      obtain ⟨b, h1, h2⟩ := h
      exact nt (i.note k) (pk_der h1 (i.bad _ h2)) x z
    | box k h s z => exact nt (i.inbox _ k).1 (pk_der (i.inbox _ k).2 (o h _ s (.seed _))) x z
    | @sig r y k h s z =>
      refine cl_sigs (P := Qo O) (fun g mg => ?_) x z
      obtain ⟨_, _, _, po⟩ := I.plan r y k
      cases tx : y.txid with
      | none => rw [po.idle tx] at mg; cases mg
      | some id =>
        obtain ⟨_, D, pr, _⟩ := po.press id tx
        obtain ⟨ss, sg, f⟩ := device_some pr.sign
        have mg := ((f g).1 mg).1
        cases (LedgerRules.ite_some sg).2
        split at mg
        · cases List.mem_singleton.1 mg
          refine ⟨fun ky => .base (o h _ (s ?_) ky), Inert.qo ih⟩
          have := (i.plans y (mem_plans.2 ⟨r, k⟩)).au (Option.isNone_iff_eq_none.1 ‹_›)
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (this ▸ .head _)))
        · cases mg
  · refine (t.plans x (by subst ev'; exact mx)).elim (i.plans x) fun z => ?_
    cases z with
    | born h _ _ _ me =>
      obtain ⟨_, h, z⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a1, a2⟩ := draft_di h1
      exact (Prod.mk.inj z).1 ▸ close_pi a1 (fun y my => by obtain ⟨_, _, rfl⟩ := me y (a2 ▸ my); trivial) h2
    | join k h _ z =>
      obtain ⟨pl, h, y⟩ := Option.map_eq_some_iff.1 (show Option.map (Plan.shut (symOps p.lt)) (Draft.close (symOps p.lt) P box _ _ _) = some _ from h)
      have b := i.plans _ k
      have g := close_pi (by exact b.dr) (by exact (cl_hd.1 b.hd).2.2) h
      rw [z, ← y]; exact ⟨⟨g.dr.1, g.dr.2.1, nofun, .inr rfl⟩, g.hd, g.cells, g.au⟩
    | press k _ y _ z => rw [y, z]; exact i.plans _ k
  · refine (t.packs k (by subst ev'; exact mk)).elim (i.packs k) fun z => ?_
    cases z with
    | prove x h =>
      obtain ⟨_, h, z⟩ := Option.map_eq_some_iff.1 h
      exact fun y my => ((i.plans _ x).prove hv h y ((Prod.mk.inj z).1 ▸ my)).qo
    | agg x h =>
      obtain ⟨_, h, z⟩ := Option.map_eq_some_iff.1 h
      have := aggQ (Q := Qo O) (fun _ _ => by exact Inert.qo ih) (List.forall_mem_map.2 fun y my => i.packs y (x y my)) h
      exact (Prod.mk.inj z).1 ▸ cl_pack.2 fun y my => cl_pack.1 this y (mem_sortOn.1 my)
    | offer h => exact kn h
    | serve h => cases h
  · exact (c.inbox y (by subst ev; exact my)).elim (i.inbox y) fun ⟨⟨_, z⟩, b⟩ => ⟨i.note z, b⟩
  · exact (c.bad b (by subst ev; exact mb)).elim (i.bad b) fun z => o z.1 _ z.2 (.seed _)
theorem ki_run (hv : P.vt.on = false) (ca : calm p.x = true) (nh : noHk p.x = true) (k) :
    ∀ j u, j ≤ k → j ≤ p.ms.length → Upto p j u → KI p (OW p k) u
  | 0, _, _, _, h => by cases h; exact ⟨nofun, rfl, nofun, nofun, nofun, nofun⟩
  | j + 1, _, a, b, h => by
    obtain ⟨u, m, v, e, t⟩ := at_of (k := j) b
    exact t.post.eq h ▸ (ki_run hv ca nh k j u (by omega) (by omega) t.pre).step hv t ca nh fun o x z y => ⟨j, a, e, t.ev.1, o, z, y.ne⟩
theorem ws_words : ∀ l : List Term, (Doc.ws l).words = l | [] => rfl | a :: l => congrArg (a :: ·) (ws_words l)
theorem ent_lt {j x} (m : x ∈ (ent p j).words) : j < p.ms.length := Nat.lt_of_not_le fun l => by
  rw [ent, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [(lens (p := p)).2] using l)] at m; cases m
theorem inp_nil {k} (l : p.ms.length ≤ k) : inp p k = .nil := by rw [inp, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using l)]; rfl
theorem pkO_K (hv : P.vt.on = false) : PkO P two R := fun _ _ p ca nh => by
  have two_ : ∀ k a x, Val p (.pk a) x → Der (fun y => ∃ j < k, y ∈ (ent p j).words) x → Der (OW p k) x := fun k a x v d =>
    qo_der (fun y ⟨j, l, m⟩ => by
      obtain ⟨u, _, w, _, t⟩ := at_of (ent_lt m)
      obtain ⟨_, z, _⟩ := at_cs t ca
      exact (ki_run hv ca nh k (j + 1) w l t.lt t.post).kn y (z ▸ mem_emit.2 (.inl m))) d (pk_ky v)
  refine ⟨(ki_run hv ca nh _ _ _ (Nat.le_refl _) (Nat.le_refl _) pre_all).hk, two_, fun k => ?_⟩
  by_cases l : k < p.ms.length
  · obtain ⟨u, m, v, e, t⟩ := at_of l
    obtain ⟨_, _, c⟩ := at_cs t ca
    obtain ⟨ws, z, f⟩ := c.inp
    have i : inp p k = m.input := by simp [inp, t.mv]
    refine ⟨⟨ws, i.trans z⟩, fun x mx => ?_⟩
    rw [i] at mx
    obtain ⟨a, h⟩ := Option.isSome_iff_exists.1 (f (one_ev nh t.ev.1) x (ws_words ws ▸ z ▸ mx))
    exact ⟨⟨a, acct_val h⟩, two_ k a x (acct_val h).2 ((der_of_known (input_known t.step x mx)).mono fun y my => .base (upto_K t.pre my))⟩
  · rw [inp_nil (Nat.le_of_not_lt l)]; exact ⟨⟨[], rfl⟩, nofun⟩
/-- Z: the matching by place; S: a matching that agrees with it on the ordered words. Then S holds of the inputs. -/
theorem inp_rel {Z S : Term → Term → Prop} (u : BiU Z) {k} (d : ∀ x ∈ (inp p k).words, Der (OW p k) x)
    (z : ∀ j < k, PR (C2 Z) ((ent p j).wire p.lt) ((ent q j).wire q.lt))
    (s : ∀ j < k, ∀ e, p.x[j]? = some e → ordEv e = true → LR (C2 S) (ow (ent p j)) (ow (ent q j)))
    (i : PR (C2 Z) (inp p k) (inp q k)) : PR (C2 S) (inp p k) (inp q k) := i.mono fun x mx y _ r => by
  obtain ⟨y', g⟩ := Cl.lift (S := fun a b => C2 Z a b ∧ C2 S a b) (fun a ⟨j, l, e, h, o, m, _⟩ => by
    obtain ⟨t, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨b, m', g⟩ := (s j l e h o).get m
    have := pr_ow (z j l); rw [ow_wire, ow_wire] at this
    exact ⟨b, .base ⟨this.2 t a b m m', g⟩⟩) (d x mx)
  cases (u _ _ _ _ r (g.mono fun _ _ h => h.1)).1 rfl
  exact g.mono fun _ _ h => h.2
theorem cl_eq {l a b} (h : Cl Eq l a b) : a = b := by induction h <;> simp_all
/-- equal ordered words, equal inputs -/
theorem inp_eq {Z : Term → Term → Prop} (u : BiU Z) {k} (d : ∀ x ∈ (inp p k).words, Der (OW p k) x)
    (z : ∀ j < k, PR (C2 Z) ((ent p j).wire p.lt) ((ent q j).wire q.lt))
    (s : ∀ j < k, ∀ e, p.x[j]? = some e → ordEv e = true → ow (ent p j) = ow (ent q j))
    (i : PR (C2 Z) (inp p k) (inp q k)) : inp p k = inp q k :=
  ((inp_rel (S := Eq) u d z (fun j l e h o => s j l e h o ▸ ⟨rfl, fun _ _ _ a b => .base (Option.some.inj (a.symm.trans b))⟩) i).mono
    fun _ _ _ _ => cl_eq).eq
end LedgerRules.Criterion.PaymentKeys
#print axioms LedgerRules.Criterion.PaymentKeys.pkO_K
