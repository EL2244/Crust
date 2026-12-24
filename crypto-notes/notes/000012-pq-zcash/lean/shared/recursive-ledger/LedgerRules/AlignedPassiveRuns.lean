import LedgerRules.AlignedWideRuns
import LedgerRules.PassivePrivacy
/-! Without hostile moves the aligned clause, step by step, gives whole runs and the literal first clause of PrivOn. -/
set_option linter.unusedVariables false
namespace LedgerRules.Criterion
def allPre (B : List Ev → Bool) (x : List Ev) : Bool := (List.range (x.length + 1)).all fun n => B (x.take n)
namespace UnseenPacks
open TwoOrders LedgerRules.ChainCircuits List LedgerRules.Priv.TallyMatch PaymentKeys
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p q : KP P two R accts roles}
abbrev pre (p : KP P two R accts roles) {n u} (a : Upto p n u) : KP P two R accts roles := ⟨p.lt, p.ord, p.ms.take n, u, a⟩
theorem find_take {α β} {f : α → Option β} {x : List α} {n} (h : ∀ j b, n ≤ j → x[j]? = some b → f b = none) : (x.take n).findSome? f = x.findSome? f := by
  conv => rhs; rw [← take_append_drop n x, findSome?_append, (findSome?_eq_none_iff (l := x.drop n)).2 fun b m => by
    obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; rw [getElem?_drop] at m; exact h _ b (by omega) m]
  simp
theorem find_congr {α β} {f g : α → Option β} : ∀ {x : List α}, (∀ b ∈ x, f b = g b) → x.findSome? f = x.findSome? g
  | [], _ => rfl | a :: _, h => by rw [findSome?_cons, findSome?_cons, h a (.head _), find_congr fun b m => h b (.tail _ m)]
/-- the shape of an event does not read later events -/
theorem stable {p0 : KP P two R accts roles} (G : inPlain p.x = true) (G0 : inPlain p0.x = true) (F : Forms p0) {n} (e0 : p0.x = p.x.take n) {k : Nat} {e}
    (x : p0.x[k]? = some e) : shEnt roles p0.x e = shEnt roles p.x e := by
  have g := pl_of G
  have up : ∀ {j : Nat} {b}, p0.x[j]? = some b → j < n ∧ p.x[j]? = some b := fun h => by
    rw [e0, getElem?_take] at h; split at h; exact ⟨‹_›, h⟩; cases h
  have pl : ∀ {r a pl}, Shut p0 r a pl → shPlan p0.x r = shPlan p.x r ∧ shHk p0.x r = shHk p.x r := fun {r _ _} s => by
    obtain ⟨_, _, _, _, _, _, _, _, _, I⟩ := F.plan _ _ _ s
    obtain ⟨⟨_, a⟩, b⟩ := I.ev
    obtain ⟨i, a⟩ := mem_iff_getElem?.1 a; obtain ⟨i', b⟩ := mem_iff_getElem?.1 b
    have o : shOrd p0.x r = shOrd p.x r := by
      unfold shOrd; rw [e0, find_take fun j c l h => ?_]
      split; split
      · cases beq_iff_eq.1 ‹_›; have := uniq g h (up b).2 rfl rfl; have := (up b).1; omega
      all_goals rfl
    refine ⟨?_, funext fun t => ?_⟩
    · unfold shPlan; rw [o, e0, find_take fun j c l h => ?_]
      split; split
      · cases beq_iff_eq.1 ‹_›; have := uniq g h (up a).2 rfl rfl; have := (up a).1; omega
      all_goals rfl
    · unfold shHk; rw [e0, find_take fun j c l h => ?_]
      split; split
      · cases beq_iff_eq.1 ‹_›; have := uniq g h (up a).2 rfl rfl; have := (up a).1; omega
      all_goals rfl
  obtain ⟨u, m, w, a⟩ := at_ex (up x).2
  have pk : ∀ v, v < u.packs.length → shPack p0.x v = shPack p.x v := fun v lv => by
    unfold shPack; rw [← find_take (x := p.x) (n := n) fun j c l h => ?_, ← e0, find_congr fun b mb => ?_]
    · split
      · cases (plain_ev G0 mb :); obtain ⟨i, mb⟩ := mem_iff_getElem?.1 mb
        obtain ⟨_, _, _, _, _, _, s, _⟩ := F.ver i _ _ _ _ _ ⟨_, _, mb⟩
        rw [(pl s).1]; unfold packD; rw [(pl s).2]
      · rfl
    · split; split
      · cases beq_iff_eq.1 ‹_›; obtain ⟨u', _, _, a'⟩ := at_ex h
        have := ((a'.ix g).2.1 rfl).1; have := (Upto.le a.pre a'.pre (by have := (up x).1; omega)).packs.length_le; omega
      all_goals rfl
  have pks : ∀ {vs : List Nat} {ks}, vs.mapM u.pack? = some ks → vs.map (shPack p0.x) = vs.map (shPack p.x) := fun h => map_congr_left fun v m => pk v (by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (mapM_all.2 (congrArg Option.isSome h) v m); exact (List.getElem?_eq_some_iff.1 (pack?_iff.1 e)).1)
  have D := a.did g; have E := F.ent k e x
  generalize sk w = s, ent p k = d at D
  cases D with
  | send l => simp only [shEnt, pk _ l]
  | mine _ h | agg _ h => simp only [shEnt, pks h]
  | @credit _ i => cases i <;> rfl
  | @note i => cases i with
    | out => obtain ⟨⟨_, _, s⟩, _⟩ := E; simp only [shEnt, shOut, pl s]
    | _ => rfl
  | _ => rfl
theorem loose_calm {C} : ∀ {x : List Ev}, (∀ v l, .offer v l ∉ x) → (∀ v, mixed x v = false) ∧ loose C x = true
  | [], _ => ⟨fun _ => rfl, rfl⟩
  | e :: x, h => by
    have i := loose_calm (C := C) (x := x) fun v l m => h v l (.tail _ m)
    have : mixed x = fun _ => false := funext i.1
    cases e <;> first | exact absurd (.head _) (h _ _) | simp [mixed, loose, looseE, i.2, this]
theorem tx_pre {k u m v e} (a : At p k u m v e) (G : inPlain (pre p a.post).x = true) (F : Forms (pre p a.post)) {j i : Nat} {b w} (l : j < k)
    (x : (pre p a.post).x[j]? = some b) (h : (aggArgs b)[i]? = some w) (pr : proved (pre p a.post).x w = true) :
    (pre p a.pre).x[j]? = some b ∧ proved (pre p a.pre).x w = true ∧ txD (pre p a.pre) w = txD (pre p a.post) w := by
  have lu : u.ev.length = k := by have := (lens (p := pre p a.pre)).1; have := a.lt; simp [Play.x] at *; omega
  have dn : ∀ {j : Nat} {b}, j < k → (pre p a.post).x[j]? = some b → (pre p a.pre).x[j]? = some b := fun l x => by
    simp only [Play.x, a.ev.2.1, reverse_cons] at x ⊢; rwa [getElem?_append_left (by simpa [lu] using l)] at x
  obtain ⟨_, _, _, _, _, vr⟩ := ver_of G pr
  have lt := rd_lt F (arg_of G x h) vr
  obtain ⟨_, _, vr⟩ := vr; have vr := dn (by omega) vr
  refine ⟨dn l x, any_eq_true.2 ⟨_, mem_of_getElem? vr, beq_self_eq_true w⟩, ?_⟩
  obtain ⟨_, _, z, c⟩ := at_ex vr
  have := Nat.lt_of_lt_of_le ((c.ix fun e m => pl_of G e (a.le.1.ev.subset m)).2.1 rfl).2 c.le.2.packs.length_le
  unfold txD World.pack?; rw [show v.packs[w]? = u.packs[w]? from (pre_get a.le.1.packs (getElem?_eq_getElem this)).trans (getElem?_eq_getElem this).symm]
variable {g : CoreLeakView.Dial} {B : List Ev → Bool} (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (ow : P.own = false) (t : Twins P two R g .fresh B)
  (cl : ∀ x, B x = true → allPre inPlain x = true)
include hP hv hl ow t cl
theorem chain (gp : p.good .fresh B = true) (gq : q.good .fresh B = true) (l : LeakEq (shapeM roles p.x) (shapeM roles q.x))
    (hin : ∀ k < p.ms.length, ∀ T, (∀ j < k, ∀ e, p.x[j]? = some e → ordEv e = true → LR (C2 T) (PaymentKeys.ow (ent p j)) (PaymentKeys.ow (ent q j))) → PR (C2 T) (inp p k) (inp q k)) :
    ∀ k ≤ p.ms.length, ∃ (r : KP P two R accts roles) (u : _) (a : Upto p k u) (u' : _) (a' : Upto r k u'), r.act = q.act ∧ r.ms.map Move.input = q.ms.map Move.input ∧
      OEq p.lt r.lt ((pre p a).seen 0) ((pre r a').seen 0) ∧ Al (pre p a) (pre r a') 0 := by
  obtain ⟨π, bj, ln, dm⟩ := shape_inv l; rw [lens.1, lens.1] at ln
  have gd : ∀ {p : KP P two R accts roles} {k u m v e} (a : At p k u m v e), p.good .fresh B = true → (pre p a.post).good .any inPlain = true ∧ loose roles v.ev = true ∧
      inPlain p.x = true := fun {p k u m v e} a h => by
    simp only [Play.good, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    have c := all_eq_true.1 (cl _ h.2)
    refine ⟨⟨⟨⟨fair_le a.le.2 (fairAny h.1.1.1), any_eq_false.2 fun e m => any_eq_false.1 h.1.1.2 e (a.le.2.ev.subset m)⟩,
        named_sub h.1.2 fun _ u => .inl (mem_of_mem_take u)⟩, ?_⟩,
      (loose_calm fun _ _ m => nomatch all_eq_true.1 (t.cls _ h.2).1 _ (mem_reverse.2 (a.le.2.ev.subset m))).2, take_length (l := p.x) ▸ c _ (mem_range.2 (Nat.lt_succ_self _))⟩
    rw [Play.x, RigidEntries.take_x a]; exact c _ (mem_range.2 (by have := a.lt; rw [lens.1]; omega))
  intro k; induction k with
  | zero =>
    obtain ⟨r, e, b, c⟩ := t.ex _ _ q gq p.lt p.ord
    exact fun _ => ⟨r, _, rfl, _, rfl, b, c, (e ▸ oeq_refl : OEq p.lt r.lt (.cons .nil .nil) (.cons .nil .nil)), nofun⟩
  | succ k ih =>
    intro lk
    obtain ⟨r, u0, a0, u0', a0', ac, ip, oe, al⟩ := ih (by omega)
    have lr : r.ms.length = q.ms.length := by simpa using congrArg length ip
    obtain ⟨u, m, v, e, a⟩ := at_of (p := p) (k := k) lk; obtain ⟨u', m', v', e', a'⟩ := at_of (p := r) (k := k) (by omega)
    cases a0.eq a.pre; cases a0'.eq a'.pre
    obtain ⟨rx, gr, -, ro⟩ := t.eq _ _ q r gq ac; replace gr := gr (named_of gq ip)
    obtain ⟨g1, l1, G⟩ := gd a gp; obtain ⟨g1', l1', G'⟩ := gd a' gr
    have F := (forms_K hP ow g1).1; have F' := (forms_K hP ow g1').1
    have G1 := (Bool.and_eq_true_iff.1 g1).2; have G1' := (Bool.and_eq_true_iff.1 g1').2
    obtain ⟨-, bu, od⟩ := oeq_iff.1 oe
    have z := (oeq_pr oe).mono (R' := C2 _) fun _ _ _ _ => .base
    unfold Al at al; generalize Z _ _ = S at bu od z al
    have en : ∀ {p : KP P two R accts roles} {u m v e} (a : At p k u m v e) j, j < k → ent (pre p a.pre) j = ent p j := fun a j l => by
      simp only [ent, a.view.2, getD_eq_getElem?_getD, getElem?_take, l, ite_true]
    have i1 : PR (C2 S) m.input m'.input := by
      rw [← inp_at a.mv, ← inp_at a'.mv, show inp r k = inp q k by rw [inp, ip, inp]]
      refine hin k lk S fun j lj b x o => ?_
      obtain ⟨b', x'⟩ : ∃ b', q.x[j]? = some b' := ⟨_, getElem?_eq_getElem (by rw [lens.1]; omega)⟩
      have w := seen_ow (j := j) z (by rw [lens.2]; simp; omega)
      rw [en a j lj, en a' j lj] at w
      cases o' : ordEv b' with
      | true => exact ro j b' x' o' ▸ w
      | false =>
        have Fq := (forms_K hP ow (mde := .fresh) (p := q) (Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 gq).1, rx ▸ G'⟩)).1
        have Fr := (forms_K hP ow (mde := .fresh) (p := r) (Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 gr).1, G'⟩)).1
        cases evM_of (dm j _ _ x x') <;> try (first | (cases o; done) | (cases o'; done))
        rename_i y; cases b' <;> try (first | (cases o'; done) | exact y.elim)
        have s := Fq.ent j _ x'; have s' := Fr.ent j _ (rx ▸ x')
        simp only [EntIs, show List.any _ _ = false from y, Bool.false_eq_true, ite_false] at s s'
        rwa [s, ← s']
    have z1 : PR (C2 S) ((pre p a.post).seen 1) ((pre r a'.post).seen 1) := by
      simp only [Play.seen, take_add_one, a.mv, a'.mv, a.view.1, a'.view.1, map_append, append_nil, drop_one, tail_cons, drop_zero, pr_cons, pr_list] at z ⊢
      exact ⟨z.1.app (lr_cons.2 ⟨i1, lr_nil⟩), z.2⟩
    have e1 := oeq_of bu od z1
    have c := cx_of hP hv hl ow g1 g1' l1 l1' bj (fun j b b' x x' => by
      rw [stable G G1 F (RigidEntries.take_x a) x, stable G' G1' F' (RigidEntries.take_x a') x', rx]
      have tk : ∀ {l : List Ev} {b}, (l.take (k + 1))[j]? = some b → l[j]? = some b := fun h => by rw [getElem?_take] at h; split at h; exact h; cases h
      exact dm j _ _ (tk (RigidEntries.take_x a ▸ x)) (rx ▸ tk (RigidEntries.take_x a' ▸ x'))) e1 fun j lj b b' i w w' x x' h h' s s' y my _ _ o => by
        have lj : j < k := by simp at lj; omega
        obtain ⟨c1, c2, c3⟩ := tx_pre a G1 F lj x h s; obtain ⟨d1, d2, d3⟩ := tx_pre a' G1' F' lj x' h' s'
        exact al j (by simp; omega) _ _ i w w' c1 d1 h h' c2 d2 y (c3 ▸ d3 ▸ my) _ _ (o.mono fun s t => (pr_iff.1 z1).2 (s, t))
    obtain ⟨⟨lt, o, ms, w, ok⟩, b1, b2, b3, -, b5, b6⟩ := c.step hP hv hl e1
    obtain ⟨s, rfl, c1, c2⟩ := t.ex _ _ q gq lt o
    obtain ⟨_, _, y, _, d⟩ := at_of (p := s) (k := k) (by have : s.ms.length = q.ms.length := by simpa using congrArg length c2
                                                          omega)
    have i3 : (s.ms.take (k + 1)).map Move.input = ms.map Move.input := by rw [map_take, c2, ← ip, ← map_take]; exact b3.symm
    obtain rfl : w = y := run_det (design_wire _ P two R) ms.reverse (s.ms.take (k + 1)).reverse (by rw [reverse_reverse]; exact ok) (by rw [reverse_reverse]; exact d.post)
      (by rw [reverse_inj.1 (b2.trans ((RigidEntries.take_x a').trans (rx ▸ (t.eq _ _ q s gq c1).1 ▸ (RigidEntries.take_x d).symm)))])
      (by rw [map_reverse, map_reverse, map_take, show s.ms.map Move.disk = r.ms.map Move.disk from congrArg Prod.snd (c1.trans ac.symm), ← map_take]
          exact congrArg (reverse ·.2) b1) (by rw [map_reverse, map_reverse, i3])
    have sn : (pre s d.post).seen 0 = Play.seen (⟨s.lt, o, ms, w, ok⟩ : KP P two R accts roles) 0 := by simp only [Play.seen, i3]
    exact ⟨s, _, a.post, _, d.post, c1, c2, sn ▸ b5, by unfold Al; rw [sn]; exact b6⟩
theorem whole_al (gp : p.good .fresh B = true) (gq : q.good .fresh B = true) (l : LeakEq (shapeM roles p.x) (shapeM roles q.x))
    (hin : ∀ k < p.ms.length, ∀ T, (∀ j < k, ∀ e, p.x[j]? = some e → ordEv e = true → LR (C2 T) (PaymentKeys.ow (ent p j)) (PaymentKeys.ow (ent q j))) → PR (C2 T) (inp p k) (inp q k)) :
    ∃ r : KP P two R accts roles, r.act = q.act ∧ r.x = q.x ∧ r.good .fresh B = true ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ Al p r 0 := by
  obtain ⟨r, u, a, u', a', b, c, d⟩ := chain hP hv hl ow t cl gp gq l hin _ (Nat.le_refl _)
  obtain ⟨_, _, ln, _⟩ := shape_inv l; rw [lens.1, lens.1] at ln
  have lr : p.ms.length = r.ms.length := ln.trans (by simpa using congrArg length c.symm)
  have k : ∀ {p : KP P two R accts roles} {n u} (a : Upto p n u), n = p.ms.length → pre p a = p := fun {p _ _} a e => by
    subst e; cases a.eq pre_all; cases p; simp only [pre, take_length]
  rw [k a rfl, k a' lr] at d
  exact ⟨r, b, (t.eq _ _ q r gq b).1, (t.eq _ _ q r gq b).2.1 (named_of gq c), d⟩
omit hP hl ow cl in
theorem hin_of (gp : p.good .fresh B = true) {i} (i1 : i ≤ 1) (e : OEq p.lt q.lt (p.seen i) (q.seen i)) : ∀ k < p.ms.length, ∀ T,
    (∀ j < k, ∀ e, p.x[j]? = some e → ordEv e = true → LR (C2 T) (PaymentKeys.ow (ent p j)) (PaymentKeys.ow (ent q j))) → PR (C2 T) (inp p k) (inp q k) := fun j l T s => by
  have z := oeq_pr e; have g := seen_inp z; have c := t.cls _ (Bool.and_eq_true_iff.1 gp).2
  refine (g.2 j _ _ (RigidEntries.inp_get l) (RigidEntries.inp_get (by have := g.1; simp at this; omega))).mono fun x m y _ r => ?_
  have d := (((pkO_K (by rw [hv]; rfl) _ _ p c.1 c.2.1).2.2 j).2 x m).2
  obtain ⟨y', s⟩ := Cl.lift (S := fun a b => Z (p.seen i) (q.seen i) a b ∧ C2 T a b) (fun w ⟨j', l', ev, h1, h2, h3, h4⟩ => by
    obtain ⟨i', h3⟩ := List.mem_iff_getElem?.1 h3
    obtain ⟨w', h5, h6⟩ := (seen_ow z (by rw [lens.2]; omega)).get h3
    exact ⟨w', .base ⟨h6, (s j' l' ev h1 h2).2 i' _ _ h3 h5⟩⟩) d
  cases ((oeq_iff.1 e).2.1 _ _ _ _ (.base r) (s.mono fun _ _ h => .base h.1)).1 rfl
  exact s.mono fun _ _ h => h.2
theorem pas_K : PrivOn (design P two R) .fresh B shapeM ∧ Whole (design P two R) .fresh B shapeM :=
  have nd := fun {a C} {p : KP P two R a C} (g : p.good .fresh B = true) => calm_disk (t.cls _ (Bool.and_eq_true_iff.1 g).2).1
  ⟨fun a C p q g g' l => ⟨fun e => let ⟨r, x1, x2, x3, x4, _⟩ := whole_al hP hv hl ow t cl g g' l (hin_of hv t g (Nat.le_refl _) e); ⟨r, x1, x3, x2 ▸ l, x4⟩,
    admit_K hv a C p q (nd g) (nd g')⟩, fun _ _ p q g g' l n i i' =>
    let ⟨r, x1, x2, _, x4, _⟩ := whole_al hP hv hl ow t cl g g' l fun k lk _ _ => by
      rw [inp_at (getElem?_eq_getElem lk), inp_at (getElem?_eq_getElem (n ▸ lk)), i _ (getElem_mem _), i' _ (getElem_mem _)]; exact .nil
    ⟨r, x1, x2, x4⟩⟩
end LedgerRules.Criterion.UnseenPacks
#print axioms LedgerRules.Criterion.UnseenPacks.pas_K
