import LedgerRules.SmallSetOrders
import LedgerRules.AdaptiveLabelPlay
import LedgerRules.SortUnseenMerges
/-! The local clause Loc for the cores whose documents lead with txids. -/
set_option linter.unusedVariables false
namespace LedgerRules.Law
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.TwoOrders.BlindTight LedgerRules.Criterion.UnseenMerges LedgerRules.Priv List
inductive DSub (e : Doc Term) : Doc Term → Prop
  | rfl : DSub e e | l {a} (b) : DSub e a → DSub e (.cons a b) | r (a) {b} : DSub e b → DSub e (.cons a b)
theorem DSub.words {e d} (h : DSub e d) : e.words ⊆ d.words := by
  induction h with | rfl => exact Subset.refl _ | l _ _ i => exact subset_append_of_subset_left _ i | r _ _ i => exact subset_append_of_subset_right _ i
theorem DSub.list {e d l} (h : DSub e d) (m : d ∈ l) : DSub e (.list l) := by
  induction m with | head => exact .l _ h | tail _ _ i => exact .r _ i
theorem DSub.trans {a b c} (x : DSub a b) (y : DSub b c) : DSub a c := by induction y with | rfl => exact x | l _ _ i => exact .l _ i | r _ _ i => exact .r _ i
theorem DSub.pr {S : Term → Term → Prop} {e' d'} (h : DSub e' d') : ∀ {d}, PR S d d' → ∃ e, DSub e d ∧ PR S e e' := by
  induction h with
  | rfl => exact fun p => ⟨_, .rfl, p⟩
  | l _ _ i => intro _ p; cases p with | cons a _ => exact let ⟨e, x, y⟩ := i a; ⟨e, .l _ x, y⟩
  | r _ _ i => intro _ p; cases p with | cons _ a => exact let ⟨e, x, y⟩ := i a; ⟨e, .r _ x, y⟩
abbrev o0 : Ops Term := symOps fun _ _ => false
/-- for each history row in a witness that the coalition wrote: the tag it is compared with -/
def RdK (P : Par) (d : Doc Term) (x : Term) : Prop := ∃ a b ls w r, d = .cons a b ∧ DSub (dWit (.v ls w)) a ∧ r ∈ w.hist ∧
  x = rowNf o0 P r
theorem rowNf_nat {A B} [DecidableEq A] [DecidableEq B] {o : Ops A} {o' : Ops B} {f} (h : OH o o' f) (P r) : rowNf o' P (r.map (fn f)) = f (rowNf o P r) := by
  simp only [rowNf, nfOf, Row.map, zero_nat h, getD_hom, bits_path, map_id]
  rw [show f ((val o).H _ _) = _ from h.hom.H _ _]; simp only [map_cons, map_nil]
  rw [show f (val o).z = _ from h.hom.z, show f ((val o).n _) = _ from h.hom.n _]; rfl
theorem rdOk_K (P) : RdOk (RdK P) := ⟨fun x ⟨_, _, _, _, _, e, s, _⟩ => (by cases e; cases s), fun S d d' y u p ⟨a', b', ls, w, r, e, s, m, k⟩ => by
  subst e; cases p with | cons p0 _ =>
  obtain ⟨e, s1, p⟩ := s.pr p0
  obtain ⟨z, x, rfl⟩ := lift_doc u.flip mapW dWit n_wit (fun a b => (Laws.wit a b).1) p.c2flip
  cases z <;> cases x
  obtain ⟨r, m0, rfl⟩ := mem_map.1 m
  have m := mem_map_of_mem (f := Row.map (fn W2.r)) m0
  change DSub (dWit (.v _ (VWit.map (fn W2.r) _))) _ at s1
  subst k
  · refine ⟨_, ⟨_, _, _, _, _, rfl, s1, m, rfl⟩, ?_⟩
    rw [rowNf_nat (oh_l u.flip _), rowNf_nat (oh_r (lt := fun _ _ => false) u.flip fun _ _ _ _ _ _ => rfl)]; exact Cl.flip (rowNf (Criterion.ops2 (S := flip S) fun _ _ => false) P r).2⟩
theorem rdOk_nil : RdOk fun _ _ => False := ⟨fun _ => id, fun _ _ _ _ _ _ => False.elim⟩
def noOffer (x : List Ev) : Bool := x.all fun | .offer .. => false | _ => true
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {D : Design}
theorem kinds {c : Core Term} {E} : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → ∀ m ∈ ms, ∃ e ∈ w.ev, TwoOrders.kindM m = TwoOrders.kindE e.req
  | [], _, _ => nofun
  | m :: ms, w, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, a, s⟩ := Option.bind_eq_some_iff.1 r; obtain ⟨e, _, p, _, t⟩ := TwoOrders.step_said s
    rw [p]; exact forall_mem_cons.2 ⟨⟨e, .head _, t.kind⟩, fun n h => let ⟨e, x, y⟩ := kinds ms a n h; ⟨e, .tail _ x, y⟩⟩
theorem calm_kind {x} (h : PaymentKeys.calm x = true) (e) (m : e ∈ x) : TwoOrders.kindE e.req ≠ 11 ∧ TwoOrders.kindE e.req ≠ 13 ∧ TwoOrders.kindE e.req ≠ 14 := by
  have := all_eq_true.1 h e m
  cases e with
  | block _ _ _ _ _ b => cases b; cases this; simp [TwoOrders.kindE, Ev.req]
  | absorb _ _ _ b => cases b; cases this; simp [TwoOrders.kindE, Ev.req]
  | offer => cases this
  | _ => simp [TwoOrders.kindE, Ev.req]
theorem offer_kind {x} (h : noOffer x = true) (e) (m : e ∈ x) : TwoOrders.kindE e.req ≠ 14 := by
  have := all_eq_true.1 h e m
  cases e with
  | block _ _ _ _ _ b => cases b <;> simp [TwoOrders.kindE, Ev.req]
  | absorb _ _ _ b => cases b <;> simp [TwoOrders.kindE, Ev.req]
  | offer => cases this
  | _ => simp [TwoOrders.kindE, Ev.req]
theorem pS_lt (lt lt') : pS lt P = pS lt' P := by krfl
theorem bS_lt (lt lt') : bS lt P = bS lt' P := by unfold bS; rw [pS_lt lt lt']
theorem te_lt {lt i e d s} (lt') (h : TE lt P i e d s) : TE lt' P i e d s := by
  cases h <;> (try rw [pS_lt lt lt']) <;> (try rw [bS_lt lt lt']) <;> first | exact .unseen | exact .none _ | exact .no | (constructor <;> assumption)
theorem pr_eq {a b : Doc Term} : PR (C2 Eq) a b ↔ a = b := ⟨fun h => (h.mono fun _ _ _ _ => c2_eq).eq, fun h => h ▸ pr_refl fun _ _ => .base rfl⟩
/-- a play of the games' core and its image; J: inputs that stand for a refused unsorted block -/
structure GP (J : Doc Term → Prop) (u : KP P two R accts roles) (p : Play D accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  len : p.ms.length = u.ms.length ∧ p.w.view.length = u.ms.length
  inp : ∀ (k : Nat) a b, u.ms[k]? = some a → p.ms[k]? = some b → TI u.lt P a.input b.input ∧ ¬ J a.input ∨
    J a.input ∧ ∃ t c st, a.input = .tup 3 [t, dBlk (RefuseUnsorted.junk :: c), st] ∧ b.input = .tup 3 [t, bS u.lt P c, st]
  ent : ∀ (k : Nat) e d, u.x[k]? = some e → p.w.view.reverse[k]? = some d → TE u.lt P (Criterion.inp u k) e (Criterion.ent u k) d ∧ ¬ J (Criterion.inp u k) ∨
    J (Criterion.inp u k) ∧ ∃ t c st, Criterion.inp u k = .tup 3 [t, dBlk (RefuseUnsorted.junk :: c), st] ∧ Criterion.ent u k = .list [t, dBlk (RefuseUnsorted.junk :: c)] ∧ d = .list [t, bS u.lt P c]
variable {J J' : Doc Term → Prop} {u v : KP P two R accts roles} {p q : Play D accts roles}
theorem jinj {t c st t' c' st'} (e : Doc.tup 3 [t, dBlk (RefuseUnsorted.junk :: c), st] = .tup 3 [t', dBlk (RefuseUnsorted.junk :: c'), st']) : t = t' ∧ c = c' ∧ st = st' := by
  simp only [Doc.tup, Doc.list, Doc.cons.injEq] at e; exact ⟨e.2.1, (cons.inj (RefuseUnsorted.blk_inj e.2.2.1)).2, e.2.2.2.1⟩
theorem GP.back (a : GP J u p) (b : GP J' v q) (x : v.x = u.x) (n : v.ms.map Move.input = u.ms.map Move.input) (j : ∀ i ∈ u.ms.map Move.input, J i ↔ J' i)
    (w : ∀ l, StrictTotal l → v.w.view.map (·.wire l) = u.w.view.map (·.wire l)) :
    q.ms.map Move.input = p.ms.map Move.input ∧ ∀ l, StrictTotal l → q.w.view.map (·.wire l) = p.w.view.map (·.wire l) := by
  have ln : v.ms.length = u.ms.length := by simpa using congrArg length n
  refine ⟨ext_getElem (by simp [a.len.1, b.len.1, ln]) fun k h h' => ?_, fun l t => reverse_inj.1 (ext_getElem (by simp [a.len.2, b.len.2, ln]) fun k h h' => ?_)⟩
  · simp only [length_map] at h h'; simp only [getElem_map]
    have k1 : k < u.ms.length := a.len.1 ▸ h'; have k2 : k < v.ms.length := ln ▸ k1
    have e : v.ms[k].input = u.ms[k].input := by simpa [k1, k2] using congrArg (·[k]?) n
    have j := j _ (mem_map_of_mem (getElem_mem k1))
    have A := a.inp k _ _ (getElem?_eq_getElem k1) (getElem?_eq_getElem h'); have B := b.inp k _ _ (getElem?_eq_getElem k2) (getElem?_eq_getElem h)
    rw [e] at B
    rcases A with A | ⟨A, _, _, _, a1, a2⟩ <;> rcases B with B | ⟨B, _, _, _, b1, b2⟩
    · exact pr_eq.1 ((ti_iff B.1 A.1).1 (pr_eq.2 rfl))
    · exact absurd (j.2 B) A.2
    · exact absurd (j.1 A) B.2
    · obtain ⟨rfl, rfl, rfl⟩ := jinj (a1.symm.trans b1); rw [a2, b2, bS_lt v.lt u.lt]
  · simp only [← map_reverse, length_map] at h h'; simp only [← map_reverse, getElem_map]
    have k1 : k < u.ms.length := by simpa [a.len.2] using h'
    have k2 : k < v.ms.length := ln ▸ k1
    have e : Criterion.inp v k = Criterion.inp u k := by rw [Criterion.inp, n]; rfl
    have j := j _ (mem_of_getElem? (RigidEntries.inp_get k1))
    obtain ⟨ev, y⟩ : ∃ ev, u.x[k]? = some ev := ⟨_, getElem?_eq_getElem (lens.1 ▸ k1)⟩
    have A := a.ent k _ _ y (getElem?_eq_getElem h'); have B := b.ent k _ _ (x ▸ y) (getElem?_eq_getElem h)
    have kv := kind k2 (x ▸ y)
    rw [e] at B kv
    rcases A with A | ⟨A, _, _, _, a1, _, a2⟩ <;> rcases B with B | ⟨B, _, _, _, b1, _, b2⟩
    · refine pr_eq.1 ((te_any t (fun _ _ _ _ r s => by rw [c2_eq r, c2_eq s]) (te_lt l B.1) (te_lt l A.1) kv (kind k1 y) (pr_eq.2 rfl)).1 (pr_eq.2 ?_))
      have := congrArg (fun z => z.reverse.getD k .nil) (w l t)
      simp only [← map_reverse] at this
      exact (getD_hom (Doc.wire l) _ k .nil).symm.trans (this.trans (getD_hom (Doc.wire l) _ k .nil))
    · exact absurd (j.2 B) A.2
    · exact absurd (j.1 A) B.2
    · obtain ⟨rfl, rfl, rfl⟩ := jinj (a1.symm.trans b1); rw [a2, b2, bS_lt v.lt u.lt]
theorem seen_in {i} (m : i ∈ p.ms.map Move.input) : i.words ⊆ (p.seen 1).words := (DSub.l _ (DSub.rfl.list (mem_append_left _ m))).words
theorem seen_out {d} (m : d ∈ p.w.view.tail) : d.words ⊆ (p.seen 1).words := fun _ h =>
  (DSub.r _ (DSub.rfl.list (mem_map_of_mem (drop_one ▸ m)))).words (mem_wire.2 h)
theorem seen_eq (n : q.ms.map Move.input = p.ms.map Move.input) (w : q.w.view.map (·.wire q.lt) = p.w.view.map (·.wire q.lt))
    (g : ∀ a ∈ (p.seen 1).words, ∀ b ∈ (p.seen 1).words, q.lt a b = p.lt a b) : q.seen 1 = p.seen 1 := by
  rw [Play.seen, Play.seen, n, map_drop, w, ← map_drop, drop_one, map_congr_left fun d m => wire_congr fun a x b y => g a (seen_out m x) b (seen_out m y)]
variable {Q : Term → Prop} {lt l0 : Term → Term → Bool}
theorem pq_of (g : TwoOrders.Agree Q l0 lt) {k} (h : DQ Q (pS l0 P k)) : PQ (symOps l0) lt P Q k :=
  have s := dq_pack.1 (dq_pS.1 h); ⟨fun y m => ⟨dq_w.1 (dq_cons.1 (dq_dl.1 h y m)).1, (s y m).1⟩, fun y m z n => g _ _ (s y m).2 (s z n).2⟩
theorem bq_of {b} (h : DQ Q (bS l0 P b)) : BQ Q b := fun y m => let ⟨k, a, c⟩ := mem_flatten.1 m; (dq_body.1 (dq_pack.1 (dq_dl.1 (dq_bS.1 h) k a) y c).1).2.2
theorem GP.rerun (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (a : GP J u p) (nd : noDisk p.x = true) (t : StrictTotal lt) (g : TwoOrders.Agree Q u.lt lt)
    (hw : DQ Q (p.seen 1)) (hq : PaymentKeys.calm p.x = true ∨ ∀ x, RdK P (p.seen 1) x → Q x) (ho : P.pend = false ∨ noOffer p.x = true) :
    ∃ v : KP P two R accts roles, v.lt = lt ∧ v.act = u.act ∧ v.x = u.x ∧ v.ms.map Move.input = u.ms.map Move.input ∧
      (∀ mde, fair mde v.w = fair mde u.w) ∧ ∀ l, StrictTotal l → v.w.view.map (·.wire l) = u.w.view.map (·.wire l) := by
  rw [a.ev.1] at nd hq ho
  refine rerunQ hP hv hl u nd t g (fun ⟨e, d⟩ m => ?_) fun m h => ?_
  · obtain ⟨k, m⟩ := mem_iff_getElem?.1 m; rw [getElem?_tail] at m; obtain ⟨m1, m2⟩ := getElem?_zip_eq_some.1 m
    have l1 : u.w.ev.length = u.ms.length := by simpa [Play.x] using (lens (p := u)).1
    have l2 := (lens (p := u)).2; have l3 := a.len.2; have k1 := (List.getElem?_eq_some_iff.1 m2).1
    obtain ⟨s, z⟩ : ∃ s, p.w.view[k + 1]? = some s := ⟨_, getElem?_eq_getElem (by omega)⟩
    have w : DQ Q s := fun x y => hw x (seen_out (mem_of_getElem? (getElem?_tail.trans z)) y)
    have rv : ∀ {α} {l : List α}, l.length = u.ms.length → l.reverse[u.ms.length - 1 - (k + 1)]? = l[k + 1]? := fun e => by
      rw [getElem?_reverse (by omega)]; congr 1; omega
    have A := a.ent _ e s ((rv l1).trans m1) ((rv l3).trans z)
    rw [show Criterion.ent u _ = d by rw [Criterion.ent, getD_eq_getElem?_getD, rv l2, m2]; rfl] at A
    generalize Criterion.inp u _ = i at A
    show CD _ e d; unfold CD; split
    · rintro _ _ _ y _ rfl
      rcases A with ⟨A, _⟩ | ⟨_, _, _, _, _, A, _⟩
      · generalize hd : Doc.cons _ _ = d at A; cases A with
        | same h => exact h.elim
        | send => cases (Laws.pack ..).1 (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj hd).2).2).2).1
                  exact pq_of g (dq_cons.1 (dq_cons.1 (dq_cons.1 (dq_cons.1 w).2).2).2).1
        | _ => cases hd
      · cases A
    · rintro _ _ y _ rfl
      rcases A with ⟨A, _⟩ | ⟨_, _, _, _, _, A, _⟩
      · generalize hd : Doc.list _ = d at A; cases A with
        | same h => exact h.elim
        | mine => cases RefuseUnsorted.blk_inj (a := y) (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj hd).2).2).1
                  exact fun k m => pq_of g (dq_dl.1 (dq_cons.1 (dq_cons.1 (dq_cons.1 w).2).2).1 k m)
      · cases A
    · trivial
  · obtain ⟨e, me, ke⟩ := kinds u.ms.reverse (by rw [reverse_reverse]; exact u.ok) m (mem_reverse.2 h)
    have me : e ∈ u.x := mem_reverse.2 me
    rcases hq with hq | hq
    · have := ke ▸ calm_kind hq e me
      cases m <;> first | trivial | simp [TwoOrders.kindM] at this
    obtain ⟨k, h⟩ := mem_iff_getElem?.1 h
    obtain ⟨n, z⟩ : ∃ n, p.ms[k]? = some n := ⟨_, getElem?_eq_getElem (a.len.1 ▸ (List.getElem?_eq_some_iff.1 h).1)⟩
    have A := a.inp k _ _ h z; have mi := mem_map_of_mem (f := Move.input) (mem_of_getElem? z); generalize n.input = s at A mi
    have w : DQ Q s := fun x y => hw x (seen_in mi y)
    have cs : ∀ st, DSub (docSteps (c := design P two R Term (symOps u.lt)) st) s → CS (parK (symOps u.lt) lt Q P two R) st := fun st y f x m => by
      have y : DSub (dWit x) s := DSub.trans (DSub.list (by exact .r _ (.r _ (.l _ .rfl))) (mem_map_of_mem m)) y
      cases x with
      | v ls x =>
        intro sh r mr
        have rd := fun z k => hq z ⟨_, _, ls, x, r, rfl, y.list (mem_append_left _ mi), mr, k⟩
        have ws := ((dq_vw.1 (dq_tup.1 (fun z k => w z (y.words k)) _ (.tail _ (.head _)))).2.2.2 r mr).1
        have : ∀ i < 2, Q (r.ws.getD i (zero (symOps u.lt))) := fun i b => by
          rw [getD_eq_getElem?_getD]; cases e : r.ws[i]? with
          | none => have := List.getElem?_eq_none_iff.1 e; have := sh r mr; omega
          | some y => exact ws y (mem_of_getElem? e)
        exact ⟨this 0 (by decide), this 1 (by decide), rd _ rfl⟩
      | _ => trivial
    cases m with
    | answer _ _ _ st =>
      rcases A with ⟨A, _⟩ | ⟨_, _, _, _, A, _⟩
      · generalize hd : Move.input _ = d at A; cases A with
        | same => exact cs st (hd ▸ .r _ (.r _ (.l _ .rfl)))
        | _ => cases hd
      · cases A
    | forge _ b st =>
      rcases A with ⟨A, _⟩ | ⟨_, _, c, _, A, rfl⟩
      · generalize hd : Move.input _ = d at A; cases A with
        | same h => exact absurd hd.symm (h _).1
        | forge =>
          have hd := Doc.cons.inj (Doc.cons.inj (Doc.cons.inj hd).2).2
          cases RefuseUnsorted.blk_inj (a := b) hd.1
          exact ⟨cs st ((Doc.cons.inj hd.2).1 ▸ .r _ (.r _ (.r _ (.l _ .rfl)))), bq_of (dq_tup.1 w _ (.tail _ (.head _)))⟩
        | _ => cases hd
      · have hd := Doc.cons.inj (Doc.cons.inj (Doc.cons.inj A).2).2
        cases RefuseUnsorted.blk_inj (a := b) hd.1
        refine ⟨cs st ((Doc.cons.inj hd.2).1 ▸ .r _ (.r _ (.r _ (.l _ .rfl)))), fun y m => ?_⟩
        cases m with | head => nofun | tail _ m => exact bq_of (dq_tup.1 w _ (.tail _ (.head _))) y m
    | offer b st =>
      rcases A with ⟨A, _⟩ | ⟨_, _, _, _, A, _⟩
      · generalize hd : Move.input _ = d at A; cases A with
        | same h => exact absurd hd.symm (h _).2
        | offer =>
          have hd := Doc.cons.inj (Doc.cons.inj hd).2
          cases (Laws.pack b _).1 hd.1
          refine ⟨cs st ((Doc.cons.inj hd.2).1 ▸ .r _ (.r _ (.l _ .rfl))), pq_of g (dq_tup.1 w _ (.head _)), ho.resolve_right fun n => ?_⟩
          exact offer_kind n e me ke.symm
        | _ => cases hd
      · cases A
    | _ => trivial
end LedgerRules.Law
