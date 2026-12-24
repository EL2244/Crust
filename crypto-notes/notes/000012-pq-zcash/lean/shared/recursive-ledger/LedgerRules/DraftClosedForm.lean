import LedgerRules.RunFamilyWorld
/-! Join to the code: draft in closed form. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable (P : Par) (lt : Term → Term → Bool)
def spI (ks : Acct → PK Term) (d : Draft Term) (y : Acct × Note Term) (i : Nat) : Itm :=
  (⟨true, y.2, coD d.ck (4 * i + 4), none⟩, (ks y.1).bl, n2 0 0, y.1.2, d.hd.coin == 0 && y.2.cm (symOps lt) == d.gr)
def ouI (d : Draft Term) (y : Term × Nat × Term) (i : Nat) : Itm := let psi := H DomainTagNumber.pad [d.rho, coD d.ck (4 * i + 2)]
  (⟨false, ⟨y.1, psi, H DomainTagNumber.rcm [y.2.2, psi], .ofNat y.2.1⟩, coD d.ck (4 * i + 1), none⟩, coD d.ck (4 * i + 3), coD d.ck (4 * i + 2), 0, false)
structure Drafted (ks : Acct → PK Term) (q : Req (Note Term) Term) (z : Term) (carry : Option Term) (d : Draft Term) : Prop where
  ck : ∃ l, d.ck = H DomainTagNumber.ck ((ks (0, 0)).hk :: z :: l)
  au : d.au = (ks (0, 0)).au ∧ d.tr = coD d.ck 0 ∧ d.rc = none ∧ d.chg = q.chg
  acts : ∃ fold : Term × Nat × Term → Bool, d.acts = (q.ins.zipIdx.map fun y => some (spI lt ks d y.1 y.2)) ++
    (q.outs.zipIdx.map fun y => if fold y.1 then none else some (ouI d y.1 y.2)) ∧
    d.hd.n = uu (q.ins.length + (q.outs.filter (!fold ·)).length) ∧ 0 < q.ins.length + (q.outs.filter (!fold ·)).length
  len : q.ins.length + q.outs.length ≤ P.maxN
  nd : (q.ins.map (·.2.cm (symOps lt))).Nodup
  coin : d.hd.coin = q.ext.coin
  hd : d.hd.vbal = ofInt q.pub ∧ d.hd.branch = P.branch ∧ d.hd.till = uu q.ext.till ∧ d.hd.memo = q.memo ∧ d.hd.As = [] ∧ (P.win = 0 → d.x1 = 0 - 1)
  rho : d.rho = carry.getD (H DomainTagNumber.r [d.tr, d.gr])
  gr : if carry.isSome then d.gr = n2 0 0 else if d.hd.coin = 0 then ∃ y ∈ q.ins, y.2.cm (symOps lt) = d.gr else d.gr = H DomainTagNumber.u [.num d.hd.coin]
variable {P lt}
theorem insBy_perm {α : Type} (f : α → Term) (x : α) : ∀ l : List α, (insBy (symOps lt) f x l).Perm (x :: l)
  | [] => .refl _
  | y :: l => by
    unfold insBy; split
    · exact ((insBy_perm f x l).cons y).trans (.swap _ _ _)
    · exact .refl _
theorem srt_perm {α : Type} (f : α → Term) : ∀ l : List α, (l.foldr (insBy (symOps lt) f) []).Perm l
  | [] => .refl _ | x :: l => (insBy_perm f x _).trans ((srt_perm f l).cons x)
theorem insW_mem {x y : Term} : ∀ {l}, y ∈ insW (symOps lt) x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insW]
  | a :: l => by unfold insW; split <;> simp [insW_mem (l := l), or_left_comm]
theorem sortW_mem {y : Term} : ∀ {l}, y ∈ sortW (symOps lt) l ↔ y ∈ l
  | [] => by simp [sortW]
  | a :: l => by have := sortW_mem (y := y) (l := l); simp only [sortW] at this; simp [sortW, insW_mem, this]
theorem draft_ok (on : ∀ c, P.off c = false) {live ks x q z carry ln d} (h : draft (symOps lt) P live ks x q z [] carry ln = some d) :
    Drafted P lt ks q z carry d ∧ d.hd.lane = ln := by
  simp only [draft, bind, Option.bind_eq_some_iff, guard, pure, u, on, Bool.false_eq_true, if_false, List.map_nil, List.append_nil,
    List.length_nil, Nat.add_zero] at h
  obtain ⟨_, g, h⟩ := h
  have g := guard_some g
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g
  have g1 := g.1.1.1.1.1.1.1.1.2; have g2 := g.1.1.1.1.1.1.1.2; have g3 := g.1.1.1.1.1.2
  rcases ite_some h with ⟨b, h⟩ | ⟨b, h⟩
  · simp only [Option.bind_some, Option.some.injEq] at h; subst h
    refine ⟨⟨⟨_, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, g1⟩, g2, g3, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun e => if_pos (.inl e)⟩, rfl, (if_pos b).mpr rfl⟩, rfl⟩
  rcases ite_some h with ⟨c, h⟩ | ⟨c, h⟩ <;> simp only [Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq] at h
  · obtain ⟨gr, e, rfl⟩ := h
    refine ⟨⟨⟨_, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, g1⟩, g2, g3, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun e => if_pos (.inl e)⟩, rfl, (if_neg b).mpr ((if_pos c).mpr ?_)⟩, rfl⟩
    first | exact List.mem_map.1 (sortW_mem.1 (List.mem_of_head? e)) | exact List.mem_map.1 (List.mem_of_head? e)
          | exact let ⟨y, a, b⟩ := Option.map_eq_some_iff.1 e; ⟨y, List.mem_of_head? a, b⟩
  · subst h
    refine ⟨⟨⟨_, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, g1⟩, g2, g3, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun e => if_pos (.inl e)⟩, rfl, (if_neg b).mpr ((if_neg c).mpr (if_neg c))⟩, rfl⟩
/-- one party's cells, by close or by part -/
structure Run (P : Par) (lt) (ks q z carry d) (ord : List Nat) (od : Term) (tf hf : Bool) (s : U) (ow : Bool) (p : Plan Term) : Prop where
  D : Drafted P lt ks q z carry d
  pm : ord.Perm (List.range d.acts.length)
  own : Own P lt p
  lay : Lay P p (coC d.ck od) (tauOf tf (coC d.ck od)) d.au d.x1 s ow (if hf then some (d.chg, coC d.ck od 0, d.w, d.cap) else none) d.hd.n.toNat (wire d ord)
  tf : tf = true → ∀ y ∈ wire d ord, y.1.sp = false
  dr : p.dr.rho = d.rho ∧ p.dr.tr = d.tr ∧ p.dr.gr = d.gr ∧ p.q.hd.coin = d.hd.coin
theorem run_close (hP : P.Ok) {low live ks x q z ln d ord p} (a : draft (symOps lt) P live ks x q z [] none ln = some d)
    (b : d.close (symOps lt) P box low ord = some p) : (∀ p' ∈ [p, p.shut (symOps lt)], Run P lt ks q z none d ord (ordT d ord)
      ((wire d ord).all fun y => y.1.vr.isNone && !y.1.sp) true (low (coC d.ck (ordT d ord) 1) - d.hd.vbal) (d.hd.coin == 0) p') ∧
      p.q.lo = 0 ∧ p.nw = true ∧ p.q.hd = { d.hd with As := p.q.hd.As } := by
  obtain ⟨pm, e, f, lo, nw, o, L⟩ := close_lay P lt b; have D := (draft_ok hP.on a).1
  rw [D.au.2.2.1] at L
  have R : Run P lt ks q z none d ord _ _ true _ _ p := ⟨D, pm, o, L, fun t y m => by simpa using (Bool.and_eq_true _ _ ▸ List.all_eq_true.1 t y m :).2,
    by rw [e, f]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  refine ⟨fun p' m => ?_, lo, nw, f⟩
  rcases List.mem_cons.1 m with rfl | m
  · exact R
  · obtain rfl := List.mem_singleton.1 m; exact ⟨D, pm, o, ⟨L.cells, L.q, L.hx⟩, R.tf, R.dr⟩
theorem fm_eq {α β : Type} (f : α → Option β) : ∀ l : List α, (l.filter fun i => (f i).isSome).map f = (l.filterMap f).map some
  | [] => rfl | a :: l => by cases e : f a <;> simp [e, fm_eq f l]
theorem fm_range {β : Type} (L : List (Option β)) : (List.range L.length).filterMap (fun i => (L[i]?).join) = L.filterMap id := by
  have : (List.range L.length).map (fun i => (L[i]?).join) = L := List.ext_getElem (by simp) fun i a b => by simp [b]
  conv => rhs; rw [← this, List.filterMap_map]
  rfl
theorem fm_fold {α β : Type} (fold : α → Bool) (g : α × Nat → β) : ∀ (l : List α) (k),
    (((l.zipIdx k).map fun y => if fold y.1 then none else some (g y)).filterMap id).length = (l.filter (!fold ·)).length
  | [], _ => rfl | a :: l, k => by have := fm_fold fold g l (k + 1); cases e : fold a <;> simp_all
def widx (d : Draft Term) (ord : List Nat) : List Nat := ord.filter fun i => ((d.acts[i]?).join).isSome
variable {ks : Acct → PK Term} {q : Req (Note Term) Term} {z : Term} {carry : Option Term} {d : Draft Term} {ord : List Nat}
  (hP : P.Ok) (D : Drafted P lt ks q z carry d) (pm : ord.Perm (List.range d.acts.length))
include hP D pm
theorem wire_len : d.hd.n = uu (wire d ord).length ∧ 0 < (wire d ord).length ∧ (wire d ord).length < 2 ^ 16 ∧ (widx d ord).length = (wire d ord).length := by
  obtain ⟨fold, a, n, p⟩ := D.acts
  have : (wire d ord).length = q.ins.length + (q.outs.filter (!fold ·)).length := by
    rw [wire, (pm.filterMap _).length_eq, fm_range, a, List.filterMap_append, List.length_append, fm_fold fold fun y => ouI d y.1 y.2]
    simp [List.filterMap_map, Function.comp_def]
  have l := List.length_filter_le (!fold ·) q.outs; have := D.len; have := hP.sum.2
  exact ⟨by rw [n]; congr 1; omega, by omega, by omega, by simpa [widx, wire] using congrArg List.length (fm_eq (fun i => (d.acts[i]?).join) ord)⟩
/-- the action at a wire position -/
theorem wire_at {t : Nat} {a : Itm} (e : (wire d ord)[t]? = some a) : ∃ i, (widx d ord)[t]? = some i ∧ i < 2 ^ 16 ∧
    ((∃ y, q.ins[i]? = some y ∧ a = spI lt ks d y i) ∨ q.ins.length ≤ i ∧ ∃ y ∈ q.outs, a = ouI d y (i - q.ins.length)) := by
  have := congrArg (·[t]?) (fm_eq (fun i => (d.acts[i]?).join) ord)
  simp only [List.getElem?_map, show ord.filterMap _ = wire d ord from rfl, e, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨i, e1, e2⟩ := this
  obtain ⟨fold, ac, _⟩ := D.acts
  have m := List.mem_range.1 (pm.mem_iff.1 (List.mem_filter.1 (List.mem_of_getElem? e1)).1)
  have := D.len; have := hP.sum.2
  rw [ac] at e2 m; simp only [List.length_append, List.length_map, List.length_zipIdx] at m
  refine ⟨i, e1, by omega, ?_⟩
  by_cases c : i < q.ins.length
  · rw [List.getElem?_append_left (by simpa using c)] at e2
    simp [c] at e2; exact .inl ⟨q.ins[i], by simp [c], e2.symm⟩
  · rw [List.getElem?_append_right (by simpa using c)] at e2
    have c' : i - q.ins.length < q.outs.length := by omega
    simp [c'] at e2; exact .inr ⟨by omega, _, List.getElem_mem c', e2.2.symm⟩
theorem widx_inj {t u i : Nat} (a : (widx d ord)[t]? = some i) (b : (widx d ord)[u]? = some i) : t = u :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 ((pm.nodup_iff.2 List.nodup_range).filter _)).1 (a.trans b.symm)
theorem clr_one {t u : Nat} {a b : Itm} (x : (wire d ord)[t]? = some a) (y : (wire d ord)[u]? = some b) (ca : a.2.2.2.2 = true) (cb : b.2.2.2.2 = true) : t = u := by
  obtain ⟨i, e, _, ⟨v, p, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := wire_at hP D pm x
  case inr => cases ca
  obtain ⟨j, f, _, ⟨w, s, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := wire_at hP D pm y
  case inr => cases cb
  simp only [spI, Bool.and_eq_true, beq_iff_eq] at ca cb
  have : i = j := (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 p).1) D.nd).1 (by simp [p, s, ca.2, cb.2])
  exact widx_inj hP D pm e (this ▸ f)
theorem clr_some (b : ¬carry.isSome) (c : d.hd.coin = 0) : ∃ a ∈ wire d ord, a.2.2.2.2 = true := by
  have g := D.gr; rw [if_neg b, if_pos c] at g
  obtain ⟨y, m, e⟩ := g
  obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
  obtain ⟨fold, ac, _⟩ := D.acts
  refine ⟨spI lt ks d q.ins[i] i, List.mem_filterMap.2 ⟨i, pm.mem_iff.2 (by rw [ac]; simp; omega), ?_⟩, by simp [spI, c, e]⟩
  rw [ac, List.getElem?_append_left (by simpa using l)]; simp [l]
end LedgerRules.Priv.PlanLayout
