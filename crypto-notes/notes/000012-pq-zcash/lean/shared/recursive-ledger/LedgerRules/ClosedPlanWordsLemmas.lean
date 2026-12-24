import LedgerRules.PlanBirthLemmas
/-! Closed plans: wire places, cell words, what a txid makes. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.Own
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits List
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p : KP P Hs accts roles} (hP : P.Ok)
include hP
variable (g : Pl p) (nt : taped p.w = false)
include g nt
theorem made_by {r x n} (h : p.w.plan? r = some x) (cl : x.closed = true) {y : Head Term} (e : y.txid = x.plan.q.hd.m (symOps p.lt) P)
    (c : x.plan.q.chg (symOps p.lt) P = some n) : madeBy p.w y = (((wired x.plan).filter (!·.1.sp)).map (·.1.nt) ++ [atFee n y.fee] : List (Note Term)) := by
  obtain ⟨k, _, _, _, _, B⟩ := birth hP g nt h
  obtain ⟨_, _, _, C⟩ := B.cf cl
  have : plansOf p.w y.txid = [(x, r)] := by
    refine perm_singleton.1 ((perm_ext_iff_of_nodup ((planL_nodup _).filter _) (by simp)).2 fun ⟨x', r'⟩ => mem_plansOf.trans ?_)
    refine ⟨fun ⟨h', i⟩ => ?_, fun m => by cases mem_singleton.1 m; exact ⟨h, by rw [id_of hP pre_all h, cl, e]; rfl⟩⟩
    rw [id_of hP pre_all h', e] at i
    obtain ⟨cl', i⟩ := ite_some i
    obtain ⟨k', _, _, _, _, B'⟩ := birth hP g nt h'
    obtain ⟨_, _, _, C'⟩ := B'.cf cl'
    obtain ⟨_, a⟩ := B.key; obtain ⟨_, b⟩ := B'.key
    have := (b.symm.trans (C'.same hP C (Option.some.inj i))).trans a
    simp only [hT, Term.ofList, Term.h.injEq, Term.cons.injEq, Term.coin.injEq] at this
    obtain rfl : k' = k := by omega
    obtain ⟨_, a⟩ := B.ev; obtain ⟨_, b⟩ := B'.ev
    obtain rfl : r = r' := by injection a.symm.trans b with a; injection a
    cases h.symm.trans h'; exact .head _
  obtain ⟨n', c', _, _, _, l⟩ := C.chg hP
  cases c.symm.trans c'
  rw [madeBy, this, ← C.outs hP, flatMap_singleton]
  have : madeAll (KCo p) x.plan y.fee = (Plan.outs x.plan ++ [atFee n y.fee] : List (Note Term)) := by
    show (Plan.outs x.plan ++ map (atFee · y.fee) (x.plan.q.chg (symOps p.lt) P).toList : List (Note Term)) = _
    rw [c]; rfl
  exact (congrArg _ this).trans (dedup_self (C.nodup hP (n := atFee n y.fee) l))
omit hP g nt in
theorem Bn.note {r x k iq ck gr hks} (B : Bn p r x k iq ck gr hks) (h : p.w.plan? r = some x) {i : Nat} {n : Note Term} : noteAt p.w (.out r i) = some n ↔
    ∃ y, (y, i) ∈ bKept P x.req ∧ n = (bOu (symOps p.lt) P (ChainCircuits.coin (symOps p.lt) ck) gr (y, i)).1.nt := by
  have : ∀ (l : List (Term × Nat × Term)) (c : _ → Bool) (f : _ → Note Term), ((l.zipIdx.map fun y => if c y.1 then none else some (f y))[i]?).join = some n ↔
      ∃ y, (l[i]? = some y ∧ c y = false) ∧ n = f (y, i) := fun l c f => by
    rw [getElem?_map, getElem?_zipIdx]
    cases l[i]? with | none => simp | some y => cases e : c y <;> simp [e, eq_comm (a := n), and_assoc, -Prod.exists, -Prod.forall]
  rw [noteAt, h, Option.bind_some, B.al]; exact (this _ _ _).trans (exists_congr fun y => and_congr_left' (mem_kept (y := (y, i))).symm)
omit hP g nt in
theorem key_eq {k i x y} (a : KeyIs p k i x) (b : KeyIs p k i y) : x = y := by
  cases k with
  | some => exact a.2.1.fn b.2.1
  | none => obtain ⟨_, _, rfl, a⟩ := a; obtain ⟨_, _, e, b⟩ := b; cases e; exact Option.some.inj (a.symm.trans b)
omit hP g nt in
theorem fm_kept {β} {q : Req (Note Term) Term} {l : List β} {f : _ → β} (h : ∀ (i : Nat) y, q.outs[i]? = some y → l[i]? = some (f y)) :
    (kpOf P q).filterMap (l[·]?) = (bKept P q).map (f ·.1) := by
  rw [kpOf, filterMap_map, ← filterMap_eq_map]; exact filterMap_congr fun y m => h _ _ (mem_kept.1 m).1
theorem shapes_K : Shapes p := by
  rintro r q pl ⟨x, h, cl, rfl, rfl⟩
  obtain ⟨k, iq, ck, gr, hks, B⟩ := birth hP g nt h
  obtain ⟨ord, dg, ⟨od, J, eo⟩, C⟩ := B.cf cl
  obtain ⟨tip, ev⟩ := B.ev
  obtain ⟨n, c1, c2, c3, c4, c5⟩ := C.chg hP
  have kl : k < p.ms.length := lens.1 ▸ (List.getElem?_eq_some_iff.1 ev).1
  have ky := fun w m => keyIs (w := w) B.hk.1 fun e => (B.hk.2 _ _ kl pre_all w m e).1
  have il := B.ins.1; have bal := B.bal; have note := @B.note _ _ _ _ _ _ _ _ _ _ _ _ h; have bi := B.ins.2; have bo := B.outs.2; have hd := B.memo ▸ C.hd
  rw [B.oe] at ev
  generalize hv : (fun w => if (acct p w).isSome then 0 else hks.idxOf w + 1) = v at ev
  replace ky : ∀ w ∈ x.req.outs.map Prod.fst ++ [x.req.chg], KeyIs p (acct p w) (some (v w)) w := by subst hv; exact ky
  obtain ⟨rq, er⟩ : ∃ rq : Req (Note Term) Term, x.req = rq := ⟨_, rfl⟩
  rw [er] at ev ky il bal note bi bo hd eo C c2 c4
  have h1 : ∀ (i : Nat) y, rq.outs[i]? = some y → ((rq.outs.map Prod.fst ++ [rq.chg]).map v)[i]? = some (v y.1) := fun i y e => by
    rw [getElem?_map, getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 e).1), getElem?_map, e]; rfl
  have h2 : ((rq.outs.map Prod.fst ++ [rq.chg]).map v)[rq.outs.length]? = some (v rq.chg) := by simp
  generalize he : Ev.plan .. = e0 at ev
  have kp : kept P e0 = kpOf P rq := by
    subst he
    dsimp only [kept]
    erw [length_map, h2]
    generalize hs : (fun i : Nat => (_ : Bool) && _ == some (v rq.chg)) = sm
    have s : ∀ y ∈ rq.outs.zipIdx, sm y.2 = (y.1.1 == rq.chg) := fun y m => by
      have e := mem_zipIdx_iff_getElem?.1 m
      subst hs; dsimp only; erw [h1 _ _ e, getElem?_map, e]
      rw [Bool.eq_iff_iff]; simp only [Option.map_some, Option.any_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
      exact ⟨fun ⟨a, b⟩ => key_eq (a ▸ b ▸ ky _ (mem_append_left _ (mem_map_of_mem (mem_zip1 m)))) (ky _ (mem_append_right _ (.head _))), fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩
    have rg : range rq.outs.length = rq.outs.zipIdx.map (·.2) := by rw [zipIdx_map_snd, range_eq_range']
    have al : (range rq.outs.length).all sm = rq.outs.all (·.1 == rq.chg) := by
      rw [rg, all_map, ← zipIdx_map_fst 0 rq.outs, all_map, zipIdx_map_fst, Bool.eq_iff_iff, all_eq_true, all_eq_true]
      exact forall₂_congr fun y m => by rw [Function.comp, s y m]; rfl
    have em : iq.ins.isEmpty = rq.ins.isEmpty := by rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, ← length_eq_zero_iff, ← length_eq_zero_iff, ← il]; rfl
    rw [al, em, rg, filter_map]
    refine congrArg _ (filter_congr fun y m => ?_)
    have := congrFun hs y.2
    simp only [Function.comp, bFold, this, s y m, bal, map_map, Int.ofNat_le]; rfl
  have ly : Own.lay P p.x r = (rq.ins.length, kpOf P rq) := by
    unfold Own.lay; rw [find_one (mem_of_getElem? ev) fun b m s => ?_]
    · rw [← kp, ← he]; simp only [beq_self_eq_true, ite_true, Option.getD_some, ← il]; rfl
    · obtain ⟨j, u⟩ := getElem?_of_mem m
      split at s
      · split at s
        · cases beq_iff_eq.1 ‹_›; cases uniq g u ev rfl (he ▸ rfl); exact Option.some.inj (u.symm.trans ev)
        · cases s
      · cases s
  have rn_ : ∀ i, rn P p.x r i = (kpOf P rq).idxOf i := fun i => by rw [rn, ly]
  have fe : foldE P p.x e0 = .plan r x.p tip (iq.ins.map fun y => (y.1, ren P p.x y.2)) ((bKept P rq).map fun y => (acct p y.1.1, y.1.2.1, 0)) rq.pub (capOf P rq)
      (acct p rq.chg) r iq.len rq.ext (((bKept P rq).map (·.1.1) ++ [rq.chg]).map v) 0 true := by
    subst he
    rw [foldE, kp]
    erw [fm_kept (f := fun y => (acct p y.1, y.2.1, 0)) fun i y e => by rw [getElem?_map, e]; rfl, filterMap_append, fm_kept h1, length_map, filterMap_cons, h2]
    simp only [capOf, map_map, map_append, Function.comp_def]; rfl
  have ou : ∀ (t i : Nat) a j, ord[t]? = some (iq.ins.length + i) → (wired x.plan)[t]? = some (a, j) →
      ∃ y, (bKept P rq)[i]? = some y ∧ a = (bOu (symOps p.lt) P (coin (symOps p.lt) ck) gr y).1 := fun t i a j e w => by
    have il : rq.ins.length = iq.ins.length := il
    rcases C.at hP e w with ⟨y, b, _⟩ | ⟨i', y, l, b⟩
    · have := (List.getElem?_eq_some_iff.1 b).1; omega
    · obtain rfl : i = i' := by omega
      exact ⟨y, b⟩
  subst he
  refine ⟨k, ck, dg, hT DomainTagNumber.r [coin (symOps p.lt) ck 0, gr], _, ord, ⟨tip, _, _, _, _, _, _, _, _, ⟨_, _, _, ev⟩, rfl,
    ⟨⟨tip, _, _, _, mem_of_getElem? ev⟩, mem_map.2 ⟨_, J, by rw [eo, foldE, ly]; rfl⟩, tip, mem_map.2 ⟨_, mem_of_getElem? ev, fe⟩⟩, ?_, hd, (C.As hP).1,
    fun t i a j e w l => ?_, fun t i a j e w => ?_, fun i l => ?_, ⟨n, c1, c4, ?_, c5⟩, fun y n e c => made_by hP g nt h cl e c⟩,
    B.key, fun t i a j e w => ?_, fun _ _ => C.A hP, fun n' e => Option.some.inj (c1.symm.trans e) ▸ c3, C.perm.2.2, (C.As hP).2.1⟩
  · exact ⟨by rw [length_map, ← il]; exact C.perm.1, by rw [(C.get hP).1, length_map, (C.get hP).2.1], C.perm.2.1⟩
  · rcases C.at hP e w with ⟨y, b, s, s', rfl⟩ | ⟨i', y, l', _⟩
    · obtain ⟨m, b1, b2, b3, _⟩ := bi i _ b
      exact ⟨s, m, b2 ▸ b1, s' ▸ b3⟩
    · have il : rq.ins.length = iq.ins.length := il
      omega
  · obtain ⟨y, b, rfl⟩ := ou t i a j e w
    have l := (List.getElem?_eq_some_iff.1 b).1
    refine ⟨rfl, fun u z => ?_, _, get_map _ b, rfl, ?_⟩
    · obtain ⟨y', m, rfl⟩ := mem_map.1 (idxOf_lt_length_iff.1 (show (kpOf P rq).idxOf u < (kpOf P rq).length by rw [← rn_, z, kpOf, length_map]; exact l))
      cases b.symm.trans (z ▸ rn_ _ ▸ kept_at m); exact note.2 ⟨_, m, rfl⟩
    · rw [getElem?_map, getElem?_append_left (by simpa using l), getElem?_map, b]
      exact ky _ (mem_append_left _ (mem_map_of_mem (mem_of_getElem? (mem_kept.1 (mem_of_getElem? b)).1)))
  · refine Option.eq_none_iff_forall_ne_some.2 fun m u => ?_
    obtain ⟨y, m, _⟩ := note.1 u
    have := (List.getElem?_eq_some_iff.1 (kept_at m)).1
    rw [length_map, rn_] at l; exact absurd this (Nat.not_lt.2 l)
  · rw [getElem?_map, getElem?_append_right (by simp), c2]
    simpa using ky _ (mem_append_right _ (.head _))
  · obtain ⟨y, b, rfl⟩ := ou t i a j e w
    have u := (mem_kept.1 (mem_of_getElem? b)).1
    obtain ⟨z, _, _, b3⟩ := bo _ _ u
    exact ⟨y.2, Nat.lt_trans (List.getElem?_eq_some_iff.1 u).1 C.few, (rn_ _).trans (kept_idx b), bOu_psi hP, b3 ▸ rfl⟩
end LedgerRules.Criterion.PlanWorlds.ReadBack
