import LedgerRules.ChangeFoldIdeal
import LedgerRules.ClosedPlanWords
/-! Plans of either layout in closed form: the outputs kept, renumbered. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.ChainCircuits LedgerRules.Own List
theorem slot_some {k kp i j} (h : slot k kp i = some j) : i < k ∧ j = i ∨ k ≤ i ∧ i - k ∈ kp ∧ j = k + kp.idxOf (i - k) := by
  unfold slot at h; split at h
  · exact .inl ⟨‹_›, (Option.some.inj h).symm⟩
  · split at h <;> cases h; exact .inr ⟨by omega, ‹_›, rfl⟩
theorem slot_perm {k n} {kp ord : List Nat} (nd : kp.Nodup) (s : ∀ i ∈ kp, i < n) (h : ord.Perm (range (k + n))) :
    (ord.filterMap (slot k kp)).Perm (range (k + kp.length)) := by
  refine (perm_ext_iff_of_nodup ?_ nodup_range).2 fun j => ?_
  · refine pairwise_filterMap.2 ((h.nodup_iff.2 nodup_range).imp fun {a b} ne x u y v e => ne ?_)
    subst e
    rcases slot_some u with ⟨_, e⟩ | ⟨_, m, e⟩ <;> rcases slot_some v with ⟨_, e'⟩ | ⟨_, m', e'⟩ <;> try omega
    have := (getElem_idxOf (idxOf_lt_length_of_mem m)).symm.trans ((getElem_congr_idx (by omega)).trans (getElem_idxOf (idxOf_lt_length_of_mem m')))
    omega
  · simp only [mem_filterMap, h.mem_iff, mem_range]
    refine ⟨fun ⟨i, _, u⟩ => ?_, fun l => ?_⟩
    · rcases slot_some u with ⟨_, e⟩ | ⟨_, m, e⟩
      · omega
      · have := idxOf_lt_length_of_mem m; omega
    · by_cases c : j < k
      · exact ⟨j, by omega, by simp [slot, c]⟩
      · have l' : j - k < kp.length := by omega
        have := s _ (getElem_mem l')
        exact ⟨k + kp[j - k], by omega, by
          rw [slot, if_neg (by omega), Nat.add_sub_cancel_left, if_pos (getElem_mem l'), nd.idxOf_getElem]; congr 1; omega⟩
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {E : Env W}
def kpOf (P : Par) (q : Req (Note W) W) : List Nat := (bKept P q).map (·.2)
def capOf (P : Par) (q : Req (Note W) W) : Nat := q.cap + (q.outs.map (·.2.1)).sum - ((bKept P q).map (·.1.2.1)).sum
variable {q : Req (Note W) W}
theorem mem_kept {y} : y ∈ bKept P q ↔ q.outs[y.2]? = some y.1 ∧ bFold P q y.1 = false := by simp [bKept, mem_zipIdx_iff_getElem?]
theorem kp_nodup : (kpOf P q).Nodup := ((filter_sublist.map _).trans (by rw [zipIdx_map_snd])).nodup nodup_range'
theorem kept_idx {i : Nat} {y} (h : (bKept P q)[i]? = some y) : (kpOf P q).idxOf y.2 = i := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simpa [kpOf] using (kp_nodup (P := P) (q := q)).idxOf_getElem i (by simpa [kpOf] using l)
theorem kept_at {y} (m : y ∈ bKept P q) : (bKept P q)[(kpOf P q).idxOf y.2]? = some y := let ⟨_, e⟩ := getElem?_of_mem m; kept_idx e ▸ e
variable (o P) in
def raws (ks : Acct → PK W) (q : Req (Note W) W) (ck gr : W) : List (Raw W) :=
  q.ins.zipIdx.map (bSp o ks q (coin o ck) gr) ++ (bKept P q).map (bOu o P (coin o ck) gr)
theorem align_own {c : Core W} {g : (W × Nat × W) × Nat → c.Note} (f : W → Bool) : ∀ (xs : List (W × Nat × W)) (k),
    (∀ y ∈ xs.zipIdx k, f y.1.1 = false → c.owner (g y) = y.1.1 ∧ c.value (g y) = y.1.2.1) →
    align (((xs.zipIdx k).filter (!f ·.1.1)).map g) xs = (xs.zipIdx k).map fun y => if f y.1.1 then none else some (g y)
  | [], _, _ => rfl
  | x :: r, k, h => by
    have ih := align_own f r (k + 1) fun y m => h y (.tail _ m)
    rw [zipIdx_cons, filter_cons, map_cons, ← ih, align]
    cases e : f x.1
    · have a := h (x, k) (.head _) e
      simp only [Bool.not_false, ite_true, map_cons, Bool.false_eq_true, ite_false]
      rw [find?_cons_of_pos (by simp [a.1, a.2])]; simp only [erase_cons_head]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      rw [find?_eq_none.2 (forall_mem_map.2 fun y m t => ?_)]
      obtain ⟨m, u⟩ := mem_filter.1 m
      have u : f y.1.1 = false := by simpa using u
      rw [← (h y (.tail _ m) u).1, beq_iff_eq.1 (Bool.and_eq_true_iff.1 t).1, e] at u; cases u
theorem sumO_cast : ∀ l : List (W × Nat × W), sumO l = ((l.map (·.2.1)).sum : Nat)
  | [] => rfl | a :: l => by have := sumO_cast l; simp only [sumO, map_cons, sum_cons] at *; omega
variable (o P E) in
/-- what join makes of the request q of party p; ord: the order of the actions kept -/
structure Cf (p : Nat) (q : Req (Note W) W) (ck gr : W) (ord : List Nat) (pl : Plan W) (dg : W) : Prop where
  perm : ord.Perm (range (q.ins.length + (bKept P q).length)) ∧ 0 < ord.length ∧ ord.length < 2 ^ 16
  few : q.outs.length < 2 ^ 16
  ok : ∃ x1 rg, ChainCircuits.PlanOk o P pl (nkOf o E p) ((ord.filterMap ((raws o P (ksOf o E p) q ck gr)[·]?)).map (Raw.res (nkOf o E p)))
    (q.chg, coin2 o ck dg 0, .ofNat (capOf P q), .ofNat q.cap) x1 rg
  hx : pl.hx.flatten = (ord.filterMap ((raws o P (ksOf o E p) q ck gr)[·]?)).map (·.2.2)
  hd : pl.q.hd = ⟨.ofNat ord.length, pl.q.hd.As, ofInt q.pub, P.branch, .ofNat q.ext.till, q.ext.coin, zero o, q.memo⟩
  z : ∀ (j : Nat) c, pl.q.cells[j]? = some c → c.z = coin2 o ck dg (8 * j + 5)
  au : q.ins ≠ [] → pl.au = (ksOf o E p (0, 0)).au
  shut : pl.dr.acts = []
theorem part_cf (hP : P.Ok) {p dk ch co y} {pl : Plan W}
    (h : (core o P Hs low).part (ksOf o E p) dk ch q co = some (pl, y)) (pk : ∀ y ∈ q.ins, y.2.pk = (ksOf o E p y.1).pk o P) :
    ∃ ck gr, (∃ vw, ck = o.H DomainTagNumber.ck [(ksOf o E p (0, 0)).hk, co 0, vw]) ∧ (bTot q = (q.cap + (q.outs.map (·.2.1)).sum : Nat) ∧
      align (c := core o P Hs low) pl.outs q.outs = q.outs.zipIdx.map fun y => if bFold P q y.1 then none else some (bOu o P (coin o ck) gr y).1.nt) ∧
      ∀ ord pl', (core o P Hs low).join pl [] ord = some pl' → ∃ dg, Cf o P E p q ck gr (ord.filterMap (slot q.ins.length (kpOf P q))) pl' dg := by
  obtain ⟨d, a, c, _, jn⟩ := part_inv h
  have k := draft_ok (nk := nkOf o E p) hP a (fun y m => ⟨pk y m, rfl, rfl⟩) id
  rw [draft_eq] at a
  obtain ⟨g, a⟩ := ite_some a
  obtain ⟨gr, -, a⟩ := Option.map_eq_some_iff.1 a
  generalize hc : bCk o P _ _ q (co 0) [] (zero o) = ck at a
  have da : d.acts = (q.ins.zipIdx.map fun y => some (bSp o (ksOf o E p) q (coin o ck) gr y)) ++ bO o P q (coin o ck) gr := by rw [← a]; simp [bDraft]
  have ln : d.acts.length = q.ins.length + q.outs.length := by simp [da, bO]
  have kl : (bOuts P q).length = (bKept P q).length := by rw [← bKept_fst, length_map]
  have kle : (bKept P q).length ≤ q.outs.length := kl ▸ length_filter_le ..
  simp only [bGuard, bW, bN, kl, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, all_eq_true, length_nil, Nat.add_zero] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, -⟩, -⟩, g4⟩, g5⟩, g6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := g
  refine ⟨ck, gr, ⟨_, hc.symm⟩, ⟨by rw [← g1, sumO_cast]; omega, ?_⟩, fun ord pl' j => ?_⟩
  · have e : pl.dr.acts = d.acts := by rw [← close_dr c]
    have : pl.outs = (bKept P q).map fun y => (bOu o P (coin o ck) gr y).1.nt := by
      rw [Plan.outs, if_neg (by rw [e, List.isEmpty_iff, ← length_eq_zero_iff]; omega), Draft.outs, e, da, filterMap_append, ← bO_map o P q _ gr (·.1.nt)]
      simp only [bO, filterMap_map, Function.comp_def]
      refine (congrArg (· ++ _) (filterMap_eq_nil_iff.2 fun _ _ => rfl)).trans (filterMap_congr fun y _ => ?_)
      cases bFold P q y.1 <;> rfl
    rw [this]
    refine align_own (c := core o P Hs low) (g := fun y => (bOu o P (coin o ck) gr y).1.nt) (fun w => bFold P q (w, 0, w)) _ _ fun y m u => ⟨rfl, ?_⟩
    have := g6 _ (mem_filter.2 ⟨mem_zip1 m, by rw [show bFold P q y.1 = false from u]; rfl⟩); have := P.MAX.toNat_lt
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']; omega
  rw [jn] at j
  obtain ⟨p1, c', rfl⟩ := Option.map_eq_some_iff.1 j
  have B := k.close hP c'
  obtain ⟨ok, _, pm, hd, _⟩ := close_ok hP k.ok c'
  have fm : (ord.filterMap fun i => (d.acts[i]?).join) =
      (ord.filterMap (slot q.ins.length (kpOf P q))).filterMap ((raws o P (ksOf o E p) q ck gr)[·]?) := by
    rw [filterMap_filterMap]; congr 1; funext i
    rw [da, slot, raws]; split
    · next l => simp [getElem?_append_left, l]
    · next l =>
      rw [getElem?_append_right (by simpa using l), length_map, length_zipIdx, bO, getElem?_map, getElem?_zipIdx, Nat.zero_add]
      split
      · next m =>
        obtain ⟨⟨y, _⟩, m, rfl⟩ := mem_map.1 m
        have u := mem_kept.1 m
        rw [Option.bind_some, getElem?_append_right (by simp), length_map, length_zipIdx, Nat.add_sub_cancel_left, getElem?_map, kept_at m, u.1]
        simp [show bFold P q y = false from u.2]
      · next m =>
        cases e : q.outs[i - q.ins.length]? with
        | none => rfl
        | some y =>
          cases f : bFold P q y
          · exact absurd (mem_map.2 ⟨(y, _), mem_kept.2 ⟨e, f⟩, rfl⟩) m
          · simp [f]
  have n1 := ok.n.1
  rw [Draft.all, fm] at ok n1
  obtain ⟨_, gd, c2⟩ := Option.bind_eq_some_iff.1 c'
  obtain ⟨prev, -, c2⟩ := Option.bind_eq_some_iff.1 c2
  have pr := slot_perm (kp_nodup (P := P) (q := q)) (forall_mem_map.2 fun y m => (List.getElem?_eq_some_iff.1 (mem_kept.1 m).1).1)
    (show ord.Perm (range (q.ins.length + q.outs.length)) by simpa [guard, isPerm_iff, ln] using gd)
  rw [show (kpOf P q).length = (bKept P q).length from length_map _] at pr
  have ol := pr.length_eq
  rw [length_range] at ol
  have := hP.sum.2
  have fe : d.fee o ord = (q.chg, d.co o ord 0, .ofNat (capOf P q), .ofNat q.cap) := by
    have s := (sumO_filter q.outs (!bFold P q ·)).2
    have e : bW P q = (capOf P q : Nat) := by
      rw [show filter _ _ = bOuts P q from rfl] at s
      rw [bW, ← g1, capOf]; rw [← bKept_fst, sumO_cast, sumO_cast, map_map] at s ⊢
      simp only [Function.comp_def] at s ⊢; omega
    rw [← a]; simp only [Draft.fee, bDraft, e, Option.getD_none]
    congr 3; rw [← UInt64.toNat_inj]; simp [ofInt]; omega
  have ck' : d.ck = ck := by rw [← a]; rfl
  rw [fe, Draft.co, ck'] at ok
  refine ⟨_, ⟨pr, by omega, by omega⟩, by omega, ⟨_, _, ok.shut⟩, ?_, ?_, fun j c e => ?_, fun ne => (B.au.resolve_right fun g => ne g.1).2.2, rfl⟩
  · cases c2
    show (map (map _) (chunks _ _ _)).flatten = _
    rw [← map_flatten, fm, flatten_chunks P _ _ _ fun k l e => ?_]
    · rw [chunks_eq, length_map, length_range, show d.hd.n.toNat = _ from n1, length_map]; exact cells_ge hP.C.1 _
    · rw [chunks_eq] at e; obtain ⟨j, a, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map ▸ e)
      obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 a; simp at a; rw [a]
  · show p1.q.hd = _
    rw [hd, ← a, ol]; simp [bDraft, bHd, bN, kl, Plan.shut]
  · cases c2; rw [mkCells_z _ _ _ _ _ _ e, Nat.zero_add, ck']; rfl
end
section
variable {P : Par} {lt} {E : Env Term} {q : Nat} {rq : Req (Note Term) Term} {ck gr dg ord pl}
theorem raws_at {ks i z} (h : (raws (symOps lt) P ks rq ck gr)[i]? = some z) :
    (∃ y, rq.ins[i]? = some y ∧ z = bSp (symOps lt) ks rq (coin (symOps lt) ck) gr (y, i)) ∨
    ∃ i' y, i = rq.ins.length + i' ∧ (bKept P rq)[i']? = some y ∧ z = bOu (symOps lt) P (coin (symOps lt) ck) gr y := by
  simp only [raws, getElem?_append, length_map, length_zipIdx, getElem?_map, getElem?_zipIdx, Nat.zero_add, Option.map_map] at h
  split at h <;> obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h
  · exact .inl ⟨y, a, rfl⟩
  · exact .inr ⟨_, y, by omega, a, rfl⟩
variable (hP : P.Ok)
include hP
variable (c : Cf (symOps lt) P E q rq ck gr ord pl dg)
include c
theorem Cf.bd {i} (m : i ∈ ord) : i < rq.ins.length + (bKept P rq).length ∧ rq.ins.length + (bKept P rq).length = ord.length :=
  ⟨mem_range.1 (c.perm.1.mem_iff.1 m), by simpa using c.perm.1.length_eq.symm⟩
theorem Cf.get : let L := ord.filterMap ((raws (symOps lt) P (ksOf (symOps lt) E q) rq ck gr)[·]?)
    wired pl = L.map (fun y => (y.1, y.2.2.2.1)) ∧ L.length = ord.length ∧
    ∀ t : Nat, L[t]? = ord[t]?.bind ((raws (symOps lt) P (ksOf (symOps lt) E q) rq ck gr)[·]?) := by
  obtain ⟨_, _, ok⟩ := c.ok
  refine ⟨by rw [wired, ok.flat hP, c.hx, map_map, map_map, zip_map']; rfl, fm_get fun i m => ?_⟩
  have := (c.bd hP m).1
  simp [raws, this]
theorem Cf.at {t : Nat} {i a j} (e : ord[t]? = some i) (w : (wired pl)[t]? = some (a, j)) :
    (∃ y, rq.ins[i]? = some y ∧ a.sp = true ∧ a.nt = y.2 ∧ j = y.1.2) ∨
    ∃ i' y, i = rq.ins.length + i' ∧ (bKept P rq)[i']? = some y ∧ a = (bOu (symOps lt) P (coin (symOps lt) ck) gr y).1 := by
  rw [(c.get hP).1, getElem?_map, (c.get hP).2.2, e] at w
  obtain ⟨z, b, f⟩ := Option.map_eq_some_iff.1 w
  cases f
  rcases raws_at b with ⟨y, b', rfl⟩ | ⟨i', y, l, b', rfl⟩
  · exact .inl ⟨y, b', rfl, rfl, rfl⟩
  · exact .inr ⟨i', y, l, b', rfl⟩
theorem Cf.As : pl.q.hd.As.length = P.cells ord.length ∧ pl.q.hd.As.length ≤ ord.length ∧ 0 < pl.q.hd.As.length := by
  obtain ⟨_, _, ok⟩ := c.ok
  have := cells_le hP.C.1 ord.length; have := c.perm.2.1
  rw [ok.lenAs, ok.len, length_map, (c.get hP).2.1]; omega
theorem Cf.A {j : Nat} {a} (e : pl.q.hd.As[j]? = some a) :
    ∃ rg os rest, a = hT DomainTagNumber.A [hT DomainTagNumber.rk (hT DomainTagNumber.al [hT DomainTagNumber.co [ck, dg, nT (8 * j + 5)], rg] :: os), rest] := by
  obtain ⟨_, _, ok⟩ := c.ok
  have l := (List.getElem?_eq_some_iff.1 e).1
  rw [ok.lenAs] at l
  have z := c.z j _ (getElem?_eq_getElem l)
  cases e.symm.trans (ok.cellA (getElem?_eq_getElem l))
  exact ⟨_, _, _, by rw [Cell.link, z]; rfl⟩
theorem Cf.chg : ∃ n, pl.q.chg (symOps lt) P = some n ∧ n.pk = rq.chg ∧ n.rcm = hT DomainTagNumber.co [ck, dg, nT 0] ∧ n.v = .ofNat (capOf P rq) ∧
    pl.q.hd.As.getLast? = some n.psi := by
  obtain ⟨_, _, ok⟩ := c.ok
  have := (c.As hP).2.2
  refine ⟨_, ok.chg hP, rfl, rfl, rfl, ?_⟩
  rw [Plan.change, getLast?_eq_getElem?, ← ok.lenAs, getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl
theorem Cf.outs : pl.outs = ((wired pl).filter (!·.1.sp)).map (·.1.nt) := by
  obtain ⟨_, _, ok⟩ := c.ok
  rw [Plan.outs, c.shut, if_pos isEmpty_nil, ok.acts hP, (c.get hP).1, filter_map, filter_map, map_map, map_map]
  exact congrArg _ (filter_congr fun y _ => by simp [Raw.res])
theorem Cf.nodup {n : Note Term} (e : pl.q.hd.As.getLast? = some n.psi) : (pl.outs ++ [n]).Nodup := by
  have s := c.perm.2.2
  have sh : ∀ {i z}, (raws (symOps lt) P (ksOf (symOps lt) E q) rq ck gr)[i]? = some z → z.1.sp = false → ∃ i', (i = rq.ins.length + (kpOf P rq).idxOf i' ∧ i' < 2 ^ 16) ∧
      z.1.nt.psi = hT DomainTagNumber.pad [hT DomainTagNumber.r [coin (symOps lt) ck 0, gr], hT DomainTagNumber.co [ck, nT (4 * i' + 2)]] := fun b s => by
    rcases raws_at b with ⟨y, b', rfl⟩ | ⟨i', y, l, b', rfl⟩
    · cases s
    · exact ⟨y.2, ⟨kept_idx b' ▸ l, Nat.lt_trans (List.getElem?_eq_some_iff.1 (mem_kept.1 (mem_of_getElem? b')).1).1 c.few⟩, bOu_psi hP⟩
  rw [c.outs hP, (c.get hP).1, filter_map, map_map]
  refine nodup_append.2 ⟨pairwise_map.2 (pairwise_filter.2 (pairwise_filterMap.2 ?_)), by simp, fun x mx y my e' => ?_⟩
  · refine Pairwise.imp_of_mem (fun {i j} mi mj ne z hz z' hz' s1 s2 e => ne ?_) (c.perm.1.nodup_iff.2 nodup_range)
    obtain ⟨i', ⟨rfl, _⟩, a⟩ := sh hz (by simpa using s1); obtain ⟨j', ⟨rfl, _⟩, b⟩ := sh hz' (by simpa using s2)
    have e : z.1.nt = z'.1.nt := e
    rw [e, b] at a
    simp only [hT, Term.ofList, Term.h.injEq, Term.cons.injEq, true_and, and_true] at a
    have := nT_inj (by omega) (by omega) a; rw [show i' = j' by omega]
  · cases mem_singleton.1 my; subst e'
    obtain ⟨z, mz, rfl⟩ := mem_map.1 mx
    obtain ⟨i, _, b⟩ := mem_filterMap.1 (mem_filter.1 mz).1
    obtain ⟨_, _, a⟩ := sh b (by simpa using (mem_filter.1 mz).2)
    obtain ⟨_, _, _, f⟩ := c.A hP (getLast?_eq_getElem? ▸ e)
    cases a.symm.trans f
theorem Cf.same {q' rq' ck' gr' dg' ord' pl'} (c' : Cf (symOps lt) P E q' rq' ck' gr' ord' pl' dg')
    (e : pl.q.hd.m (symOps lt) P = pl'.q.hd.m (symOps lt) P) : ck = ck' := by
  have e : tree (symOps lt) DomainTagNumber.ta pl.q.hd.As = tree (symOps lt) DomainTagNumber.ta pl'.q.hd.As := by
    injection e with _ e; iterate 5 (injection e with _ e)
    injection e
  obtain ⟨_, _, _, a⟩ := c.A hP (getElem?_eq_getElem (c.As hP).2.2)
  obtain ⟨_, _, _, b⟩ := c'.A hP (getElem?_eq_getElem (c'.As hP).2.2)
  rw [tree, tree, ← drop_zero (l := pl.q.hd.As), ← drop_zero (l := pl'.q.hd.As), drop_eq_getElem_cons (c.As hP).2.2,
    drop_eq_getElem_cons (c'.As hP).2.2, a, b] at e
  have := root_head (by decide) e
  simp only [hT, Term.ofList, Term.h.injEq, Term.cons.injEq] at this
  exact this.2.1.2.1.2.1.2.1
end
end LedgerRules.Criterion.PlanWorlds.ReadBack
