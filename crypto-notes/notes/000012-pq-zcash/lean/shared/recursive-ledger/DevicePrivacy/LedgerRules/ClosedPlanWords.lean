import DevicePrivacy.LedgerRules.PlanBirth
import DevicePrivacy.LedgerRules.LiveBuild
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Closed plans: wire places, cell words, what a txid makes. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
theorem nT_inj {i j} (a : i < 2 ^ 64) (b : j < 2 ^ 64) (e : nT i = nT j) : i = j := by
  simp only [nT, Term.num.injEq, Int.natCast_inj, limbs, UInt64.toNat_ofNat', UInt64.toNat_zero] at e; omega
theorem root_head {lt t g a b} (n : t ≠ g) : ∀ {d d' xs ys}, root (symOps lt) t d (hT g a :: xs) = root (symOps lt) t d' (hT g b :: ys) → hT g a = hT g b
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, h => by injection h with h; exact absurd h.symm n
  | _ + 1, 0, _, _, h => by injection h with h; exact absurd h n
  | d + 1, d' + 1, _, _, h => by
    injection h with _ h; injection h with h
    rw [take_cons (Nat.two_pow_pos d), take_cons (Nat.two_pow_pos d')] at h
    exact root_head n h
section
variable {P : Par} {lt} {E : Env Term} {q : Nat} {rq : Req (Note Term) Term} {ck gr dg ord pl}
theorem raws_at {ks i z} (h : (raws (symOps lt) P ks rq ck gr)[i]? = some z) :
    (∃ y, rq.ins[i]? = some y ∧ z = bSp (symOps lt) ks rq (coin (symOps lt) ck) gr (y, i)) ∨
    ∃ i' y, i = rq.ins.length + i' ∧ rq.outs[i']? = some y ∧ z = bOu (symOps lt) P (coin (symOps lt) ck) gr (y, i') := by
  simp only [raws, getElem?_append, length_map, length_zipIdx, getElem?_map, getElem?_zipIdx, Nat.zero_add, Option.map_map] at h
  split at h <;> obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h
  · exact .inl ⟨y, a, rfl⟩
  · exact .inr ⟨_, y, by omega, a, rfl⟩
variable (hP : P.Ok)
include hP
theorem bOu_psi {y} : (bOu (symOps lt) P (coin (symOps lt) ck) gr y).1.nt.psi =
    hT DomainTagNumber.pad [hT DomainTagNumber.r [coin (symOps lt) ck 0, gr], hT DomainTagNumber.co [ck, nT (4 * y.2 + 2)]] := by
  simp only [bOu, bPsi, u_on _ hP.on]; rfl
variable (c : Cf (symOps lt) P E q rq ck gr ord pl dg)
include c
theorem Cf.bd {i} (m : i ∈ ord) : i < rq.ins.length + rq.outs.length ∧ rq.ins.length + rq.outs.length = ord.length :=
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
    ∃ i' y, i = rq.ins.length + i' ∧ rq.outs[i']? = some y ∧ a = (bOu (symOps lt) P (coin (symOps lt) ck) gr (y, i')).1 := by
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
theorem Cf.chg : ∃ n, pl.q.chg (symOps lt) P = some n ∧ n.pk = rq.chg ∧ n.rcm = hT DomainTagNumber.co [ck, dg, nT 0] ∧ n.v = .ofNat rq.cap ∧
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
  have sh : ∀ {i z}, (raws (symOps lt) P (ksOf (symOps lt) E q) rq ck gr)[i]? = some z → z.1.sp = false → ∃ i', i = rq.ins.length + i' ∧
      z.1.nt.psi = hT DomainTagNumber.pad [hT DomainTagNumber.r [coin (symOps lt) ck 0, gr], hT DomainTagNumber.co [ck, nT (4 * i' + 2)]] := fun b s => by
    rcases raws_at b with ⟨y, b, rfl⟩ | ⟨i', y, l, b, rfl⟩
    · cases s
    · exact ⟨i', l, bOu_psi hP⟩
  rw [c.outs hP, (c.get hP).1, filter_map, map_map]
  refine nodup_append.2 ⟨pairwise_map.2 (pairwise_filter.2 (pairwise_filterMap.2 ?_)), by simp, fun x mx y my e' => ?_⟩
  · refine Pairwise.imp_of_mem (fun {i j} mi mj ne z hz z' hz' s1 s2 e => ne ?_) (c.perm.1.nodup_iff.2 nodup_range)
    obtain ⟨i', rfl, a⟩ := sh hz (by simpa using s1); obtain ⟨j', rfl, b⟩ := sh hz' (by simpa using s2)
    have e : z.1.nt = z'.1.nt := e
    rw [e, b] at a
    simp only [hT, Term.ofList, Term.h.injEq, Term.cons.injEq, true_and, and_true] at a
    have := c.bd hP mi; have := c.bd hP mj; have := nT_inj (by omega) (by omega) a; omega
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
theorem planL_nodup {W} [DecidableEq W] {c : Core W} (w : World c) : w.planL.Nodup := by
  refine pairwise_filterMap.2 (Pairwise.imp (R := fun a b => a.2 ≠ b.2) (fun ne b hb b' hb' e => ne ?_) (pairwise_map.1 ?_))
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hb; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hb'; exact (Prod.mk.inj e).2
  · rw [zipIdx_map_snd]; exact nodup_range'
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles} (hP : P.Ok)
include hP
theorem id_of {k u r x} (a : Upto p k u) (h : u.plan? r = some x) : x.id = if x.closed then some (x.plan.q.hd.m (symOps p.lt) P) else none := by
  obtain ⟨G, i⟩ := a.inv
  obtain ⟨_, _, _, k⟩ := i.plan r x h
  obtain ⟨_, _, _, _, _, _, _, _, B⟩ := plan_built hP i h
  rw [k.id]; congr 1; exact congrArg (Option.map _) (B.sign (chk := fun _ => SReq.plain) hP rfl)
omit hP in
theorem keyIs {w hks} (a : hks <+: p.w.hkeys) (b : acct p w = none → w ∈ hks) :
    KeyIs p (acct p w) (some (if (acct p w).isSome then 0 else hks.idxOf w + 1)) w := by
  refine ⟨rfl, ?_⟩
  cases e : acct p w with
  | none => exact ⟨_, rfl, pre_get a (by rw [getElem?_eq_getElem (idxOf_lt_length_of_mem (b e)), getElem_idxOf])⟩
  | some a => have := find?_some (p := fun a => pkOf (KCo p) (env p) a == w) e; exact ⟨beq_iff_eq.1 this ▸ .pk a, rfl⟩
omit hP in
theorem Bn.note {r x k iq ck gr hks} (B : Bn p r x k iq ck gr hks) (h : p.w.plan? r = some x) (i : Nat) : noteAt p.w (.out r i) =
    (x.req.outs[i]?.map fun y => (bOu (symOps p.lt) P (ChainCircuits.coin (symOps p.lt) ck) gr (y, i)).1.nt : Option (Note Term)) := by
  have : ∀ (l : List (Term × Nat × Term)) (f : _ → Note Term), ((l.zipIdx.map fun y => some (f y))[i]?).join = l[i]?.map fun y => f (y, i) :=
    fun l f => by rw [getElem?_map, getElem?_zipIdx]; cases l[i]? <;> simp
  rw [noteAt, h, Option.bind_some, B.al]; exact this _ _
variable (ow : P.own = false) (g : Pl p) (nt : taped p.w = false)
include ow g nt
theorem made_by {r x n} (h : p.w.plan? r = some x) (cl : x.closed = true) {y : Head Term} (e : y.txid = x.plan.q.hd.m (symOps p.lt) P)
    (c : x.plan.q.chg (symOps p.lt) P = some n) : madeBy p.w y = (((wired x.plan).filter (!·.1.sp)).map (·.1.nt) ++ [atFee n y.fee] : List (Note Term)) := by
  obtain ⟨k, _, _, _, _, B⟩ := birth hP ow g nt h
  obtain ⟨_, _, _, C⟩ := B.cf cl
  have : plansOf p.w y.txid = [(x, r)] := by
    refine perm_singleton.1 ((perm_ext_iff_of_nodup ((planL_nodup _).filter _) (by simp)).2 fun ⟨x', r'⟩ => mem_plansOf.trans ?_)
    refine ⟨fun ⟨h', i⟩ => ?_, fun m => by cases mem_singleton.1 m; exact ⟨h, by rw [id_of hP pre_all h, cl, e]; rfl⟩⟩
    rw [id_of hP pre_all h', e] at i
    obtain ⟨cl', i⟩ := ite_some i
    obtain ⟨k', _, _, _, _, B'⟩ := birth hP ow g nt h'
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
theorem shapes_K : Shapes p := by
  rintro r q pl ⟨x, h, cl, rfl, rfl⟩
  obtain ⟨k, iq, ck, gr, hks, B⟩ := birth hP ow g nt h
  obtain ⟨ord, dg, J, C⟩ := B.cf cl
  obtain ⟨tip, ev⟩ := B.ev
  obtain ⟨n, c1, c2, c3, c4, c5⟩ := C.chg hP
  have kl : k < p.ms.length := lens.1 ▸ (List.getElem?_eq_some_iff.1 ev).1
  have ky := fun w m => keyIs (w := w) B.hk.1 fun e => (B.hk.2 _ _ kl pre_all w m e).1
  have ol : ((x.req.outs.zip iq.outs).map fun y => (acct p y.1.1, y.2.2)).length = x.req.outs.length := by simp [B.outs.1]
  have ou : ∀ (t i : Nat) a j, ord[t]? = some (iq.ins.length + i) → (wired x.plan)[t]? = some (a, j) →
      ∃ y, x.req.outs[i]? = some y ∧ a = (bOu (symOps p.lt) P (coin (symOps p.lt) ck) gr (y, i)).1 := fun t i a j e w => by
    have := B.ins.1
    rcases C.at hP e w with ⟨y, b, _⟩ | ⟨i', y, l, b⟩
    · have : iq.ins.length + i < x.req.ins.length := (List.getElem?_eq_some_iff.1 b).1
      omega
    · have l : iq.ins.length + i = x.req.ins.length + i' := l
      obtain rfl : i = i' := by omega
      exact ⟨y, b⟩
  refine ⟨k, ck, dg, hT DomainTagNumber.r [coin (symOps p.lt) ck 0, gr], _, ord, ⟨tip, _, _, _, _, _, _, _, _, ev, rfl, ⟨⟨tip, mem_of_getElem? ev⟩, J⟩, ?_, B.memo ▸ C.hd, (C.As hP).1,
    fun t i a j e w l => ?_, fun t i a j e w => ?_, fun i l => ?_, ⟨n, c1, c4, ?_, c5⟩, fun y n e c => made_by hP ow g nt h cl e c⟩,
    B.key, fun t i a j e w => ?_, fun _ _ => C.A hP, fun n' e => Option.some.inj (c1.symm.trans e) ▸ c3, C.perm.2.2, (C.As hP).2.1⟩
  · exact ⟨by rw [ol, ← B.ins.1]; exact C.perm.1, by rw [(C.get hP).1, length_map, (C.get hP).2.1], C.perm.2.1⟩
  · rcases C.at hP e w with ⟨y, b, s, s', rfl⟩ | ⟨i', y, l', _⟩
    · obtain ⟨m, b1, b2, b3, _⟩ := B.ins.2 i _ b
      exact ⟨s, m, b2 ▸ b1, s' ▸ b3⟩
    · have l' : i = x.req.ins.length + i' := l'
      have := B.ins.1; omega
  · obtain ⟨y, b, rfl⟩ := ou t i a j e w
    obtain ⟨z, b1, b2, _⟩ := B.outs.2 i y b
    refine ⟨rfl, (B.note h i).trans (by rw [b]; rfl), (acct p y.1, z.2),
      by rw [getElem?_map, (getElem?_zip_eq_some (z := (y, z))).2 ⟨b, b1⟩]; rfl, congrArg UInt64.ofNat b2, ?_⟩
    rw [getElem?_map, getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 b).1), getElem?_map, b]
    exact ky _ (mem_append_left _ (mem_map_of_mem (mem_of_getElem? b)))
  · exact (B.note h i).trans (by rw [getElem?_eq_none (ol ▸ l)]; rfl)
  · rw [ol, getElem?_map, getElem?_append_right (by simp), c2]
    simpa using ky _ (mem_append_right _ (.head _))
  · obtain ⟨y, b, rfl⟩ := ou t i a j e w
    obtain ⟨z, _, _, b3⟩ := B.outs.2 i y b
    exact ⟨bOu_psi hP, b3 ▸ rfl⟩
end DevicePrivacy.LedgerRules.Criterion
