import DevicePrivacy.LedgerRules.LiveBuild
import LedgerRules.SafeRun
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Plans of the game machine are built plans. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {E : Env W}
  {w : World (coreR o P Hs low)} {G : Ghost (coreR o P Hs low)}

abbrev ksOf (o : Ops W) (E : Env W) (p : Nat) : Acct → PK W := fun a => pak o box (E.seed p) a.2
abbrev nkOf (o : Ops W) (E : Env W) (p : Nat) : Nat → W := fun j => (ksOf o E p (0, j)).nk
theorem funded_pk (hP : P.Ok) (i : Inv E w G) {n p} {q : Req (Note W) W} (h : Funded (c := coreR o P Hs low) w n p q) :
    ∀ y ∈ q.ins, y.1 ∈ E.accts ∧ y.1.1 = p ∧ y.2.pk = (ksOf o E p y.1).pk o P := fun y m => by
  obtain ⟨rfl, j, _, c⟩ := h y m
  obtain ⟨a, n, dk, bx, _, _, k, _⟩ := i.credit _ c
  have k : accept o P Hs (arch o P Hs n.chain) (ksOf o E y.1.1 y.1) y.2 = true := k
  simp only [accept, hP.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at k
  exact ⟨a, rfl, k.1.1⟩
section
variable {p : Nat} {ch : List (Blk W)} {q : Req (Note W) W} {co dk pl}
/-- coreR's part is draft, then close -/
theorem part_inv {y} (h : (coreR o P Hs low).part (ksOf o E p) dk ch q co = some (pl, y)) :
    ∃ d, draft o P ((arch o P Hs ch).live o P Hs) (ksOf o E p) ((ch.length - 1) / P.E) q (co 0) = some d ∧
      d.close o P box low (.range d.acts.length) = some pl ∧ pl.dr.ck = d.ck ∧
      ∀ l ord, (coreR o P Hs low).join pl l ord = if l.isEmpty then (d.close o P box low ord).map (Plan.shut o) else none := by
  obtain ⟨_, g, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 g
  exact ⟨d, a, c, by rw [← close_dr c], fun l ord => by rw [← close_dr c]; rfl⟩
theorem part_built (hP : P.Ok) {y} (h : (coreR o P Hs low).part (ksOf o E p) dk ch q co = some (pl, y))
    (pk : ∀ y ∈ q.ins, y.2.pk = (ksOf o E p y.1).pk o P) {pl'} (j : pl' = pl ∨ ∃ l ord, (coreR o P Hs low).join pl l ord = some pl') :
    ∃ all f, Built o P box (ksOf o E p) (nkOf o E p) ((ch.length - 1) / P.E) q pl.dr.ck pl' all f (∀ y ∈ q.ins, y.2.v ≤ P.MAX) := by
  obtain ⟨d, a, c, e, jn⟩ := part_inv h
  have k := draft_ok (nk := nkOf o E p) hP a (fun y m => ⟨pk y m, rfl, rfl⟩) id
  rw [e]
  rcases j with rfl | ⟨l, ord, j⟩
  · exact ⟨_, _, k.close hP c⟩
  · rw [jn] at j; split at j
    · obtain ⟨_, c', rfl⟩ := Option.map_eq_some_iff.1 j; exact ⟨_, _, (k.close hP c').shut⟩
    · cases j
theorem part_outs (hP : P.Ok) {y} (h : (coreR o P Hs low).part (ksOf o E p) dk ch q co = some (pl, y))
    (pk : ∀ y ∈ q.ins, y.2.pk = (ksOf o E p y.1).pk o P) {pl' l ord} (j : (coreR o P Hs low).join pl l ord = some pl') :
    pl'.outs.Perm pl.outs := by
  obtain ⟨d, a, c, e, jn⟩ := part_inv h
  have k := (draft_ok (nk := nkOf o E p) hP a (fun y m => ⟨pk y m, rfl, rfl⟩) id).ok
  rw [jn] at j; split at j
  · obtain ⟨_, c', rfl⟩ := Option.map_eq_some_iff.1 j
    obtain ⟨u, _, v, _⟩ := close_ok hP k c; obtain ⟨u', _, v', _⟩ := close_ok hP k c'
    exact (u'.shut.outs hP).trans ((((v'.trans v.symm).filter _).map _).trans (u.outs hP).symm)
  · cases j
/-- where draft answers, part answers and join answers for every shuffle -/
theorem part_some (hP : P.Ok)
    (h : (draft o P ((arch o P Hs ch).live o P Hs) (ksOf o E p) ((ch.length - 1) / P.E) q (co 0)).isSome = true) :
    ∃ pl, (coreR o P Hs low).part (ksOf o E p) dk ch q co = some (pl, (), ()) ∧ ∀ ord : List Nat,
      ord.Perm (.range (q.ins.length + q.outs.length)) → ((coreR o P Hs low).join pl [] ord).isSome = true := by
  obtain ⟨d, a⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨l, c⟩ := draft_close (Au := box) (low := low) hP a
  obtain ⟨pl, e⟩ := Option.isSome_iff_exists.1 (c _ (.refl _))
  have pt : (coreR o P Hs low).part (ksOf o E p) dk ch q co = some (pl, (), ()) := by
    show Option.map _ (Option.bind _ _) = _
    rw [a, Option.bind_some, e]; rfl
  obtain ⟨d', a', _, _, jn⟩ := part_inv pt
  cases a.symm.trans a'
  exact ⟨pl, pt, fun ord g => by rw [jn]; exact Option.isSome_map.trans (c ord (l ▸ g))⟩
/-- the sweep of a note that Scan accepts -/
theorem sweep_built (hP : P.Ok) {a m} (hi : q.ins = [(a, m)]) (ho : q.outs = []) (hp : q.pub = m.v.toNat) (hc : q.cap = 0)
    (hm : q.memo = []) (he : q.ext = {}) (ac : accept o P Hs (arch o P Hs ch) (ksOf o E p a) m = true) (hv : m.v ≤ P.MAX)
    (hn : 0 < P.maxN) (hx : (ch.length - 1) / P.E + P.win.toNat + 1 < 2 ^ 64) :
    ∃ pl pl' all f, (coreR o P Hs low).part (ksOf o E p) dk ch q co = some (pl, (), ()) ∧ (coreR o P Hs low).join pl [] [0] = some pl' ∧
      Built o P box (ksOf o E p) (nkOf o E p) ((ch.length - 1) / P.E) q pl.dr.ck pl' all f := by
  simp only [accept, hP.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ac
  obtain ⟨pl, pt, jn⟩ := part_some (low := low) (dk := dk) (co := co) hP
    (draft_sweep hi ho hp hc hv hn ac.2 (by simp [hm]) hx (by rw [he]; decide))
  obtain ⟨pl', j⟩ := Option.isSome_iff_exists.1 (jn [0] (by rw [hi, ho]; exact .refl _))
  obtain ⟨all, f, b⟩ := part_built hP pt (by simpa [hi] using ac.1.1) (.inr ⟨_, _, j⟩)
  exact ⟨pl, pl', all, f, pt, j, b.range (by simpa [hi] using hv)⟩
end
/-- every plan of the world is a built plan, under the coin key of its birth; rg = its inputs are in range -/
theorem plan_built (hP : P.Ok) (i : Inv E w G) {r x} (h : w.plan? r = some x) : ∃ b ∈ G.B, b.r = r ∧ ∃ n, w.nodes[x.tip]? = some n ∧
    Funded w n x.p x.req ∧ ∃ all f, Built o P box (ksOf o E x.p) (nkOf o E x.p) ((n.chain.length - 1) / P.E) x.req b.x.plan.dr.ck
      x.plan all f (∀ y ∈ x.req.ins, y.2.v ≤ P.MAX) := by
  obtain ⟨b, mb, e, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨s1, s2, s3, _⟩ := k.same
  rw [s1, s2, s3]
  refine ⟨b, mb, e, n, hn, fu, part_built hP pt (fun y m => (funded_pk hP i fu y m).2.2) ?_⟩
  cases c : x.closed
  · exact .inl (by rw [k.opn c])
  · exact let ⟨_, _, _, j, _⟩ := k.join c; .inr ⟨_, _, j⟩
theorem plan_txid (i : Inv E w G) {r x} (h : w.plan? r = some x) (t : x.txid.isSome = true) : x.txid = some (x.plan.q.hd.m o P) := by
  obtain ⟨b, _, _, k⟩ := i.plan r x h
  obtain ⟨id, e⟩ := Option.isSome_iff_exists.1 t
  obtain ⟨_, D, pr, rfl⟩ := k.press id e
  obtain ⟨y, s, q⟩ := Option.map_eq_some_iff.1 pr.sign
  have s : sign o P box (fun _ => SReq.plain) (E.seed x.p) x.plan.q = some y := s
  unfold sign at s; split at s <;> cases s
  rw [e, ← show _ = D from congrArg Prod.fst q]; rfl
end DevicePrivacy.LedgerRules.ChainCircuits
