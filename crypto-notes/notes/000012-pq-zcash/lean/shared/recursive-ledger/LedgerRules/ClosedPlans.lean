import LedgerRules.ClosedPlanWords
import LedgerRules.SlotNaturality
import LedgerRules.PlanBirthFacts
/-! Closed plans: wire places, cell words, what a txid makes. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits List
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p : KP P Hs accts roles} (hP : P.Ok)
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
end LedgerRules.Criterion.PlanWorlds
