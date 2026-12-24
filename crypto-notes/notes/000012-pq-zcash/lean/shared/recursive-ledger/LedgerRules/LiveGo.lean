import LedgerRules.LiveTreeNode
import LedgerRules.LiveBorn
import LedgerRules.SafeMeets
/-! Games spend, burn, reprove, refork, bump: a held note is swept, a pressed plan is proved and mined. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)} {n : Node (core o P Hs low)} {t : Nat}
  {law : Law o P Hs}

/-- ArchOk.version, read in the machine -/
theorem goes (law : Law o P Hs) (d : Decl law (nfIn N D)) (c : Cx o P D) (A : NodeAt N D n) (room : n.chain.length + 1 < 2 ^ P.dH)
    {p x q ck pl all f fee dp} (cap : P.x (n.chain.length - dp) ≤ Hs.cap)
    (b : Built o P box (ksOf o E p) (nkOf o E p) x q ck pl all f (∀ y ∈ q.ins, y.2.v ≤ P.MAX))
    (vD : versC N.sc (ksOf o E p) (nkOf o E p) q ck pl (ar n) [] fee (n.chain.length - dp) ⊆ D)
    (ins : ∀ y ∈ q.ins, y.2.pk = (ksOf o E p y.1).pk o P ∧
      (∃ l ∈ (ar n).leaves.take (n.chain.length - dp), y.2.cm o ∈ l) ∧ ¬ spentAt n y.2)
    (coin : q.ext.coin = 0 ∨ ¬ usedAt n q.ext.coin) (till : q.ext.till = 0 ∨ n.chain.length ≤ q.ext.till)
    (age : n.chain.length ≤ Hs.exp (P.x (n.chain.length - dp))) (win : P.win = 0 ∨ P.x (n.chain.length - dp) ≤ x + P.win.toNat)
    (hfee : fee ≤ q.cap) {ss} (sg : sigOk E w ss (pl.au, pl.q.msg o P) = true) (dk co) :
    ∃ (y : Ent W) (cl tb st : _), Proves E w n p pl ss dk fee dp co [y] cl ∧ apply o P Hs n.st [[y]] = .ok st ∧
      restrict cl ([[y]].flatMap (Pack.facts o P)) = some tb ∧
      (core o P Hs low).head y.1 = ⟨pl.q.hd.m o P, q.pub, fee, q.memo, q.ext⟩ ∧
      (moves o P [[y]] (LedgerRules.look tb) y.1).ins ~ q.ins.map (·.2) := by
  have a := archOk c.ok N.toSound n.chain
  obtain ⟨an, e⟩ : ∃ an, (ar n).ancs[n.chain.length - dp]? = some an :=
    ⟨_, getElem?_eq_getElem (by rw [a.spec.anc.len, A.len]; omega)⟩
  obtain ⟨ws, s', B, hw, pv, hR, nd, ap⟩ := a.version law c A.guard A.ancs b.range vD e ins coin (A.len ▸ till)
    (fun ps l k => d.cap _ ps (Nat.le_of_eq l.1) cap fun u m s j lt _ g => by
      obtain ⟨y, my, e⟩ := k u m s
      have := P.x_mono (show n.chain.length - dp ≤ (ar n).views.length by rw [A.len]; omega)
      exact vD (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, mem_append_right _
        (mem_flatMap.2 ⟨j, mem_range.2 (by omega), by rw [e] at g; exact g⟩)⟩))))
    (A.len ▸ age) win hfee (A.len ▸ room) (box_sig _ _)
    fun v m => Nat.le_trans (A.chain.wide c.ok N.toSound v (A.chain.arch.2.1 ▸ m)) d.wide
  obtain ⟨r1, r2, r3⟩ := B.ok.version c.ok hw _ fee E w dk.2 (n.chain.length - dp) hR sg
  obtain ⟨cl, r2⟩ := Option.isSome_iff_exists.1 r2
  obtain ⟨tb, r4⟩ := (restrict_cov r2).restrict (fs := _ ++ []) fun f m => (mem_append.1 m).resolve_right nofun
  refine ⟨_, cl, tb, s', ⟨_, (), _, congrArg (Option.map _) pv, r1, r2⟩, A.st ▸ ap, r4, ?_, ?_⟩
  · have := B.fee.2.1; have := f.2.2.2.toNat_lt
    rw [body_head, B.hd.1, B.hd.2.1, B.hd.2.2.1, B.hd.2.2.2, Nat.mod_eq_of_lt (by omega)]
  · refine (Perm.of_eq (congrArg Moves.ins (B.ok.moves c.ok hw _ fee (anc := an.word o P) (by simp) fun k y m => ⟨[], ?_⟩))).trans B.insPerm
    have mf := (Perm.of_eq (B.ok.facts (Hs := Hs) c.ok hw (P.x (n.chain.length - dp)) fee (n.chain.length - dp) (an.word o P))).symm.subset
      (mem_map_of_mem ((mem_tabOf o P).2 ⟨k, y, m, .inl rfl⟩))
    exact (look_restrict r4 (mem_append_left _ mf)).trans ((look_restrict r2 mf).trans (r3 nd k y m))
/-- the device signs a built plan; if the plan has inputs, its reply holds the pair (pl.au, msg) -/
theorem pressed (hP : P.Ok) (ek : EnvOk o E) {p x q ck pl all f rg} (b : Built o P box (ksOf o E p) (nkOf o E p) x q ck pl all f rg)
    (pa : ∃ a ∈ E.accts, a.1 = p) : ∃ ss, device (core o P Hs low) E p pl.q = some (pl.q.display o P, ss) ∧
      (q.ins ≠ [] → (pl.au, pl.q.msg o P) ∈ ss) := by
  have s : (core o P Hs low).sign (E.seed p) pl.q = _ := b.sign hP rfl
  refine ⟨_, congrArg (Option.map _) s, fun ne => ?_⟩
  obtain ⟨_, ta, au⟩ := b.au.resolve_right fun h => ne h.1
  obtain ⟨a, ma, rfl⟩ := pa
  refine mem_filter.2 ⟨by simp [ta], Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨a, ma, ?_⟩))⟩
  simp only [vkOf, ek.pub, au, beq_self_eq_true, Bool.true_and, beq_iff_eq]; rfl

variable (E w) in
/-- the calls of sweeping note m of account a above n -/
def sweepC (S : SC o P Hs) (n : Node (core o P Hs low)) (a : Acct) (m : Note W) : List (Safe.Call W) :=
  let q : Req (Note W) W := sweepReq (c := core o P Hs low) E a m
  heldC S (kOfA o E a) m (P.x n.chain.length) ++
  ((core o P Hs low).part (ksOf o E a.1) () n.chain q fun i => E.coin w.t (2 * i)).toList.flatMap fun y =>
    ((core o P Hs low).join y.1 [] [0]).toList.flatMap fun pl =>
      versC S (ksOf o E a.1) (nkOf o E a.1) q (Plan.dr y.1).ck pl (ar n) [] 0 (n.chain.length - 0)
variable (E w G) in
/-- the calls of proving plan r above n at fee f and depth dp -/
def stallC (S : SC o P Hs) (n : Node (core o P Hs low)) (r : Nat) (x : PlanRec (core o P Hs low)) (f dp : Nat) : List (Safe.Call W) :=
  w.credits.flatMap (fun y => heldC S (kOfA o E y.1) y.2.1 (P.x n.chain.length)) ++ (G.B.filter (·.r == r)).flatMap fun b =>
    versC S (ksOf o E x.p) (nkOf o E x.p) x.req (Plan.dr b.x.plan).ck x.plan (ar n) [] f (n.chain.length - dp)
variable (E w) in
/-- the one-plan account of a deposit is no account of the game -/
def Tmp : Prop := ∀ r x, w.plan? r = some x → x.req.ins = [] → ∀ a ∈ E.accts, vkOf (core o P Hs low) E a ≠ Plan.au x.plan
end LedgerRules.ChainCircuits
