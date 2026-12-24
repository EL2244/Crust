import LedgerRules.ConsentLimits
import LedgerRules.JointAuthority
import LedgerRules.GiftNoStrand
/-! The ends of co-funding on the press: the joint clause, accounts, one screen, no strand. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)} {Au : Auth} {N : Slot o P Hs} {z : WB W} {tab : List BrRow} {A : ChainCircuits.Tab W}
  {Lg : List (Prs W)} {bad : W → Prop} {d : Nat}
variable (o D A tab) in
/-- y is an answer of pressK, its calls listed -/
def Prs.K (y : Prs W) : Prop := Listed o D (tab.map (·.par, true)) y.p.1 y.p.2 ∧ ∃ d sd R one sole ys gs cd en ln own F x r,
  pressK o A d sd R one sole tab ys gs cd en ln own F x = some r ∧
  y = ⟨(cd.avk o d sd, { F with ln := ln.isSome || own }), (r.1.1.1, r.1.1.2.1, r.1.1.2.2.1, r.1.1.2.2.2.1), r.1.2.1, r.1.2.2⟩
theorem Prs.K.new {y : Prs W} (h : y.K o D tab A) : y.IsNew o D (tab.map (·.par, true)) :=
  let ⟨l, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, u⟩ := h; let ⟨_, _, _, _, f, _⟩ := DevicePress.pressK_F e; ⟨l, _, _, _, _, _, _, _, _, _, _, _, _, _, f, u⟩
variable (c : Cx o P D) (lg : ∀ y ∈ Lg, y.K o D tab A) (h : BOk Au N (SgQ o d 1 (fun s => bad s.1 ∨ ∃ y ∈ Lg, s ∈ y.ss) D) D z)
include c lg h
/-- Keys sign by pressK or are bad; honest policies have no bad quorum; an honest coin has a lane message. The screens pass the joint clause on every branch. -/
theorem Cx.pressKZ {who : W → Nat} {hon coin}
    (ac : ∀ n ∈ (z.mv o P).ins, ∀ i, hon n = some i → ∃ (K : PK W) (q : Quo W), keyC o K ⊆ D ∧ n.pk = K.pk o P ∧ who K.au = i ∧ polQ o d 1 q ⊆ D ∧ q.au o d = K.au ∧ ¬Met q bad)
    (ln : ∀ a, coin = some a → ∃ y ∈ Lg, who y.p.1 = a ∧ y.lm = some (z.b.m o P)) :
    JointAuthority.okJoint (txJ o P z hon coin) (Lg.map fun y => screenJ o P z.b (who y.p.1) y.s) = true := by
  have r := fun y m => (lg y m).new.ran c
  have := c.okJoint h (Lg := Lg.map (·.p)) (who := who) (hon := hon) (coin := coin) (forall_mem_map.2 fun y m => (r y m).1) (fun n m i e => ?_) fun a e => ?_
  · rwa [map_map, map_congr_left (g := fun y => screenJ o P z.b (who y.p.1) y.s) fun y m => by rw [(r y m).2.1]; rfl] at this
  · obtain ⟨K, q, kc, pk, w, pc, au, nb⟩ := ac n m i e
    exact ⟨K, kc, pk, w, fun g s => .inl (Classical.byContradiction fun u => nb ((s q pc au).imp fun k t => t.resolve_right
      fun ⟨y, my, ms⟩ => u ⟨_, mem_map_of_mem my, ((r y my).2.2.1 _ ms).imp_right Eq.symm⟩))⟩
  · obtain ⟨y, m, w, l⟩ := ln a e
    exact ⟨_, mem_map_of_mem m, w, ((r y m).2.2.2 _ l).imp_right Eq.symm⟩
/-- a note of policy q moves only if max(1, t) places are bad or pressed one message of this body under q's avk, seeing the note -/
theorem Cx.accountK {q : Quo W} {a} {K : PK W} (m : a ∈ z.sps o P) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) (pc : polQ o d 1 q ⊆ D) (au : q.au o d = K.au) :
    ∃ g, Met q fun k => bad k ∨ ∃ y ∈ Lg, (k, g) ∈ y.ss ∧ y.p.1 = K.au ∧ y.p.2.q.hd = z.b.toHd ∧ a.note o P ∈ y.s.1.ins ∧ ShownF o P z y.p.2.q ∧
      sumV y.s.1.ins = (y.s.2.1.map (·.2)).sum + y.s.2.2.1.1 + y.s.2.2.1.2 :=
  let ⟨g, s, k⟩ := c.authF h m kc pk
  ⟨g, (s q pc au).imp fun _ => Or.imp_right fun ⟨y, my, ms⟩ => let r := (lg y my).new.ran c; let t := r.2.2.1 _ ms; let u := k _ r.1 t.1 t.2.symm
    ⟨y, my, ms, u.1, u.2.1, r.2.1 ▸ u.2.2.1, u.2.2.2, r.2.1 ▸ r.1.funded.1⟩⟩
omit c lg h
/-- the lines of a press are the check's, but for the kept bit -/
theorem pressF_chk {sd R one sole chk cd en ln own F x r} (h : pressF o P d sd R one sole chk cd en ln own F x = some r) :
    ∃ ls, ∃ f : Nat → Bool, chk (cd.avk o d sd) (cd.view o sd) { F with ln := ln.isSome || own } = some ls ∧
      r.1.2.2.2.2.1 = ls.mapIdx fun i y => { y with kept := f i && y.kept } := by
  simp only [pressF] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h <;>
    obtain ⟨ls, g, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h <;>
    obtain ⟨⟨Dp, ss⟩, -, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h <;> cases h <;> exact ⟨ls, _, g, rfl⟩
/-- No strand: a press under the row of the body's own parameters ran chkF of a live version, so Vs.pressedF speaks of its lines -/
theorem Cx.pressedK (c : Cx o P D) {Sg} (h : BOk Au N Sg D z) {sd R one sole ys gs cd en ln own F x r} (e : pressK o A d sd R one sole tab ys gs cd en ln own F x = some r)
    (row : ∀ B ∈ tab, B.par.branch = z.b.branch → B.par = P) (k : devC N.sc (cd.avk o d sd) F.q ++ fundC o P F ⊆ D) (hd : F.q.hd = z.b.toHd) :
    let F := { F with ln := ln.isSome || own }; let au := cd.avk o d sd; let vr := cd.view o sd
    ∃ V, BranchPress.pick o (DefaultFormat.row A) F.q.hd = some (V, true) ∧ (PS.Law o V.s → (∀ y ∈ ys ++ gs.map (·.1), PS.fpC o V.s y.a ⊆ D) → ∃ (l g u : List (ChainCircuits.Shown W)) (f : Nat → Bool),
      r.1.1.2.2.2.2.1 = (l ++ (F.q.chg o P).toList.map (fun _ => PS.kept o) ++ g ++ u).mapIdx (fun i y => { y with kept := f i && y.kept }) ∧ u.length = F.tl.toList.length ∧
      (∀ t, F.tl = some t → (F.tail o P).1 ≠ 0 → ∃ y ∈ gs, y.1.a.pk = t.2.2.1 ∧ V.s.has y.1.a.j ∧ u = [⟨V.s.fp o y.1.a, zero o, true, false⟩]) ∧
      l.length = (F.q.outsAt P).length ∧ g.length = F.q.conds.length ∧
      (∀ x ∈ (F.q.outsAt P).zip l, PD.Delivered o P V D au vr z.b x.1.1 x.2 ∧ (x.2.fp = zero o → x.2.first = false) ∨ Vs.Void o x.1.1 x.2) ∧
      (∀ n, F.q.chg o P = some n → ∃ g ∈ V.s.change o P au vr z.b, g.nt = atFee n z.b.fee.toNat) ∧ ∀ x ∈ F.q.conds.zip g, Vs.Given o P V D gs z.b x.1.nt x.2) := by
  obtain ⟨B, mb, br, p, _⟩ := DevicePress.pressK_F e
  obtain rfl := row B mb (br.trans (congrArg Hd.branch hd))
  obtain ⟨ls, f, ck, el⟩ := pressF_chk p
  obtain ⟨_, ⟨_, _, sg, _⟩, _⟩ := pressF_inv c.ok.on p
  obtain ⟨V, pi, ck⟩ := DevicePress.chkK_F.1 ck
  refine ⟨V, pi, fun L fc => ?_⟩
  obtain ⟨l, g, u, rfl, t⟩ := Vs.pressedF c L h (c.ranF (N := N) sg k).1 hd ck fc
  exact ⟨l, g, u, f, el, t⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Cx.pressKZ
#print axioms LedgerRules.Safe.Cx.accountK
#print axioms LedgerRules.Safe.Cx.pressedK
