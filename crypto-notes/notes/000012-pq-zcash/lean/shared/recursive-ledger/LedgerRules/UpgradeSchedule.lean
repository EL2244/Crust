import LedgerRules.ByteEndStatements
import LedgerRules.LaneScheduleNode
/-! UPGRADES. A configuration for each height (t of n rows; fixed dials equal); units read off files that are checked under the configuration of their height meet the premises of the closing theorems. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
def dial (c : Cfg) : Dial := ⟨c.P, c.dQuad, c.m, c.K, c.r, if c.age = 0 then none else some (.ofNat c.age, c.dv)⟩
/-- c may follow b -/
def next (b c : Cfg) : Bool := c.ok && [c.ts, c.two] = [1, 0] && c.r ≠ 0 && [c.net, c.lgE, c.L, c.lag, c.dI, c.dH, c.pid, c.d] = [b.net, b.lgE, b.L, b.lag, b.dI, b.dH, b.pid, b.d]
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true)
include h
theorem next_el (t) : (cs t).ok = true ∧ (cs t).ts = 1 ∧ upP (cs 0).P (cs t).dial.par = (cs t).P ∧ (cs t).Hs = (cs t).dial.h (cs t).P ∧ (cs t).Au = quorum (cs t).r (cs 0).d ∧
    (cs t).nt = (cs 0).nt ∧ (cs t).chid = (cs 0).chid ∧ (cs t).r < 56 ∧ (cs t).P.dH ≤ (cs t).P.lgE + 24 := by
  have k := h t; simp only [next, Bool.and_eq_true, decide_eq_true_eq, cons.injEq, and_true] at k
  obtain ⟨⟨⟨o, a, b⟩, r⟩, e1, e2, e3, e4, e5, e6, e7, e8⟩ := k
  have u := o; simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at u; replace u := u.1.2.2.1.1.2
  refine ⟨o, a, ?_, by rw [Hs, HsP, if_neg (u.2 a).1, a, b]; rfl, by rw [Au, if_neg r, e8], congrArg UInt64.ofNat e1, by simp only [chid, nt, Par.chid, P, *], u.1, (u.2 a).2⟩
  simp only [upP, Dial.par, dial, P, vt, *]; split <;> rfl
theorem dials : DialOk (cs 0).P fun t => (cs t).dial :=
  ⟨⟨ok_P _ (next_el h 0).1, by have := (next_el h 0).2.2.2.2.2.2.2.2; omega⟩, fun t => ⟨(next_el h t).2.2.1.symm ▸ ok_P _ (next_el h t).1, (next_el h t).2.2.2.2.2.2.2.1.trans (by decide)⟩⟩
variable {U : Type} (Kp : List UInt64 → W4) (ht : U → ℕ) (un : U → Un W4) (sg : U → List Asg) (L : ℕ → Lim)
abbrev fam := famQ (cs 0).nt (cs 0).chid (cs 0).chid Kp (cs 0).d (dials h)
/-- w, read under the configuration of its height, has item y (unit1_ok, unit2_ok) -/
def At (w : U) (y : W4) : Prop := let c := cs (ht w); UOk (c.instQ (next_el h _).2.1 c.chid Kp) c.P c.Hs c.Au c.G (L (ht w)).two y (un w) (sg w)
variable {Kp ht un sg L} {W : List U}
theorem units (g : ∀ w ∈ W, ∃ y, At h Kp ht un sg L w y) : let X : List (Ub W4) := W.map fun w => .inl (ht w, un w)
    AllTrue (fam h Kp) (fun y => ∃ w ∈ W, ∃ σ ∈ sg w, (cs (ht w)).Ver σ y) X ∧ ∀ w ∈ W, ∀ y, At h Kp ht un sg L w y → Ans (opsQuadK (cs 0).nt (cs 0).chid (cs 0).chid Kp) X L (ht w) y := by
  have eo : ∀ w, opsQuadK (cs (ht w)).nt (cs (ht w)).chid (cs (ht w)).chid Kp = opsQuadK (cs 0).nt (cs 0).chid (cs 0).chid Kp := fun w => by
    have e := (next_el h (ht w)).2.2.2.2.2; rw [e.2.1, e.1]
  have q : ∀ {w y}, At h Kp ht un sg L w y → let c := cs (ht w); (un w).Ok (opsQuadK (cs 0).nt (cs 0).chid (cs 0).chid Kp) c.P c.Hs (Sig1 (c.instQ (next_el h _).2.1 c.chid Kp) c.P c.Au c.G (rowsU (un w)) (sg w)) c.Au (L (ht w)).two y :=
    fun {w _} a => (eo w).subst (motive := fun o => Un.Ok o _ _ _ _ _ _ _) a
  refine ⟨fun t e m' z mz => ?_, fun w m y a => ⟨un w, mem_map_of_mem m, ?_⟩⟩; swap
  · have a := q a; revert a; cases un w; exacts [fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2.1, a.2.2.2⟩]
  obtain ⟨w, m, ⟨⟩⟩ := mem_map.1 m'; obtain ⟨y, a⟩ := g w m; replace a := q a
  obtain ⟨o, -, e1, e2, e3, -⟩ := next_el h (ht w)
  show ∃ l, LedgerRules.ChainCircuits.R _ (upP _ (cs (ht w)).dial.par) (upH _ (Dial.h _ (upP _ (cs (ht w)).dial.par))) (quorum (cs (ht w)).r _) _ _ = some l ∧ _
  replace mz : z ∈ (un w).tab _ (upP _ (cs (ht w)).dial.par) := mz
  rw [e1] at mz ⊢; rw [← e3]
  have r : True1 (opsQuadK (cs 0).nt (cs 0).chid (cs 0).chid Kp) (cs (ht w)).P (cs (ht w)).Hs (cs (ht w)).Au (Sig1 (instQ _ (next_el h (ht w)).2.1 (cs (ht w)).chid Kp) (cs (ht w)).P (cs (ht w)).Au (cs (ht w)).G (rowsU (un w)) (sg w)) z ∧ ∀ x u, z = (.s x, .s u) → rowsU (un w) = u.auth := by
    revert a mz; cases un w <;> intro a mz
    · exact ⟨a.2.2 z mz, fun _ _ e => by subst e; simp only [Un.tab, Lf.tab, Sum.elim_inl, mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or, not_mem_nil, or_false, Wit.s.injEq] at mz; rw [mz.2]; rfl⟩
    · cases mem_singleton.1 mz; exact ⟨a.2.2.1, by rintro _ _ rfl; rfl⟩
  obtain ⟨⟨i, j⟩, k⟩ := r; obtain ⟨l, i⟩ := Option.isSome_iff_exists.1 i
  refine ⟨l, by rw [e2] at i; exact i, fun s n => ⟨w, m, ?_⟩⟩
  obtain ⟨_ | x | _, _ | u | _⟩ := z <;> try cases i
  · obtain ⟨_, -, i⟩ := Option.bind_eq_some_iff.1 i; split at i <;> cases i; cases n
  · have j := (j x u rfl rfl).2.2; rw [k x u rfl] at j
    rw [R_s, (ok_P _ o).on] at i; split at i <;> cases i
    exact ver (forall_mem_singleton.2 (j s ((eo w).symm.subst (motive := fun o => s ∈ Auth.ports _ (val o) _ _ _) n)))
  · cases n
/-- The node under a schedule: if every item asked at height t has a unit of that height, no event on words, or a break -/
theorem sched (g : ∀ w ∈ W, ∃ y, At h Kp ht un sg L w y) {Lb B Check xs ch s} {hon : Hon W4} (hB : Tg B) (ho : hon.Ok (cs 0).d (fam h Kp)) :
    let b := cs 0; let o := opsQuadK b.nt b.chid b.chid Kp; let F := fam h Kp; let J := b.P.x ch.length + 2; let X : List (Ub W4) := W.map fun w => .inl (ht w, un w)
    AcceptedN o b.P (b.dial.h b.P) F.sch L Lb Check xs ch s → (NC o.H (zero o) B → LaneRun o b.P Lb (xs.map (·.2.1)) ch s.2 → Fresh ch) →
    (Knows o F.at' L Check (xs.map (·.2.2)) ch fun t y => ∃ w ∈ W, ht w = t ∧ At h Kp ht un sg L w y) →
    OrBreak Kp (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) (clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls b.d F J)) X (cl1 b.d F)
      (hon.Safe o b.P (b.dial.h b.P) b.d (fun y => ∃ w ∈ W, ∃ σ ∈ sg w, (cs (ht w)).Ver σ y) J ch ∧ LaneRun o b.P Lb (xs.map (·.2.1)) ch s.2)) := fun a f k =>
  whole_N (dials h) (units h g).1 hB ho a f fun _ => k.imp fun _ y ⟨w, m, e, z⟩ => e ▸ (units h g).2 w m y z
#print axioms sched
end CompiledCircuits.Cfg
