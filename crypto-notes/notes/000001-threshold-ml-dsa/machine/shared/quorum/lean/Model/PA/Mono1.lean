import Model.PA.Hist
import Model.PA.Open1
import Model.PA.Open2
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel

variable {U : Setup} {E : Env} {s s' : World} {h h' : VH}

theorem PLe.refl (P : Proc) : PLe P P :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun c h => ⟨c, h, List.prefix_refl _⟩⟩
theorem Grow.hist (e : Ext h h') : Grow s h s h' :=
  ⟨e, List.prefix_refl _, fun _ h => h, fun _ _ h => h, fun _ P h => ⟨P, h, PLe.refl P⟩, fun _ Q _ _ a b => .inl ⟨Q, a, b, rfl⟩, fun _ h => h⟩
theorem Grow.atRun (g : Grow s h s' h') {n i P} (x : AtRun s n i P) : ∃ P', AtRun s' n i P' ∧ PLe P P' := by
  obtain ⟨t, ns, h1, h2, h3⟩ := x
  obtain ⟨P', a, le⟩ := g.procs t P h1
  exact ⟨P', ⟨t, ns, a, le.run _ h2, le.i.trans h3⟩, le⟩
theorem Grow.solo (g : Grow s h s' h') {n i t} (x : Solo s n i t) : Solo s' n i t := by
  obtain ⟨⟨Q, a⟩, b⟩ := x
  refine ⟨let ⟨P', c, _⟩ := g.atRun a; ⟨P', c⟩, fun t' Q' ns c d e => ?_⟩
  rcases g.fresh t' Q' n ns c d with ⟨R, r1, r2, r3⟩ | z
  · exact b t' R ns r1 r2 (r3.trans e)
  · exact absurd ⟨Q, e ▸ a⟩ z
theorem Grow.run (g : Grow s h s' h') {n : Nat} {r} (x : s.runs[n]? = some r) : s'.runs[n]? = some r := by
  obtain ⟨l, e⟩ := g.runs
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 x).1, x]

theorem Grow.entFact (g : Grow s h s' h') {n r i j th x nm} (y : EntFact U E s h n r i j th x nm) :
    EntFact U E s' h' n r i j th x nm := by
  have e := g.ext
  cases nm with
  | omega =>
    obtain ⟨a, P, cs, hat, c, pre⟩ := y
    obtain ⟨P', hat', le⟩ := g.atRun hat
    obtain ⟨c', e', p'⟩ := le.cs cs c
    exact ⟨e.formed a, P', c', hat', e', pre.trans p'⟩
  | Tz =>
    obtain ⟨⟨v, a, b⟩, P, cs, hat, c, pre⟩ := y
    obtain ⟨P', hat', le⟩ := g.atRun hat
    obtain ⟨c', e', p'⟩ := le.cs cs c
    exact ⟨⟨v, e.formed a, b⟩, P', c', hat', e', pre.trans p'⟩
  | T =>
    obtain ⟨v, Q, w, a, b, c, d, f⟩ := y
    exact ⟨v, Q, w, e.all a, b, c, e.formed d, f⟩
  | load =>
    obtain ⟨v, a, b⟩ := y
    exact ⟨v, e.formed a, b⟩
  | loaded =>
    obtain ⟨v, a, b⟩ := y
    exact ⟨v, e.all a, b⟩
  | sign => trivial
  | wListed => trivial
  | gv l => trivial
  | w => trivial
  | acc => trivial
  | dealt => trivial
  | gate => trivial
  | locked => trivial
  | coin => trivial
  | rows => trivial
  | stored => trivial
  | held => trivial
theorem Grow.tagFact (g : Grow s h s' h') {t} (y : TagFact U E s h t) : TagFact U E s' h' t :=
  let ⟨r, a, b⟩ := y; ⟨r, g.run a, g.entFact b⟩
theorem Grow.postFact (g : Grow s h s' h') {n r P cs} (y : PostFact U E s h n r P cs) : PostFact U E s' h' n r P cs :=
  ⟨let ⟨c, a, b⟩ := y.pass; ⟨c, g.ext.passed a, b⟩, fun a b => g.ext.formed (y.k23 a b), fun a b => g.ext.formed (y.k24 a b),
   y.tie, fun a b => g.entFact (y.k25 a b), fun a b => g.ext.formed (y.b16 a b), fun a b => g.entFact (y.b17 a b),
   fun a b => let ⟨v, d, f⟩ := y.b18 a b; ⟨v, g.ext.all d, f⟩⟩
theorem Grow.static (g : Grow s h s' h') {P} (y : Static U s P) : Static U s' P :=
  ⟨y.head, y.lt, y.hon, y.key, y.role.imp_right fun z => z.imp_left fun ⟨a, ⟨b, c, d, f, k⟩, l⟩ =>
    ⟨a, ⟨b, c, d, g.disk _ _ f, k⟩, l⟩⟩
theorem Grow.procFact (g : Grow s h s' h') {t P} (y : ProcFact U E s h t P) : ProcFact U E s' h' t P :=
  ⟨g.static y.st, y.idle, fun n ns a => let ⟨b, c, d, f⟩ := y.run n ns a
    ⟨g.run b, g.solo c, g.ext.joined d, fun cs k => g.postFact (f cs k)⟩⟩
theorem Grow.formFact (g : Grow s h s' h') {n i w} (y : FormFact U s n i w) : FormFact U s' n i w := by
  cases w with
  | load =>
    obtain ⟨P, cs, a, b⟩ := y
    obtain ⟨P', a', le⟩ := g.atRun a
    obtain ⟨c', e', _⟩ := le.cs cs b
    exact ⟨P', c', a', e'⟩
  | tz ρ d0 =>
    obtain ⟨P, cs, a, b, c, d, d'⟩ := y
    obtain ⟨P', a', le⟩ := g.atRun a
    obtain ⟨c', e', p'⟩ := le.cs cs b
    refine ⟨P', c', a', e', Nat.le_trans c p'.length_le, ?_, ?_⟩
    · rw [d, le.hd, rhoC, rhoC, getD_prefix p' (by omega)]
    · rw [d', getD_prefix p' (by omega)]
  | tee V =>
    obtain ⟨P, cs, a, b, c, d⟩ := y
    obtain ⟨P', a', le⟩ := g.atRun a
    obtain ⟨c', e', p'⟩ := le.cs cs b
    refine ⟨P', c', a', e', Nat.le_trans c p'.length_le, ?_⟩
    rw [d, tieC, tieC, getD_prefix p' (by omega)]
  | psi I M =>
    obtain ⟨r, cs, k, l, m⟩ := y
    exact ⟨r, cs, g.run k, l, g.said _ m⟩
  | seed => trivial
  | v => trivial
  | row => trivial
  | chk => trivial
  | key => trivial
theorem Grow.diskFact (g : Grow s h s' h') {m j p k d} (y : DiskFact U E s h m j p k d) : DiskFact U E s' h' m j p k d := by
  obtain ⟨dk, r, cs, a, b, c, d, f, ⟨c0, p0⟩, o, n, r', x1, x2, x3, x4, i, c1, x5⟩ := y
  refine ⟨dk, r, cs, g.disk _ _ a, b, g.run c, d, f, ⟨c0, g.ext.passed p0⟩, ?_, n, r', x1, g.run x2, g.ext.root x3, x4, i, c1,
    g.ext.passed x5⟩
  exact o.imp_left fun ⟨y1, y2, y3, v, tt, y4, y5⟩ => ⟨y1, y2, y3, v, tt, g.ext.all y4, y5⟩
theorem Grow.callFact (g : Grow s h s' h') {x} (y : CallFact U E s h x) : CallFact U E s' h' x := by
  obtain ⟨q, a⟩ := x
  cases q with
  | join n i l k src =>
    obtain ⟨P, b, c⟩ := y
    obtain ⟨P', b', le⟩ := g.atRun b
    refine ⟨P', b', c.trans ?_⟩
    rw [srcOf, srcOf, le.hd, le.i, le.p]
  | form n i w =>
    cases a with
    | vec v => exact ⟨y.1, g.formFact y.2⟩
    | y => trivial
    | out => trivial
    | bit => trivial
    | bytes => trivial
  | store m j p k d => exact g.diskFact (show DiskFact U E s h m j p k d from y)
  | reply n i x => exact Nat.lt_of_lt_of_le (show n < s.runs.length from y) g.runs.length_le
  | forge => exact y
  | guess => exact y
  | hash => trivial
  | new => trivial
  | fin => trivial
  | peek => trivial
  | encResp => trivial
theorem Grow.logFact (g : Grow s h s' h') {e} (y : LogFact s h e) : LogFact s' h' e := by
  cases e with
  | wrote n p k =>
    obtain ⟨i, d, a⟩ := y
    exact ⟨i, d, g.ext.stored a⟩
  | approved => trivial

end E2E.PA
