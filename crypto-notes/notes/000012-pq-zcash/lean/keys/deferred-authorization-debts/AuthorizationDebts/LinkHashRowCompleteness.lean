import AuthorizationDebts.StepWitnessesAndGrafting
/-! Completeness of the flows: links, hash rows, rl. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
/-- sizes: rl has n + 1 leaves, lk nl + 1 links, ra nr + 1 rows, rj nd + 2 and nw + 1 steps, null g0 rows, sgx g1 + 1, mv mw + 1 -/
structure Sz where (n nl nr nd nw g0 g1 mw : Nat)
def fits {W : Type} (z : Sz) : St W → Prop
  | .baseStep (.n g ..) => g = mg ∨ g = mv (z.mw + 1) | .baseStep _ => True | .g w .. => w.rs.length = if w.nul then z.g0 else z.g1 + 1 | .l q => q.length = z.nl + 1 | .j _ _ w _ => w.l.length = z.nl + 1
  | .r _ w _ => w.lv.length = z.n + 1 ∧ w.j.length = z.n ∧ ∀ x ∈ w.lv.tail, x.rep = false | .a q => q.length = z.nr + 1 | .p _ _ w => w.m.length = z.nd + 2 ∧ w.q.length = z.nw + 1 | .q _ => False
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W} {z : Sz}
variable (o P Hs d alg X z) in
/-- the stamp on (t, a) has a derivation at the sizes z, with no b = 1 node -/
def Der (a t : W) : Prop := Dv o P Hs d alg X (fits z) 0 (it o t a)
local notation "DV" => Dv o P Hs d alg X (fits z)
local notation "DER" => Der o P Hs d alg X z
variable {a b x t u v e : W} {an : U × W × W × W}
theorem Der.lf {y w} (h : (R o P Hs box (.v y) (.v [] w)).isSome) : DER y.anc (y.D (val o)) := Dv.leaf (.baseStep (.v y w)) h rfl trivial
theorem Der.mg (j : Bool) (h : Near o P x an a) (k : Near o P x an b) (p : DER a u) (q : DER b v) : DER x (if j then sn o u v else u) :=
  let ⟨w, c, f, g⟩ := mg_ex u v j h k
  f ▸ g ▸ Dv.step p q (.baseStep (.n RecursiveRows.mg [it o u a, it o v b] w)) (fun K m n => by simp only [St.ok, Step.ok, all_cons, all_nil, Bool.and_eq_true, contains_iff_mem]; exact ⟨⟨m, n, trivial⟩, c⟩) rfl (.inl rfl)
theorem Der.sn : DER a u → DER a v → DER a (sn o u v) := Der.mg (an := (0, a, a, a)) true (.inl rfl) (.inl rfl)
variable (o) in
/-- a slot finds v in t -/
def At (t v : W) : Prop := ∃ s : Slot W, s.ok o true 5 t ∧ s.v = v
theorem At.refl : At o t t := ⟨at0 true t, by simp [Slot.ok, at0, ups, replicate], rfl⟩
theorem At.l : At o (sn o u v) u := ⟨at1 false u v, by simp [Slot.ok, at1, ups, replicate, pair, RecursiveRows.sn, tg], rfl⟩
theorem At.r : At o (sn o u v) v := ⟨at1 true v u, by simp [Slot.ok, at1, ups, replicate, pair, RecursiveRows.sn, tg], rfl⟩
variable (o) in
/-- x, bare or under a debt -/
def wrap (x : W) : Option W → W | none => x | some e => bw o x e
def obOf (x : W) (e : Option W) (f : W) : Ob W := ⟨e.isSome, x, e.getD f⟩
theorem ob_ok {e f} : (obOf x e f).ok o P (wrap o x e) ∧ (obOf x e f).val (wrap o x e) = x := by cases e <;> simp [obOf, Ob.ok, Ob.val, wrap, ck]
theorem rows_pad {sg kr m} {r : Rb W} {g n l} (h : r.shape = (2, 0, 0, d)) (s : sg (r.key (val o)) g = true) : ∀ k, rows o sg d kr m (replicate k (false, r, g)) n l = some (n, l)
  | 0 => rfl
  | k + 1 => by simp [replicate, rows, h, s, rows_pad h s k]
/-- a range: message, account opened on (t, kr, hv) -/
structure Rg (W : Type) where
  t : U
  (m kr hv : W)
variable (o d alg) in
def Rg.au (g : Rg W) : W := hc o (polC o d alg g.t g.kr g.hv)
variable (o d alg) in
def Rg.ok (g : Rg W) (n l : U) : W := hc o (okC o n l g.m (g.au o d alg))
variable (o d alg) in
def Rg.gw (g : Rg W) (on : Bool) (n l : U) : Gw W := ⟨false, on, false, false, n, l, g.t, g.m, g.m, g.m, g.m, g.au o d alg, g.kr, g.hv, []⟩
variable (o d) in
/-- r is a free place of the range -/
def Rg.free (g : Rg W) (n l : U) (r : Rb W) : Prop := r.shape = (2, 0, 0, d) ∧ (r.under (val o) g.kr).2.ok ∧ 1 ≤ n ∧ l ≤ r.place (val o)
variable (o d alg) in
/-- the rows go on from the word x = ok(n, l), or start -/
def Rg.cur (g : Rg W) (on : Bool) (n l : U) (x : W) : Prop := if on then x = g.ok o d alg n l else n = g.t ∧ l = 0 ∧ 1 ≤ g.t
variable {g : Rg W} {n l : U} {r : Rb W} {on : Bool}
theorem core_ex {sg} {w : Gw W} (c : g.cur o d alg w.on w.need w.last w.x) (e : (w.t, w.msg, w.au, w.kr, w.hv) = (g.t, g.m, g.au o d alg, g.kr, g.hv)) :
    core o sg d alg w = rows o sg d g.kr g.m w.rs w.need w.last := by
  simp only [Prod.mk.injEq] at e; obtain ⟨e1, e2, e3, e4, e5⟩ := e
  unfold Rg.cur at c; unfold core; rw [e1, e2, e3, e4, e5]; cases h : w.on <;> simp_all [Rg.au, Rg.ok]
theorem rows_one {sg k} (f : g.free o d n l r) (s : sg (r.key (val o)) g.m = true) : rows o sg d g.kr g.m ((true, r, g.m) :: replicate k (false, r, g.m)) n l = some (n - 1, r.place (val o) + 1) := by
  simp [rows, f.1, f.2.1, f.2.2.1, f.2.2.2, s, rows_pad f.1 s]
variable (hP : ∀ c, P.off c = false) {fk fm : W} (fl : X.sg fk fm)
variable (d fk fm) in
def fill : Bool × Rb W × W := (false, ⟨[fk, fk], [], [], replicate d (false, fk)⟩, fm)
section
include fl
theorem rows_fill {kr m} (k) : rows o X.sg d kr m (replicate k (fill d fk fm)) n l = some (n, l) := rows_pad (by simp [Row.shape]) fl k
theorem null (keep : Bool) (h : 1 ≤ g.t) : DV 0 (if keep then it o (g.ok o d alg g.t 0) (zero o) else zero o) := by
  have := Dv.leaf (o := o) (P := P) (Hs := Hs) (d := d) (alg := alg) (X := X) (Q := fits z) (.g { g.gw o d alg false g.t 0 with nul := true, keep, x := zero o, rs := replicate z.g0 (fill d fk fm) } ⟨false, fk, fk⟩ (g.t, 0))
    (by simp only [St.ok, Bool.and_eq_true]; exact ⟨⟨⟨by simp, by simp [Ob.ok, ck]⟩, beq_iff_eq.2 ((core_ex (g := g) (by exact ⟨rfl, rfl, h⟩) rfl).trans (by simp only [gW, map_replicate]; exact rows_pad (by simp [fill, Row.shape]) rfl _))⟩, by simp [fill, Row.key, fl]⟩) rfl (by simp [fits])
  cases keep <;> simp [St.root, St.kind, gY, gA, rebw, sw] at this <;> exact this
end
include hP
theorem sw_on {α k} {p q : α} : sw P k p q = p := by simp [sw, hP]
variable (o) in
def more (e : Option W) (k : W) : W := e.elim k (sn o · k)
/-- sgx: a hash row on ok or bw(ok, e) -/
theorem Der.hash {e} (h : DER a (wrap o (g.ok o d alg n l) e)) (f : g.free o d n l r) (s : X.sg (r.key (val o)) g.m) :
    DER (zero o) (wrap o (g.ok o d alg (n - 1) (r.place (val o) + 1)) e) := by
  have := Dv.step h h (.g { g.gw o d alg true n l with kid := it o (wrap o (g.ok o d alg n l) e) a, x := wrap o (g.ok o d alg n l) e, ca := a, rs := (true, r, g.m) :: replicate z.g1 (false, r, g.m) } (obOf (g.ok o d alg n l) e a) (n - 1, r.place (val o) + 1))
    (fun K m _ => by
      simp only [St.ok, Bool.and_eq_true]
      exact ⟨⟨⟨by simp [Rg.gw, m], ob_ok.1⟩, beq_iff_eq.2 ((core_ex (g := g) (by exact (ob_ok (P := P)).2) rfl).trans (by simp only [gW, map_cons, map_replicate]; exact rows_one f rfl))⟩,
        by simp_all [Rg.gw]⟩) rfl (by simp [fits, Rg.gw])
  cases e <;> simp [St.root, St.kind, gY, gA, rebw, sw_on hP, Rg.gw, obOf] at this <;> exact this
omit hP in
theorem run_pad {σ β} {f : σ → β → σ × Bool × Cs W} {y s} (h : (f s y).1 = s ∧ (f s y).2.1 = true) (l) : ∀ k, (run f (replicate k y ++ l) s).1 = (run f l s).1 ∧ (run f (replicate k y ++ l) s).2.1 = (run f l s).2.1
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by simp only [replicate, cons_append, run, h, Bool.true_and]; exact run_pad h l k
variable (o) in
/-- s = (salt, txid) -/
def kwOf (s : W × W) (m kd : W) : W := o.H 1051 [o.H 1057 [o.H 1053 [s.1, m], s.2], kd]
variable {pk ak w2 kd : W} {s : W × W} {p : Path W Bool}
/-- lk, lj: no signature is read -/
theorem link {q : Kd W} {k0 e} (j : Bool) (h : DV 0 k0) (k : q.ok o P k0) (c : g.cur o d alg on n l x) (w : q.s0.v = wrap o x e) (f : g.free o d n l ⟨[pk, o.H 203 [ak, w2]], [], [], p⟩) (i : X.lrel ak kd) :
    let y := bw o (g.ok o d alg (n - 1) ((val o).bits (p.map (·.1)) + 1)) (more o e (kwOf o s g.m kd)); DER q.x (if j then sn o y q.s1.v else y) := by
  let y : Ln W := ⟨true, ak, kd, pk, w2, s.1, s.2, x, p⟩
  have := Dv.step h (Dv.leaf (.l (replicate (z.nl + 1) (ak, kd))) (by simp [St.ok, ck, i]) rfl (by simp [fits]))
    (.j k0 _ ⟨q, obOf x e x, g.gw o d alg on n l, y :: replicate z.nl { y with on := false }, j⟩ (n - 1, (val o).bits (p.map (·.1)) + 1)) (fun K m m' => by
      simp only [St.ok, Lj.ok, Bool.and_eq_true, Bool.or_eq_true (X.fr), contains_iff_mem, w]
      refine ⟨⟨m, .inr m'⟩, ⟨⟨k, by simp [ck, Lj.lf, St.root, replicate_succ, y]⟩, ob_ok.1⟩, beq_iff_eq.2 ((core_ex (g := g) (by simp only [Lj.gw, w, (ob_ok (P := P)).2]; exact c) rfl).trans ?_)⟩
      simp only [Lj.gw, map_cons, map_replicate, Ln.row, Ln.sndC, sw_on hP]; exact rows_one (sg := fun _ _ => true) f rfl) rfl (by simp [fits])
  have u := fun s => (run_pad (f := owe o P g.m) (y := { y with on := false }) (s := s) (by simp [owe, sw_on hP]) [] z.nl).1
  simp only [append_nil, run] at u
  cases e <;> simp [St.root, St.kind, Lj.t, Lj.y, Lj.ow, run, Rg.gw, u, owe, sw_on hP, obOf, rebw, y, Ln.dr, Ln.tv, Ln.tu] at this <;> exact this
omit hP in
theorem kd_ex (p : At o t u) (q : At o t v) (a) : ∃ k : Kd W, k.ok o P (it o t a) ∧ k.x = a ∧ k.u = t ∧ k.s0.v = u ∧ k.s1.v = v :=
  let ⟨s, c, e⟩ := p; let ⟨s', c', e'⟩ := q; ⟨⟨true, t, a, s, s'⟩, by simp [Kd.ok, ck, c, c'], rfl, rfl, e, e'⟩
/-- a link onto ok or bw(ok, e) in t; v stays beside it if j -/
theorem Der.link {e} (j : Bool) (h : DER a t) (c : At o t (wrap o (g.ok o d alg n l) e)) (c' : At o t v) (f : g.free o d n l ⟨[pk, o.H 203 [ak, w2]], [], [], p⟩) (i : X.lrel ak kd) :
    let y := bw o (g.ok o d alg (n - 1) ((val o).bits (p.map (·.1)) + 1)) (more o e (kwOf o s g.m kd)); DER a (if j then RecursiveRows.sn o y v else y) := by
  obtain ⟨k, q, rfl, -, w, rfl⟩ := kd_ex (P := P) c c' a; exact DebtCompleteness.link hP (on := true) j h q rfl w f i
/-- the first link, beside any v in t (the V tree) -/
theorem Der.link0 (j : Bool) (h : DER a t) (c' : At o t v) (f : g.free o d g.t 0 ⟨[pk, o.H 203 [ak, w2]], [], [], p⟩) (i : X.lrel ak kd) :
    let y := bw o (g.ok o d alg (g.t - 1) ((val o).bits (p.map (·.1)) + 1)) (kwOf o s g.m kd); DER a (if j then RecursiveRows.sn o y v else y) := by
  obtain ⟨k, q, rfl, -, w, rfl⟩ := kd_ex (P := P) c' c' a; exact DebtCompleteness.link hP (on := false) (e := none) j h q ⟨rfl, rfl, f.2.2.1⟩ w f i
include fl
/-- the first link, on NULL -/
theorem link_null (f : g.free o d g.t 0 ⟨[pk, o.H 203 [ak, w2]], [], [], p⟩) (i : X.lrel ak kd) : DER (zero o) (bw o (g.ok o d alg (g.t - 1) ((val o).bits (p.map (·.1)) + 1)) (kwOf o s g.m kd)) :=
  let ⟨y, c, _⟩ := At.refl (o := o) (t := zero o)
  DebtCompleteness.link hP (on := false) (e := none) (q := ⟨false, zero o, zero o, y, y⟩) false (null fl false f.2.2.1) (by simp [Kd.ok, ck, c]) ⟨rfl, rfl, f.2.2.1⟩ rfl f i
/-- vl: V with the first link -/
theorem vl {y w} (h : (R o P Hs box (.v y) (.v [] w)).isSome) (f : g.free o d g.t 0 ⟨[pk, o.H 203 [ak, w2]], [], [], p⟩) (i : X.lrel ak kd) (j : Bool) :
    let k := bw o (g.ok o d alg (g.t - 1) ((val o).bits (p.map (·.1)) + 1)) (kwOf o s g.m kd); DER y.anc (if j then sn o k (y.D (val o)) else k) :=
  Der.mg (an := (0, kd, kd, kd)) j (.inr (.inl rfl)) (.inl rfl) (link_null hP fl f i) (Der.lf h)
end LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
