import AuthorizationDebts.WideIds
import LedgerRules.HistoryBehindPort
/-! From the check's verdicts and satisfying assignments to the hypothesis of whole_debts, in one statement. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.WideDebts
variable (Lg : Calls) (I : Inst) (P : LedgerRules.ChainCircuits.Par) (Hs : Hist) (d : Nat) (alg : U) (X : WideDebts.Box W4) (κ : K → Nat) (ka : Dg) (x : Ob) (ns : List Nat)
/-- the circuit has one child slot for each entry of ks, and the ids allowed in a slot have that kind -/
def Slots (ks : List Nat) : Prop := x.1.g.kids = ks.length ∧ ∀ i k, ks[i]? = some k → ∀ z ∈ x.1.g.ids.getD i [], κ z = k
/-- a step: the assignment satisfies the circuit file, and the file's frame passes the check -/
def Framed (ks : List Nat) : Prop := x.Sat Lg ∧ 16 < x.1.g.n ∧ x.1.pub ∧ κ x.1.g.id = 0 ∧ Slots κ x ks ∧
  (checkK x.1.g ns x.1.b x.1.cap x.1.p x.1.L = true ∨ ∃ fd, CompiledCircuits.check (tableC x.1.b) x.1.cap (stmM x.1.g ns) fd x.1.p x.1.L = true)
local notation "FR" => Framed Lg κ x ns
/-- One case for each circuit: the verdicts of the check, and what signatures (X.sg), links (X.lrel), rows (X.rr) and the history proof inside pay (u.inn) say on the words that it reads. -/
inductive Checked : Prop
  | value {j p L} : FR [] → HN P Hs → check x.1.g x.1.b x.1.cap x.1.p x.1.L = true → (vR P Hs).checkCL I.cv [] x.1.b x.1.cap j false p L [] = true → (p.port.map (·.2)).take 4 = x.1.F.take 4 →
      (let i := Tr.vin.ofVars (.blank P Hs) (wit L decW x.2); x.1.read x.2 = [.v i.1 i.2]) → Checked
  | pay {u : Cut P Hs} {j p L rs} : FR [] → u.Ok I.o → (u.R.moved j false).checkC I.cv x.1.b x.1.cap (p.port.map (·.2)) p L = true → (p.port.map (·.2)).take 4 = x.1.F.take 4 →
      u.inn I.o (u.R.port (val I.o) (wit L decW x.2)) rs → Checked
  | mg {p L} : FR [0, 0] → (mgR P).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (x.1.F.drop 14).take 4) p L = true → Checked
  | mv {m p L} : FR [0] → (mvR P (m + 1)).checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true → Checked
  | seal : FR [0] → x.1.F.take 4 = (x.1.F.drop 4).take 4 → Checked
  | lj {m p L} : FR [0, 1] → (ljR d alg m).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (x.1.F.drop 14).take 4) p L = true → Checked
  | rj {m a p L} : FR [0, 2] → (rjR false m a).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (x.1.F.drop 14).take 4) p L = true → Checked
  | jn {m a p L} : FR [0] → (rjR true m a).checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true → Checked
  | wq {p L} : FR [2] → wrapR.checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true → Checked
  | sgx {q p L} : FR [0] → (sgR d alg).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ q) p L = true → X.sg ((wit L decW x.2).w 8) ((wit L decW x.2).w 10) → Checked
  | rlBare {m q p L} : FR [0] → (WideDebts.rlR P d alg false m).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ q) p L = true → X.sg ((wit L decW x.2).w (P.lgE + 51)) ((wit L decW x.2).w (P.lgE + 53)) → Checked
  | rl {m kt t0 t1 fd p L p' L'} {q : D Nat} : FR [0] → (∀ a, tfB kt t0 t1 a → X.tf a) → (WideDebts.rlR P d alg true m).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (q.l ++ p'.port.map (·.2))) p L = true →
      CompiledCircuits.check (tableC x.1.b) x.1.cap (tfS kt t0 t1) fd p' L' = true → X.sg ((wit L decW x.2).w (P.lgE + 51)) ((wit L decW x.2).w (P.lgE + 53)) → Checked
  | null {os ds q p L} : FR [] → (RecursiveSoundness.gR d alg false os).checkD I.cv x.1.b x.1.cap ds p L = true → p.port.map (·.2) = x.1.F.take 8 ++ q →
      (∀ i ∈ os, X.sg ((wit L decW x.2).w i) ((wit L decW x.2).w (i + 2))) → Checked
  | wide {T fd k m n e y u t p q a} : SatT Lg T x → 16 < x.1.g.n → x.1.pub → κ x.1.g.id = 0 → Slots κ x (.replicate k 0) → (m = 0 ∨ m = k ∧ 0 < k ∧ 0 < n) →
      CompiledCircuits.check T x.1.cap (stmW x.1.g ns) fd x.1.p x.1.L = true → wideC P I.cv T fd x.1.cap k m n e x.1.F y u t p q a = true → Checked
  | dn {T fd} : SatT Lg T x → 16 < x.1.g.n → x.1.pub → κ x.1.g.id = 0 → Slots κ x [0] → CompiledCircuits.check T x.1.cap (stmW x.1.g ns) fd x.1.p x.1.L = true → x.1.F.take 4 = (x.1.F.drop 4).take 4 → Checked
  | lk {T fd} : SatT Lg T x → x.1.g.n = 10 → x.1.g.ks = [] → std I.cv 1054 → κ x.1.g.id = 1 → CompiledCircuits.check T x.1.cap (lkS x.1.g.id ka (I.cv 1054)) fd x.1.p x.1.L = true →
      (∀ a b, (grp (x.1.F.map x.2)).map decW = [a, b] → X.lrel a b) → Checked
  | ra {T fd n q a} : SatT Lg T x → x.1.g.n = 10 → x.1.g.ks = [] → κ x.1.g.id = 2 → CompiledCircuits.check T x.1.cap (plS x.1.g.id ka) fd x.1.p x.1.L = true → (raR n).checkT I.cv T fd x.1.cap (x.1.F ++ q) a = true →
      (∀ l : List ((W4 × W4) × Bool), (grp (q.map x.2)).map decW = l.flatMap (fun y => [y.1.1, y.1.2]) → ∀ y ∈ l, X.rr y.1.1 y.1.2) → Checked
variable {Lg I P Hs d alg X κ ka x ns} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (on : ∀ c, P.off c = false)
theorem Slots.kind {ks} (h : Slots κ x ks) (g : ∀ o ∈ x.1.g.ks, x.σ o 0 ∈ x.1.g.ids.getD (o / 1000 - 1) []) {i k} (e : ks[i]? = some k) : κ (x.σ (1000 * (i + 1)) 0) = k := by
  have l := (List.getElem?_eq_some_iff.1 e).1
  have := g (1000 * (i + 1)) (List.mem_map.2 ⟨i, List.mem_range.2 (h.1 ▸ l), by omega⟩)
  rw [show 1000 * (i + 1) / 1000 - 1 = i by omega] at this; exact h.2 i k e _ this
include hL
theorem Framed.elim {ks} (h : Framed Lg κ x ns ks) : Frm x ns ∧ x.2 173 = x.1.g.id ∧ ∀ i k, ks[i]? = some k → κ (x.σ (1000 * (i + 1)) 0) = k := by
  obtain ⟨s, l, -, -, sl, c | ⟨_, c⟩⟩ := h
  · exact ⟨frm hL s c l, (idsDebt hL s c).1, fun _ _ => sl.kind (idsDebt hL s c).2⟩
  · have z := frmM hL s c l; exact ⟨z.1, z.2.1, fun _ _ => sl.kind fun o m => (z.2.2 o m).1⟩
/-- V with its history behind a port -/
theorem pay_appDebt (s : x.Sat Lg) (k : Frm x ns) (i : κ x.1.g.id = 0) {u : Cut P Hs} (o : u.Ok I.o) {j p L rs} (c : (u.R.moved j false).checkC I.cv x.1.b x.1.cap (p.port.map (·.2)) p L = true)
    (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) (n : u.inn I.o (u.R.port (val I.o) (wit L decW x.2)) rs) : let y := u.inp (wit L decW x.2); AppDebt I P Hs d alg X κ x 300 [.baseStep (.v y.1 (fill y.2 rs))] := by
  intro y
  have r := relC_sound hL I.real s.1 s.2.1 s.2.2 (moved_nat o.natural j false) c
  have e := List.forall_mem_append.1 r.1; have w := r.2.2.symm
  rw [← List.take_append_drop 4 (p.port.map _), f, List.map_append, List.map_take, k.2.2] at w
  exact oneDebt i ((List.cons.inj w).1.trans (eq_of_beq (a := (wit L decW x.2).w (j + 1)) (e.2 _ (.head _)))) fun _ _ =>
    Option.isSome_iff_exists.2 ⟨_, o.join box y rs ((VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _)) ((live_ok P).1 e.1) n⟩
/-- the list of one row leaf, passed on -/
theorem wq_appDebt (s : x.Sat Lg) (k : Frm x ns) (b : x.1.pub) (i : κ x.1.g.id = 0) (t : κ (x.σ 1000 0) = 2) (n : x.1.g.kids = 1) {p L} (c : wrapR.checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true) :
    ∃ u, AppDebt I P Hs d alg X κ x 300 [.q [u]] := by
  have e := (relC_sound hL I.real s.1 s.2.1 s.2.2 (fun h _ => ⟨rfl, rfl, by simp only [wrapR, List.map_cons, List.map_nil, h.H, h.z]; rfl⟩) c).2.2
  rw [List.map_take, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; have e2 := (List.cons.inj e).1
  have m : 1000 ∈ x.1.g.ks := by rw [Cfg.ks, n]; exact .head _
  by_cases h : ∃ u, (LedgerRules.RecursiveRows.chain I.o (zero I.o) u).1 = decW (d4 (x.σ 1000) 6)
  · obtain ⟨u, h⟩ := h
    refine ⟨u, oneDebt i (e1.symm.trans ?_) fun _ g => List.all_eq_true.2 (List.forall_mem_singleton.2 (ck_of (List.contains_iff_mem.2 (.tail _ (h ▸ t ▸ g b 1000 m)))))⟩
    simp only [WideDebts.St.root, List.flatten_cons, List.flatten_nil, List.append_nil, h, ← e2]; rfl
  · refine ⟨[], fun us _ g => (h ?_).elim⟩
    obtain ⟨y, a, z⟩ := List.mem_map.1 (t ▸ g b 1000 m); have a := (List.mem_filter.1 a).2
    cases y <;> first | exact ⟨_, z⟩ | cases a
include on
theorem Checked.good (e : x.1.g.ka = ka) (h : Checked Lg I P Hs d alg X κ ka x ns) : ∃ r, GoodRank I P Hs d alg X κ ka (x, ns, r) := by
  have node : ∀ {ks r}, Framed Lg κ x ns ks → AppDebt I P Hs d alg X κ x 300 r → ∃ r, GoodRank I P Hs d alg X κ ka (x, ns, r) := fun f a => ⟨_, (f.elim hL).2.1, e, .inl ⟨(f.elim hL).1, a⟩⟩
  cases h with
  | value f hH k c g r =>
    have n : x.1.pub → x.1.g.ks = [] := fun _ => by rw [Cfg.ks, f.2.2.2.2.1.1]; rfl
    exact node f (v_appDebt (sg := fun _ _ => true) (lk := fun _ _ => true) (rr := fun _ _ => true) f.2.2.2.1 n (v_app2 (v_app (Au := box) hL f.1 k hH c g r) n r))
  | pay f o c g r => exact node f (pay_appDebt hL f.1 (f.elim hL).1 f.2.2.2.1 o c g r)
  | wq f c => have z := f.elim hL; obtain ⟨_, a⟩ := wq_appDebt (P := P) (Hs := Hs) (d := d) (alg := alg) (X := X) hL f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 c; exact node f a
  | dn s l b i sl k c => have z := frmW hL s k l; exact ⟨_, idW hL s k, e, .inl ⟨z.1, seal_appDebt z.1 b i (sl.kind z.2 (i := 0) rfl) sl.1 c⟩⟩
  | mg f c => have z := f.elim hL; exact (mg_appDebt hL f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 (z.2.2 1 _ rfl) c).elim fun _ => node f
  | mv f c => have z := f.elim hL; exact (mv_appDebt hL f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 c).elim fun _ => node f
  | «seal» f c => have z := f.elim hL; exact node f (seal_appDebt z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 c)
  | lj f c => have z := f.elim hL; obtain ⟨_, _, _, a⟩ := lj_appDebt hL on f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 (z.2.2 1 _ rfl) c; exact node f a
  | rj f c => have z := f.elim hL; obtain ⟨_, _, a⟩ := rj_appDebt hL on f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 (z.2.2 1 _ rfl) c; exact node f a
  | jn f c => have z := f.elim hL; obtain ⟨_, a⟩ := jn_appDebt hL on f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 c; exact node f a
  | sgx f c g => have z := f.elim hL; obtain ⟨_, _, a⟩ := (sg_appDebt hL on f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 c).2 g; exact node f a
  | rlBare f c g => have z := f.elim hL; obtain ⟨_, _, a, -⟩ := (rl_app_bare hL on f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 c).2 g; exact node f a
  | rl f t c c' g => have z := f.elim hL; obtain ⟨_, _, a⟩ := (rl_appDebt hL on f.1 z.1 f.2.2.1 f.2.2.2.1 (z.2.2 0 _ rfl) f.2.2.2.2.1.1 t c c').2 g; exact node f a
  | null f c p g => have z := f.elim hL; obtain ⟨_, _, a⟩ := (nul_appDebt hL on f.1 z.1 f.2.2.2.1 f.2.2.2.2.1.1 c p).2 g; exact node f a
  | wide s l b i sl c k w =>
    have z := frmW hL s k l; have j := sl.1.trans List.length_replicate
    obtain ⟨_, -, a⟩ := wide_appDebt (Hs := Hs) (d := d) (alg := alg) (X := X) hL s z.1 b i (fun o m => by
      obtain ⟨i, u, rfl⟩ := List.mem_map.1 m
      have := sl.kind z.2 (i := i) (k := 0) (by rw [List.getElem?_replicate, ite_eq_left (j ▸ List.mem_range.1 u)])
      rwa [Nat.mul_succ] at this) j c w
    exact ⟨_, idW hL s k, e, .inl ⟨z.1, a⟩⟩
  | lk s n z t i k g => obtain ⟨a, b, _, _, c, f⟩ := lk_appDebt (P := P) (Hs := Hs) (d := d) (alg := alg) (X := X) hL s t i k; exact ⟨_, b, e, .inr ⟨n ▸ a, z, f (g _ _ c)⟩⟩
  | ra s n z i k c g => obtain ⟨a, b, _, u, f⟩ := ra_appDebt (P := P) (Hs := Hs) (d := d) (alg := alg) (X := X) hL s i k c; exact ⟨_, b, e, .inr ⟨n ▸ a, z, f (g _ u)⟩⟩
/-- l lists circuits with assignments, each Checked, and each child slot is tied to a later entry. m is the header that Check hashes, and h1 to h3 are Check's own tests.
    Then headers collide or an assignment opens the trapdoor target in its circuit's frame, or the target (t0, t1) has a preimage, or some derivation meets the hypothesis of whole_debts. -/
theorem checked_ev {vr c p m y ls a row kt t0 t1} {l : List (Ob × List Nat)} (tf : ∀ z, X.tf z → tfB kt t0 t1 z) (g : ∀ x ∈ l, x.1.1.g.ka = ka ∧ Checked Lg I P Hs d alg X κ ka x.1 x.2) (k : Links (l.map (·.1))) (u : y ∈ l.map (·.1))
    (e : kx (fV realC) 0 m.1 m.2 ka = d4 y.2 169) (i : κ (y.2 173) = 0) (r : decW (d4 (m : Nat × (Nat → K)).2 6) = WideDebts.it I.o (LedgerRules.RecursiveRows.parts I.o c ls).1 a)
    (h1 : ∀ y ∈ p, y.2.2 = a) (h2 : ((⟨ls, a, row, []⟩ : WideDebts.Ev W4).els I.o P p).map (·.1) ⊆ ls.flatten) (h3 : ∀ y ∈ p, ∀ x, row y.1 = some x → vr x.1 x.2) :
    LostHeader ka m (l.map fun x => (x.1, x.2, [])) ∨ (∃ z, tfB kt t0 t1 z) ∨ ∃ s, (⟨ls, a, row, s⟩ : WideDebts.Ev W4).Ok I.o P Hs d alg X vr c p ∧ WideDebts.stps I.o P s = [] := by
  classical
  let f : Ob × List Nat → ODebt := fun x => (x.1, x.2, if h : ∃ r, GoodRank I P Hs d alg X κ ka (x.1, x.2, r) then h.choose else [])
  have w : (l.map f).map (·.1) = l.map (·.1) := by rw [List.map_map]; rfl
  have := ev_ok (Hs := Hs) (d := d) (alg := alg) (X := X) (l := l.map f) (row := row) (vr := vr) (p := p) on (List.forall_mem_map.2 fun x m => by
    have h := (g x m).2.good hL on (g x m).1; simp only [f, h, dite_true]; exact h.choose_spec) (w ▸ k) (w ▸ u) e i r h1 h2 h3
  rw [List.map_map] at this
  exact this.imp_right (.imp (fun ⟨_, _, t⟩ => ⟨_, tf _ t⟩) (⟨_, ·⟩))
end CompiledCircuits.FrameRows
#print axioms CompiledCircuits.FrameRows.checked_ev
