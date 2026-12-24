import Sponge.PermDef
import Small.TopMain
import Small.WalkFn
/-! Functions and entire calls with one more hook. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir
/-- As Walks, where a function may also be carried out by N in a way of its own. -/
theorem walksOn (c : Call) (N : Next) (O : Oracle) (P tbl G S) (s0 ins) (hR : c.Ready s0 ins) (hb : ∀ b ∈ c.I.bytes, b < 256) (hT : c.T.Ok)
    (hN : Covers c N)
    (hP : ∀ f q, P f = some (.proc q) → (∃ i g, tbl f = some i ∧ G f = some g ∧ Checked c.T c.I tbl i q g ∧
      (c.ideal = true → c.I.hooks.lookup i.at_ = none)) ∨ G f = none ∧ ∀ i ∈ tbl f, ∀ d vs fp s t b s', vs.length = q.ps.length →
        s.var = Ir.bind q.ps vs → run (c.env O P) d q fp s = some (t, b, s') → Runs c N s0.mem i (S f) vs fp s t b (some (q.res.val s')) s')
    (hO : ∀ f k, P f = some (.out k) → G f = none ∧ ∀ i ∈ tbl f, ∀ vs fp s r, out (c.env O P) k vs s = some r →
      Runs c N s0.mem i (S f) vs fp s r.1 r.2.1 none r.2.2)
    (hH : ∀ f d k, P f = some (.hook d k) → G f = none ∧ ∀ i ∈ tbl f, ∀ vs fp s r, hook (c.env O P) d k vs s = some r →
      Runs c N s0.mem i (S f) vs fp s r.1 r.2.1 none r.2.2) :
    ∀ d f q i vs fp s t b s', P f = some (.proc q) → tbl f = some i → vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O P) d q fp s = some (t, b, s') →
      Runs c N s0.mem i (leaks c.T c.P.code G S d f) vs fp s t b (some (q.res.val s')) s' := by
  have lk : ∀ d f, G f = none → leaks c.T c.P.code G S d f = S f := fun d f e => by
    cases d with
    | zero => rfl
    | succ d => funext fp sp ra; simp only [leaks, e]
  intro d
  induction d with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ e => nomatch e
  | succ d ih =>
    intro f q i vs fp s t b s' pf ti hl hv r
    rcases hP f q pf with ⟨i', g, a1, a2, ⟨count, len, H, a3, a4, a5⟩, a6⟩ | ⟨a1, a2⟩
    case inr => rw [lk _ f a1]; exact a2 i ti _ vs fp s t b s' hl hv r
    intro sp ra m en
    cases ti.symm.trans a1
    obtain ⟨n, u, m', b1, b2, b3, b4, b5⟩ := fn_sound (x := ⟨c, N, s0.mem, q.gap, q.frame, maskOf c.T, i, fp, sp, ra, s, m, leaks c.T c.P.code G S d⟩)
      (y := ⟨O, P, tbl, run (c.env O P) d⟩) hR.lay hN hT
      ⟨fun f q i a b vs fp s t z s' e1 e2 e3 => ih f q i vs fp s t z s' a b e1 e2 e3,
        fun f k i a b vs fp s r e => by have := (hO f k a).2 i b vs fp s r e; rwa [← lk d f (hO f k a).1] at this,
        fun f e k i a b vs fp s r g => by have := (hH f e k a).2 i b vs fp s r g; rwa [← lk d f (hH f e k a).1] at this⟩
      rfl rfl rfl a3 (fun j => chain_decodes hR.image.1 hb hT count a4 a5 a6 (j.imp id fun j => by have := hR.image.2; omega)) en hl hv r
    exact ⟨n, u, m', b1, b2, b3, fun e => ⟨(b4 e).1, fun v hv _ => by cases hv; exact (b4 e).2⟩, fun k => by simp only [leaks, a2]; exact b5 k⟩

variable {D : Data} {vec : Proc → Option (Fn × (Dyn → K Unit))} {S : Source} {k : Nat}
/-- I has the bytes of the image, and hooks of the image or at k. -/
def Near (D : Data) (k : Nat) (I : Image) : Prop := I.bytes = D.image.bytes ∧ ∀ h ∈ I.hooks, h ∈ D.image.hooks ∨ h.1 = k
theorem near_on : Near D k (D.imageOn k) := ⟨rfl, fun _ hh => (List.mem_append.1 hh).imp id fun e => by rw [List.mem_singleton.1 e]⟩
theorem near_at : Near D k (D.imageAt k) := ⟨rfl, fun _ hh => .inr (by rw [List.mem_singleton.1 hh])⟩
theorem Near.lookup {I : Image} (h : Near D k I) {a : Nat} (h1 : D.image.hooks.lookup a = none) (h2 : a ≠ k) : I.hooks.lookup a = none :=
  List.lookup_eq_none_iff.2 fun p hp => (h.2 p hp).elim (List.lookup_eq_none_iff.1 h1 p) fun e => by rw [e]; simpa using h2
theorem code_near (hK : D.PermOk S k) {I : Image} (hI : Near D k I) {α : Type} {j : Nat} {f : Nat → Nat → Nat → Option α} {x : α}
    (h : D.code j f = some x) : ∃ n v, f (D.off j) n v = some x ∧ window I (D.off j) n = v ∧ D.off j + n ≤ I.bytes.length ∧
      (D.T.pushes = true ∨ D.off j % 4 = 0) ∧ ∀ h ∈ I.hooks, h.1 ≤ D.off j ∨ D.off j + n ≤ h.1 + D.T.span := by
  unfold Data.code at h
  split at h
  case h_2 => cases h
  rename_i n v e
  rw [force_eq] at h
  split at h
  case isFalse => cases h
  rename_i g
  obtain ⟨a, b⟩ := window_part e g.1
  refine ⟨n, v, h, by rw [← a, window, window, hI.1], hI.1 ▸ b, g.2.1, fun y hy => (hI.2 y hy).elim
    (fun hy => by simpa using List.all_eq_true.1 g.2.2 y hy) fun e' => e' ▸ hK.parts j n v e⟩
theorem checked_near (hK : D.PermOk S k) {I : Image} (hI : Near D k I) {f : Nat} {q : Fn} {g : Frag} (h : D.frag f q = some g) :
    ∃ i, D.tbl f = some i ∧ ranked D.tbl i q = true ∧ Checked D.T I D.tbl i q g := by
  simp only [Data.frag, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, e, u, -, h⟩ := h
  obtain ⟨n, v, h, a, b, -, d⟩ := code_near hK hI h
  split at h
  case isFalse => cases h
  rename_i k
  rw [k.1] at a b d
  exact ⟨i, e, k.2, u.count, n, u.hints, a ▸ h, b, d⟩
theorem chain_near (hK : D.PermOk S k) {c : Call} {s0 : State} {ins} (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : Near D k c.I) (h2 : Two D.T)
    {j count a : Nat} {L : Ops} (h : D.ops j count = some (a, L)) (hh : D.image.hooks.lookup a = none) (hk : a ≠ k) : Chain c s0.mem a L := by
  obtain ⟨n, v, h, e, b, p, d⟩ := code_near hK hI h
  cases h
  have := hR.image.2
  rw [← e, ← hT]
  exact chain_decodes hR.image.1 (hI.1 ▸ unpack_lt _) (hT ▸ h2.ok) count b (hT ▸ d) (fun _ => hI.lookup hh hk)
    (p.imp (hT ▸ ·) (by omega))
theorem kf_out : isOut kf = false := by decide +kernel
/-- c is an ideal call of the entry p of the image with a hook at k besides. -/
structure OfOn (D : Data) (k : Nat) (p : Proc) (c : Call) : Prop where
  T : c.T = D.T
  I : c.I = D.imageOn k
  head : c.head = p.head
  entry : (c.entry, c.work) = ((D.gate p.head).map fun g => (g.2.1, g.1.w + g.1.w')).getD (0, 0)
  ideal : c.ideal = true
theorem walks_on (h : D.Ok vec S) (hK : D.PermOk S k) {p : Proc} {c : Call} (hc : OfOn D k p c) {s0 : State} {ins} (hR : c.Ready s0 ins)
    (O : Oracle) {N : Next} (hN : Covers c N) (hC : Calls c N)
    (hH : ∀ f a d k i, D.hook f = some (a, d, k) → D.tbl f = some i → ∀ vs fp s r, hook (c.env O (D.callee vec S)) d k vs s = some r →
      Runs c N s0.mem i (hookLeak c.P.code a) vs fp s r.1 r.2.1 none r.2.2) :
    ∀ d f q i vs fp s t b s', D.callee vec S f = some (.proc q) → D.tbl f = some i → vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O (D.callee vec S)) d q fp s = some (t, b, s') →
      Runs c N s0.mem i (leaks c.T c.P.code (D.frags vec S) (D.outs c.P) d f) vs fp s t b (some (q.res.val s')) s' := by
  have two : Two c.T := hc.T ▸ h.two
  have nr : Near D k c.I := hc.I ▸ near_on
  refine walks c N O _ D.tbl _ _ s0 ins hR (nr.1 ▸ unpack_lt _) two.ok hN (fun f q e => ?_) (fun f j e => ?_) fun f d j e => ?_
  · have e' := e
    unfold Data.callee at e'
    split at e'; · cases e'
    split at e'; · cases e'
    obtain ⟨q', a, b⟩ := Option.map_eq_some_iff.1 e'
    cases b
    have m : ∃ x ∈ S.E ++ S.L, x.1 = f := by
      unfold Data.fn Data.proc at a
      split at a
      · rename_i x e; obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 e; exact ⟨(f, x), by simp [e], rfl⟩
      · obtain ⟨x, e, -⟩ := Option.bind_eq_some_iff.1 a
        obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 e; exact ⟨(f, x), by simp [e], rfl⟩
    have ne : f ≠ kf := by
      rintro rfl
      simp [Data.fn, Data.proc, hK.outer.1, hK.outer.2] at a
    obtain ⟨x, hx, rfl⟩ := m
    have k := (h.fns x hx).1
    simp only [Data.fnOk, a, Bool.and_eq_true, Option.isSome_iff_exists] at k
    obtain ⟨⟨g, k1⟩, k2⟩ := k
    obtain ⟨i, k3, -, k4⟩ := checked_near hK nr k1
    rw [k3] at k2
    exact ⟨i, g, k3, by simp only [Data.frags, e, k1], hc.T ▸ k4, fun _ => nr.lookup (by simpa using k2) (hK.fns _ _ k3 ne)⟩
  · have o : isOut f = true ∧ j = f := by
      unfold Data.callee at e
      split at e
      · cases e; exact ⟨‹_›, rfl⟩
      · split at e
        · cases e
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e
    obtain ⟨o, rfl⟩ := o
    have o' : 1 ≤ j ∧ j ≤ 2 := by simpa [isOut] using o
    refine ⟨by simp only [Data.frags, e], fun i hi vs fp s r hr => ?_⟩
    have z := h.stubs j (by simp; omega)
    unfold Data.stubOk at z
    rw [Option.mem_def.1 hi] at z
    split at z
    · rename_i i' a L e1 e2
      cases e1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at z
      obtain ⟨⟨⟨⟨⟨rfl, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩ := z
      obtain ⟨u, -, e3⟩ := Option.bind_eq_some_iff.1 e2
      have : D.outs c.P j = stubLeak c.T c.P j i.at_ L := by funext fp sp ra; simp only [Data.outs, o, e2, if_true, hc.T]
      rw [this]
      exact stub_runs hR two hN hC o' (hc.T ▸ z2) (chain_near hK hR hc.T nr h.two e3 z3 (hK.fns _ _ hi fun e => by rw [e, kf_out] at o; cases o)) ⟨z4, z5, z6⟩
        O _ vs fp s r hr
    · cases z
  · have o : isOut f = false ∧ ∃ a, D.hook f = some (a, d, j) := by
      unfold Data.callee at e
      split at e
      · cases e
      · split at e
        · cases e; exact ⟨Bool.eq_false_iff.2 ‹¬isOut f = true›, _, ‹_›⟩
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e
    obtain ⟨o, a, o'⟩ := o
    refine ⟨by simp only [Data.frags, e], fun i hi vs fp s r hr => ?_⟩
    have : D.outs c.P f = hookLeak c.P.code a := by funext fp sp ra; simp [Data.outs, o, o']
    rw [this]
    exact hH f a d j i o' hi vs fp s r hr

theorem gated_on (hS : S.Ok) (h : D.Ok vec S) (hK : D.PermOk S k) {p : Proc} (hp : (key p.head.name, p) ∈ S.E) {c : Call} {s0 : State} {ins}
    (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : c.I = D.imageOn k) (hh : c.head = p.head) {g : Gate} {a : Nat} {L : Ops} {i : Info}
    (hg : D.gate p.head = some (g, a, L)) (hi : D.tbl (key p.head.name) = some i) (he : c.entry = a ∧ c.work = g.w + g.w')
    (h4 : c.lens.length = 4) :
    Gated c s0.mem g.w g.w' i L ∧ c.args.length - c.T.args.length = onStack D.T p.head := by
  have ch : Chain c s0.mem c.entry L := by
    have z := h.gates _ hp
    simp only [Data.gateOk, hi, hg, Bool.and_eq_true, Option.isNone_iff_eq_none] at z
    simp only [Data.gate, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨g', e0, _, e, k'⟩ := hg
    cases k'
    obtain ⟨n, v, e1, -⟩ := code_of e
    have ea : D.off g.part = a := by cases e1; rfl
    exact he.1 ▸ chain_near hK hR hT (hI ▸ near_on) h.two e z.1.1.1.1.1.1.1.1.1.1.1.2 (ea ▸ hK.gates _ (mem_of_lookup e0))
  obtain ⟨T, I, P, en, wk, hd, ls, ju, id⟩ := c
  cases hI
  obtain ⟨a1, a2⟩ := gated_of (c := ⟨T, D.image, P, en, wk, hd, ls, ju, id⟩) hS h hp
    ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩ hT rfl hh hg hi he h4
  exact ⟨⟨a1.1, a1.2, ch, a1.4, a1.5, a1.6, a1.7⟩, a2⟩
theorem entireOn (hL : Lowers (D.cfg vec)) (hS : S.Ok) (h : D.Ok vec S) (hK : D.PermOk S k) {p : Proc} (hp : (key p.head.name, p) ∈ S.E)
    {c : Call} (hc : OfOn D k p c) {s0 : State} {ins} (hR : c.Ready s0 ins) (O : Oracle) (hn : Ev.fault ∉ trace O p ins)
    {N : Next} (hN : Covers c N) (hC : Calls c N)
    (hH : ∀ f a d k i, D.hook f = some (a, d, k) → D.tbl f = some i → ∀ vs fp s r, hook (c.env O (D.callee vec S)) d k vs s = some r →
      Runs c N s0.mem i (hookLeak c.P.code a) vs fp s r.1 r.2.1 none r.2.2) :
    ∃ n u m x, n < fuel ∧ Steps N n s0 u m ∧ m.ip = c.P.back ∧ c.last m = [.leak x] ∧
      ((D.tr vec S p c.P).feed (trace O p ins)).1 = u ++ [.leak x] := by
  have g := h.gates _ hp
  unfold Data.gateOk at g
  simp only at g
  split at g
  case h_2 => cases g
  rename_i i γ a L hi hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  have he : c.entry = a ∧ c.work = γ.w + γ.w' := by have := hc.entry; rw [hg] at this; exact Prod.mk.inj this
  obtain ⟨hG, ns⟩ := gated_on hS h hK hp hR hc.T hc.I hc.head hg hi he (lens_four hR (hS.entry _ hp).2.1 hn)
  obtain ⟨e1, e2, e3, -⟩ := hS.entry _ hp
  obtain ⟨f1, f2, f3⟩ := h.fns _ (List.mem_append_left _ hp)
  simp only at e1 e2 e3 f1 f2 f3
  obtain ⟨q, flow, hq⟩ : ∃ q flow, lowFn (D.cfg vec) true p = some (q, flow) := by
    unfold Data.fnOk Data.fn at f1
    rw [e1] at f1
    cases e : lowFn (D.cfg vec) true p with
    | none => simp [e] at f1
    | some x => exact ⟨_, _, rfl⟩
  obtain ⟨y, n, ps, hy, hps⟩ : ∃ y n ps, frameOf (D.cfg vec) true p.head p.body = some (y, n, ps) ∧ q.ps = ps := by
    simp only [lowFn, Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
    obtain ⟨⟨y, n, ps⟩, a, _, -, _, -, b⟩ := hq
    cases b; exact ⟨y, n, ps, a, rfl⟩
  have fq : D.fn vec S (key p.head.name) = some q := by simp only [Data.fn, e1, hq, Option.map_some]
  have cq : D.callee vec S (key p.head.name) = some (.proc q) := by simp [Data.callee, f2, f3, fq]
  have rk : ranked D.tbl i q = true := by
    simp only [Data.fnOk, fq, Bool.and_eq_true, Option.isSome_iff_exists] at f1
    obtain ⟨⟨_, k⟩, -⟩ := f1
    obtain ⟨i', k1, k2, -⟩ := checked_of k
    rw [hi] at k1; cases k1; exact k2
  obtain ⟨u, b, s', r1, -, r3⟩ := hL _ D.tbl _ p q flow y n ps i c O s0 ins e2 e3 hc.head (by rw [hc.I]; have l := linked_of hS h hp; exact ⟨l.1, l.2, l.3, l.4⟩) hq hy rk
    (by rw [he.2]; exact hG.work.2.2.2.2) hR hn
  obtain ⟨n1, m1, a1, a2, a3, a4⟩ := entry_in hR hN hG q
  obtain ⟨n2, u2, m2, b1, b2, l1, -, l2⟩ := walks_on h hK hc hR O hN hC hH _ _ q i _ _ _ u b s' cq hi (params_length hc.head hy hps hR e2 (lens_four hR e2 hn))
    rfl r1 _ _ m1 a3
  have lay := hR.lay
  have st : c.rights.stack.1 ≤ c.low - over c.T ∧ c.low - over c.T + c.over = c.low ∧ c.low + pace c.T * (stored c.T).length = c.top := by
    have := hG.stack.1; have := hR.stack.1
    have : over c.T = c.over := rfl
    show c.top - c.I.stack ≤ _ ∧ _
    unfold Call.low; omega
  have keep : ∀ a, c.low ≤ a → a < c.top + c.over → rd m2.mem a = rd m1.mem a := fun a x z => by
    exact l1.frame a rfl (fun k => lay.st (by omega) z (inside_right (inside_work k.1 (by omega)))) (by omega) (lay.own (by omega) z)
  have pc : 8 ≤ pace c.T := by unfold pace; split <;> omega
  obtain ⟨n3, m3, l, x, c1, c2, c3, c4, c5⟩ := entry_out hR hN hG m2
    ⟨l1.regs.1, l1.size.trans a3.size, fun a k => by
      rw [l1.frame a rfl (fun k' => lay.rw k (inside_work k'.1 (by omega))) (fun k' => lay.st k'.1 (by omega) (inside_left k)) (own_rw (inside_left k))]
      exact a3.fixed a k⟩
    l1.ip (l1.regs.2.1.trans st.2.1)
    ⟨fun j r e => by
      have : j < (stored c.T).length := (List.getElem?_eq_some_iff.1 e).1
      have := Nat.mul_le_mul_left (pace c.T) (show j + 1 ≤ _ from this)
      have := Nat.mul_le_mul_right (j + 1) pc
      rw [← a4.1 j r e]
      exact load_same fun a x z => by rw [keep a (by omega) (by omega)],
    fun e => by
      have : c.over = 8 := by simp [Call.over, e]
      rw [← a4.2 e]
      exact load_same fun a x z => by rw [keep a (by omega) (by omega)]⟩
    fun r x z w => (l1.regs.2.2 r x z w).trans (a3.others r x z w)
  refine ⟨_, _, m3, x, ?_, (a2.trans b2).trans c2, c3, c4, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add a1 (Nat.le_trans b1 g.1.1.1.2)) c1) (by rw [fuel_eq]; decide +kernel)
  · refine Turns.last ?_
    simp only [Data.tr, hq, hy, hi, hg]
    refine (r3.comp (b' := .done) ?_ :)
    rw [show ∀ u : Events, u ++ l.map .leak ++ [.leak x] = u ++ (l ++ [x]).map .leak by simp, c5, ← ns, ← hc.T, ← he.1, show D.stack = c.I.stack by rw [hc.I]; rfl]
    exact ((((turns_puts _ _).trans (Turns.put_one _ _)).trans (l2 _)).trans (turns_puts _ _)).cast (by simp) (by simp only [List.map_append, List.append_assoc]; rfl)
end Small
