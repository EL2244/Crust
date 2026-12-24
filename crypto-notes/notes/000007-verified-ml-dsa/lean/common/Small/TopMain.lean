import Small.TopLink
import Small.TopArgs
import Small.GlueIn
import Small.GlueOut
import Small.GlueStub
import Small.GlueHook
/-! An entire call, for any relations of steps that have the instructions, the calls of the shell and the hooks. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

variable {D : Data} {vec : Proc → Option (Fn × (Dyn → K Unit))} {S : Source}
def Data.ending (D : Data) (h : Head) (P : Place) : List (List Nat) :=
  match D.gate h with
  | some (g, a, L) => entryEnd D.T P (onStack D.T h) g.w g.w' D.stack a L
  | none => []
/-- c is an ideal call of the entry p of the image. -/
structure Of (D : Data) (p : Proc) (c : Call) : Prop where
  T : c.T = D.T
  I : c.I = D.image
  head : c.head = p.head
  entry : (c.entry, c.work) = ((D.gate p.head).map fun g => (g.2.1, g.1.w + g.1.w')).getD (0, 0)
  ideal : c.ideal = true
theorem no_marks (l : List (List Nat)) : noLeak (l.map .leak) = [] := by simp [noLeak, Ev.isLeak]

theorem walks_of (hW : Walks) (hS : S.Ok) (h : D.Ok vec S) {p : Proc} {c : Call} (hc : Of D p c) {s0 : State} {ins} (hR : c.Ready s0 ins)
    (O : Oracle) {N : Next} (hN : Covers c N) (hC : Calls c N)
    (hH : ∀ f a d k i, D.hook f = some (a, d, k) → D.tbl f = some i → ∀ vs fp s r, hook (c.env O (D.callee vec S)) d k vs s = some r →
      Runs c N s0.mem i (hookLeak c.P.code a) vs fp s r.1 r.2.1 none r.2.2) :
    ∀ d f q i vs fp s t b s', D.callee vec S f = some (.proc q) → D.tbl f = some i → vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O (D.callee vec S)) d q fp s = some (t, b, s') →
      Runs c N s0.mem i (leaks c.T c.P.code (D.frags vec S) (D.outs c.P) d f) vs fp s t b (some (q.res.val s')) s' := by
  have two : Two c.T := hc.T ▸ h.two
  refine hW c N O _ D.tbl _ _ s0 ins hR (hc.I ▸ unpack_lt _) two.ok hN (fun f q e => ?_) (fun f k e => ?_) fun f d k e => ?_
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
    obtain ⟨x, hx, rfl⟩ := m
    have k := (h.fns x hx).1
    simp only [Data.fnOk, a, Bool.and_eq_true, Option.isSome_iff_exists] at k
    obtain ⟨⟨g, k1⟩, k2⟩ := k
    obtain ⟨i, k3, -, k4⟩ := checked_of k1
    rw [k3] at k2
    exact ⟨i, g, k3, by simp only [Data.frags, e, k1], hc.T ▸ hc.I ▸ k4, fun _ => by rw [hc.I]; simpa using k2⟩
  · have o : isOut f = true ∧ k = f := by
      unfold Data.callee at e
      split at e
      · cases e; exact ⟨‹_›, rfl⟩
      · split at e
        · cases e
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e
    obtain ⟨o, rfl⟩ := o
    have o' : 1 ≤ k ∧ k ≤ 2 := by simpa [isOut] using o
    refine ⟨by simp only [Data.frags, e], fun i hi vs fp s r hr => ?_⟩
    have z := h.stubs k (by simp; omega)
    unfold Data.stubOk at z
    rw [Option.mem_def.1 hi] at z
    split at z
    · rename_i i' a L e1 e2
      cases e1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at z
      obtain ⟨⟨⟨⟨⟨rfl, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩ := z
      obtain ⟨u, -, e3⟩ := Option.bind_eq_some_iff.1 e2
      have : D.outs c.P k = stubLeak c.T c.P k i.at_ L := by funext fp sp ra; simp only [Data.outs, o, e2, if_true, hc.T]
      rw [this]
      exact stub_runs hR two hN hC o' (hc.T ▸ z2) (chain_of hR hc.T hc.I h.two e3 z3) ⟨z4, z5, z6⟩ O _ vs fp s r hr
    · cases z
  · have o : isOut f = false ∧ ∃ a, D.hook f = some (a, d, k) := by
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
    exact hH f a d k i o' hi vs fp s r hr

theorem entire (hL : Lowers (D.cfg vec)) (hW : Walks) (hS : S.Ok) (h : D.Ok vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E)
    {c : Call} (hc : Of D p c) {s0 : State} {ins} (hR : c.Ready s0 ins) (O : Oracle) (hn : Ev.fault ∉ trace O p ins)
    {N : Next} (hN : Covers c N) (hC : Calls c N)
    (hH : ∀ f a d k i, D.hook f = some (a, d, k) → D.tbl f = some i → ∀ vs fp s r, hook (c.env O (D.callee vec S)) d k vs s = some r →
      Runs c N s0.mem i (hookLeak c.P.code a) vs fp s r.1 r.2.1 none r.2.2) :
    ∃ n u m x, n < fuel ∧ Steps N n s0 u m ∧ m.ip = c.P.back ∧ c.last m = [.leak x] ∧ (∃ l, l ++ [x] = D.ending p.head c.P) ∧
      ((D.tr vec S p c.P).feed (trace O p ins)).1 = u ++ [.leak x] ∧ noLeak u = noLeak (trace O p ins) := by
  have g := h.gates _ hp
  unfold Data.gateOk at g
  simp only at g
  split at g
  case h_2 => cases g
  rename_i i γ a L hi hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  have he : c.entry = a ∧ c.work = γ.w + γ.w' := by have := hc.entry; rw [hg] at this; exact Prod.mk.inj this
  obtain ⟨hG, ns⟩ := gated_of hS h hp hR hc.T hc.I hc.head hg hi he (lens_four hR (hS.entry _ hp).2.1 hn)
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
  obtain ⟨u, b, s', r1, r2, r3⟩ := hL _ D.tbl _ p q flow y n ps i c O s0 ins e2 e3 hc.head (hc.I ▸ linked_of hS h hp) hq hy rk
    (by rw [he.2]; exact hG.work.2.2.2.2) hR hn
  obtain ⟨n1, m1, a1, a2, a3, a4⟩ := entry_in hR hN hG q
  obtain ⟨n2, u2, m2, b1, b2, l1, -, l2⟩ := walks_of hW hS h hc hR O hN hC hH _ _ q i _ _ _ u b s' cq hi (params_length hc.head hy hps hR e2 (lens_four hR e2 hn))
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
  refine ⟨_, _, m3, x, ?_, (a2.trans b2).trans c2, c3, c4, ⟨l, ?_⟩, ?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add a1 (Nat.le_trans b1 g.1.1.1.2)) c1) (by rw [fuel_eq]; decide +kernel)
  · rw [c5, ns]; simp only [Data.ending, hg, he.1, hc.T, hc.I, Data.image]
  · refine Turns.last ?_
    simp only [Data.tr, hq, hy, hi, hg]
    refine (r3.comp (b' := .done) ?_ :)
    rw [show ∀ u : Events, u ++ l.map .leak ++ [.leak x] = u ++ (l ++ [x]).map .leak by simp, c5, ← ns, ← hc.T, ← he.1, show D.stack = c.I.stack by rw [hc.I]; rfl]
    exact ((((turns_puts _ _).trans (Turns.put_one _ _)).trans (l2 _)).trans (turns_puts _ _)).cast (by simp) (by simp only [List.map_append, List.append_assoc]; rfl)
  · rw [noLeak_append, noLeak_append, (l2 fun _ => .get fun _ => .done).marks, r2, no_marks, no_marks, List.nil_append, List.append_nil]

end Small
