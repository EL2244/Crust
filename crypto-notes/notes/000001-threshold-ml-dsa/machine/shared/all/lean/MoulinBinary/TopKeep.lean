import Small.Keep
import MoulinBinary.TopKeepA
import MoulinBinary.Ends
import MoulinBinary.Sizes
import Small.Top
/-! An entire call of an entry that keeps its store. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {D : Data} {keeps : List (Nat × EntryInfo)} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source}
theorem swept_eq {c : Call} (h : Two c.T) {w : Nat} (e : c.work = w) : sweptAt c.T c.P w c.I.stack = c.swept := by
  have k : ∀ r < 64, (r ∈ c.T.free ∧ r ∉ saved c.T ↔ r ∈ c.T.free ∧ r ≠ 30) := by rcases h with t | t <;> rw [t] <;> decide
  rw [sweptAt, Call.swept, e, List.append_assoc _ (List.replicate c.I.stack 0), List.replicate_append_replicate]
  congr 3
  refine List.map_congr_left fun r hr => ?_
  simp only [k r (List.mem_range.1 hr), Call.top, Call.over, over]
  split
  · rename_i z; rw [z]
  · rfl

theorem entire_kept (hL : Lowers (D.cfg vec)) (hW : Walks) (hS : S.Ok) (h : D.Ok vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E)
    (hk : D.keepOk keeps p = true) {c : Call} (hc : OfKeep D keeps p c) {s0 : State} {ins} (hR : c.Ready s0 ins) (O : Oracle) (hn : Ev.fault ∉ trace O p ins)
    (ho : onStore true p.body = true) (he' : D.endsOk vec p = true ∨ ins.take 2 = [[], []])
    {N F : Next} (hN : Covers c N) (hC : Calls c N F (D.failed c.P.code)) (hF : ∀ {s n l s'}, ¬F s n l s')
    (hH : ∀ f a d k i, D.hook f = some (a, d, k) → D.tbl f = some i → ∀ vs fp s r, hook (c.env O (D.callee vec S)) d k vs s = some r →
      Runs c N F s0.mem i (fun _ => hookLeak c.P.code a) true vs fp s r.1 r.2.1 none r.2.2) :
    ∃ n u m, n < fuel ∧ Steps N n s0 u m ∧ m.ip = c.P.back ∧
      (let y := final (ins.getD 0 [], ins.getD 1 []) u; c.last m = [.leak (c.swept ++ y.1 ++ y.2)]) ∧
      ((D.held keeps vec S p c.P c.lens).feed (trace O p ins)).1 = u ++ [.leak c.swept] ∧ noLeak u = marks O p ins := by
  have g := hk
  unfold Data.keepOk at g
  split at g
  case h_2 => cases g
  rename_i i γ a L hi hg
  clear g
  have he : c.entry = a ∧ c.work = γ.w + γ.w' := by have := hc.entry; rw [hg] at this; exact Prod.mk.inj this
  obtain ⟨hG, ns, cost⟩ := kept_of hS h hp hk hR hc.T hc.I hc.head hg hi he (lens_six hR (hS.entry _ hp).2.1 hn)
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
  rw [hc.durable, upTo_always] at r2 r3
  obtain ⟨n1, m1, a1, a2, a3, a4⟩ := keep_in hR hN hG q
  obtain ⟨n2, u2, m2, b1, b2, b3⟩ := walks_kept hW h hc hR O hN hC hH _ _ q i _ _ _ u b s' cq hi (params_length hc.head hy hps hR e2 (lens_six hR e2 hn))
    rfl r1 _ _ 0 m1 a3 nofun
  simp only [Bool.and_false, Bool.false_eq_true, if_false] at b3
  obtain ⟨l1, -, l2⟩ := b3
  have lay := hR.lay
  have st : c.rights.stack.1 ≤ c.low - over c.T ∧ c.low - over c.T + c.over = c.low ∧ c.low + pace c.T * (stored c.T).length = c.top := by
    have := hG.stack.1; have := hR.stack.1
    have : over c.T = c.over := rfl
    show c.top - c.I.stack ≤ _ ∧ _
    unfold Call.low; omega
  have keep : ∀ a, c.low ≤ a → a < c.top + c.over → rd m2.mem a = rd m1.mem a := fun a x z => by
    refine l1.frame a ?_ (fun k => ?_) (by omega) (lay.own (by omega) z)
    · refine Bool.eq_false_iff.2 fun k => lay.st (by omega) z (inside_right (inside_mono k fun r hr => mem_drop_write hr))
    · exact lay.st (by omega) z (inside_right (inside_work k.1 (by omega)))
  have pc : 8 ≤ pace c.T := by unfold pace; split <;> omega
  obtain ⟨n3, m3, c1, c2, c3, c4⟩ := keep_out hR hN hG m2
    ⟨l1.regs.1, l1.size.trans a3.size, fun a k => by
      rw [l1.frame a (Bool.eq_false_iff.2 fun k' => lay.rw k (inside_mono k' fun r hr => mem_drop_write hr))
        (fun k' => lay.rw k (inside_work k'.1 (by omega))) (fun k' => lay.st k'.1 (by omega) (inside_left k))
        (own_rw (inside_left k))]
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
  have mk : noLeak u2 = noLeak u := (l2 .done fun _ => .get fun _ => .done).marks
  have sw : sweptAt c.T c.P (γ.w + γ.w') c.I.stack = c.swept := swept_eq (hc.T ▸ h.two) he.2
  have held : final (ins.getD 0 [], ins.getD 1 []) u =
      (bytes m2.mem (c.P.arr.getD 0 0) (c.lens.getD 0 0), bytes m2.mem (c.P.arr.getD 1 0) (c.lens.getD 1 0)) := by
    rcases he' with k | k
    · simp only [Data.endsOk, hq, Option.any_some] at k
      have v : c.args.drop 2 = c.P.arr.getD 0 0 :: c.lens.getD 0 0 :: c.P.arr.getD 1 0 :: c.lens.getD 1 0 :: c.args.drop 6 := by
        have := congrArg (List.drop 2) (List.take_append_drop 6 c.args)
        rw [hG.args.2.2] at this
        exact this.symm
      have o : ∀ j, isOut j = true → (c.env O (D.callee vec S)).P j = some (.out j) := fun j e => by
        show D.callee vec S j = _
        simp only [Data.callee, e, if_true]
      rw [ends_run (fun j => congrFun hc.durable j) (o 1 rfl) (o 3 rfl) k (by show Ir.bind _ (_ :: _) = _; rw [v]) r1]
      have wr := (keep_geo hR hG a4).write
      have ag : ∀ a n, (a, n) ∈ c.rights.write.drop 1 → bytes s'.mem a n = bytes m2.mem a n := fun a n k =>
        bytes_congr fun x y y' => l1.agree.2.2 x (inside_right (inside_sub (inside_self k) y (by omega)))
      exact Prod.ext (ag _ _ (by simp [wr])) (ag _ _ (by simp [wr]))
    · rw [final_congr r2, hR.lens.1]
      match ins, k with
      | _ :: _ :: l, k => cases k; exact final_empty (trace_fit O ho [] [] l)
  refine ⟨n1 + n2 + n3, _, m3, ?_, (a2.trans (b2.elim id fun ⟨_, _, _, _, _, _, _, f, _⟩ => (hF f).elim)).trans c2, c3, ?_, ?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add a1 (Nat.le_trans b1 cost)) c1) (by decide +kernel)
  · rw [c4, sw, final_congr (u := u) (by rw [noLeak_append, noLeak_append, no_marks, no_marks, mk]; simp), held]
  · refine Turns.last ?_
    simp only [Data.held, hq, hy, hi, hg]
    rw [← hc.durable]
    refine (r3.comp (b' := .done) ?_ :)
    rw [← sw, ← ns, ← hc.T, ← he.1, show D.stack = c.I.stack by rw [hc.I]; rfl]
    exact ((((turns_puts _ _).trans (Turns.put_one _ _)).trans (l2 _ _)).trans (turns_puts _ _)).cast (by simp)
      (by simp only [List.map_append, List.append_assoc]; rfl)
  · rw [noLeak_append, noLeak_append, no_marks, no_marks, mk, r2]; simp [marks]

end Small
