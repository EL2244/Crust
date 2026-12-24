import SpongeEnd.Shows
import Sponge.FullMain
import MoulinBinary.TopKeep
/-! An entire call of an entry that keeps its store, for the program in which ML-KEM asks oracles. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open KCode.Ora (asks asking)

variable {D : Data} {keeps : List (Nat × EntryInfo)} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source} {k : Nat}
  {g : Nat → Nat → Nat → Nat → Processor.K Unit}
/-- As OfKeep, with a hook at k besides. -/
structure OfKeepOn (D : Data) (keeps : List (Nat × EntryInfo)) (k : Nat) (p : Proc) (c : Call) : Prop where
  T : c.T = D.T
  I : c.I = D.imageOn k
  head : c.head = p.head
  entry : (c.entry, c.work) = ((D.keep keeps p.head).map fun g => (g.2.1, g.1.w + g.1.w')).getD (0, 0)
  durable : c.durable = fun _ => true
theorem kept_on (hS : S.Ok) (h : D.Ok vec S) (hK : D.PermOk S.core k) (hk' : ∀ x ∈ keeps, D.off x.2.part ≠ k) {p : Proc}
    (hp : (key p.head.name, p) ∈ S.E) (hk : D.keepOk keeps p = true) {c : Call} {s0 : State} {ins} (hR : c.Ready s0 ins) (hT : c.T = D.T)
    (hI : c.I = D.imageOn k) (hh : c.head = p.head) {γ : EntryInfo} {a : Nat} {L : Ops} {i : Info} (hg : D.keep keeps p.head = some (γ, a, L))
    (hi : D.tbl (key p.head.name) = some i) (he : c.entry = a ∧ c.work = γ.w + γ.w') (h6 : c.lens.length = 6) :
    KeepEntryInfo c s0.mem γ.w γ.w' i L ∧ c.args.length - c.T.args.length = onStack D.T p.head ∧ i.cost ≤ 2 ^ 1000 := by
  have ch : Chain c s0.mem c.entry L := by
    simp only [Data.keepOk, hi, hg, Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    simp only [Data.keep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨g', e0, _, e, k'⟩ := hg
    cases k'
    obtain ⟨n, v, e1, -⟩ := code_of e
    have ea : D.off γ.part = a := by cases e1; rfl
    exact he.1 ▸ chain_near hK hR hT (hI ▸ near_on) h.two e hk.1.1.1.2 (ea ▸ hk' _ (mem_of_lookup e0))
  obtain ⟨T, I, P, en, wk, hd, ls, du, ju, id⟩ := c
  cases hI
  obtain ⟨a1, a2⟩ := kept_of (c := ⟨T, D.image, P, en, wk, hd, ls, du, ju, id⟩) hS h hp hk
    ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7, hR.8, hR.9, hR.10⟩ hT rfl hh hg hi he h6
  exact ⟨⟨a1.1, a1.2, ch, a1.4, a1.5, a1.6, a1.7⟩, a2⟩

theorem entire_on (hL : Lowers (D.cfg5 vec)) (hS : S.Ok) (h : D.Ok vec S) (hF : D.FullOk vec S) (hK : D.PermOk S.core k)
    (hk' : ∀ x ∈ keeps, D.off x.2.part ≠ k) {p : Proc} (hp : (key p.head.name, p) ∈ S.E) (hk : D.keepOk keeps p = true) {c : Call}
    (hc : OfKeepOn D keeps k p c) {s0 : State} {ins} (hR : c.Ready s0 ins) (O : Oracle) (hn : Ev.fault ∉ trace O (asking p) ins)
    (ho : onStore true (asking p).body = true) (he' : (∀ q, D.fn vec S (key p.head.name) = some q → ends q = true) ∨ ins.take 2 = [[], []])
    {N : Next} (hN : Covers c N) (hC : Calls c N (fun _ _ _ _ => False) (D.failed c.P.code))
    (hH : ∀ f a d j i, D.hook f = some (a, d, j) → D.tbl f = some i → ∀ vs fp s r, hook (c.env O (D.callee5 vec S)) d j vs s = some r →
      Runs c N (fun _ _ _ _ => False) s0.mem i (fun _ => hookLeakIn (D.spongeOn S k) d c.P.code a) true vs fp s r.1 r.2.1 none r.2.2)
    (hA : ∀ q i, D.shaFn vec = some q → D.tbl ks = some i → ∀ d vs fp s t b s', vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O (D.callee5 vec S)) d q fp s = some (t, b, s') →
      Runs c N (fun _ _ _ _ => False) s0.mem i (fun _ => g c.P.code) false vs fp s t b (some (q.res.val s')) s') :
    ∃ n u m, n < fuel ∧ Steps N n s0 u m ∧ m.ip = c.P.back ∧
      (let y := final (ins.getD 0 [], ins.getD 1 []) u; c.last m = [.leak (c.swept ++ y.1 ++ y.2)]) ∧
      ((D.held5 keeps vec S k g p c.P c.lens).feed (trace O (asking p) ins)).1 = u ++ [.leak c.swept] ∧
      noLeak u = noLeak (trace O (asking p) ins) := by
  have z := hk
  unfold Data.keepOk at z
  split at z
  case h_2 => cases z
  rename_i i γ a L hi hg
  clear z
  have he : c.entry = a ∧ c.work = γ.w + γ.w' := by have := hc.entry; rw [hg] at this; exact Prod.mk.inj this
  have h6 : c.lens.length = 6 := lens_six (p := asking p) hR (by rw [asking_entry hS hF hp]; exact (hS.entry _ hp).2.1) hn
  obtain ⟨hG, ns, cost⟩ := kept_on hS h hK hk' hp hk hR hc.T hc.I hc.head hg hi he h6
  obtain ⟨q, flow, y, n, fq, hq, hy, hy', cq, u, b, s', r1, r2, r3⟩ := lowers5 hL hS h hF hp (c := c) (by rw [hc.I]; rfl) hc.head hi
    (by rw [he.2]; exact hG.work.2.2.2.2) hR O hn
  rw [hc.durable, upTo_always] at r2 r3
  obtain ⟨n1, m1, a1, a2, a3, a4⟩ := keep_in hR hN hG q
  obtain ⟨n2, u2, m2, b1, b2, b3⟩ := walks5 h hF hK hc.T hc.I hR O hN hC hH hA _ _ q i _ _ _ u b s' cq hi
    (params_length hc.head hy rfl hR (hS.entry _ hp).2.1 h6) rfl r1 _ _ 0 m1 a3 nofun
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
    · replace k := k q fq
      have v : c.args.drop 2 = c.P.arr.getD 0 0 :: c.lens.getD 0 0 :: c.P.arr.getD 1 0 :: c.lens.getD 1 0 :: c.args.drop 6 := by
        have := congrArg (List.drop 2) (List.take_append_drop 6 c.args)
        rw [hG.args.2.2] at this
        exact this.symm
      have o : ∀ j ∈ [1, 2, 3], (c.env O (D.callee5 vec S)).P j = some (.out j) := (linked5 hS h hF hp).outs
      rw [ends_run (fun j => congrFun hc.durable j) (o 1 (by decide)) (o 3 (by decide)) k (by show Ir.bind _ (_ :: _) = _; rw [v]) r1]
      have wr := (keep_geo hR hG a4).write
      have ag : ∀ a n, (a, n) ∈ c.rights.write.drop 1 → bytes s'.mem a n = bytes m2.mem a n := fun a n k =>
        bytes_congr fun x y y' => l1.agree.2.2 x (inside_right (inside_sub (inside_self k) y (by omega)))
      exact Prod.ext (ag _ _ (by simp [wr])) (ag _ _ (by simp [wr]))
    · rw [final_congr r2, hR.lens.1]
      match ins, k with
      | _ :: _ :: l, k => cases k; exact final_empty (trace_fit O ho [] [] l)
  refine ⟨n1 + n2 + n3, _, m3, ?_, (a2.trans (b2.elim id fun ⟨_, _, _, _, _, _, _, f, _⟩ => f.elim)).trans c2, c3, ?_, ?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add a1 (Nat.le_trans b1 cost)) c1) (by decide +kernel)
  · rw [c4, sw, final_congr (u := u) (by rw [noLeak_append, noLeak_append, no_marks, no_marks, mk]; simp), held]
  · refine Turns.last ?_
    simp only [Data.held5, hq, hy', hi, hg]
    rw [← hc.durable]
    refine (r3.comp (b' := .done) ?_ :)
    rw [← sw, ← ns, ← hc.T, ← he.1, show D.stack = c.I.stack by rw [hc.I]; rfl]
    exact ((((turns_puts _ _).trans (Turns.put_one _ _)).trans (l2 _ _)).trans (turns_puts _ _)).cast (by simp)
      (by simp only [List.map_append, List.append_assoc]; rfl)
  · rw [noLeak_append, noLeak_append, no_marks, no_marks, mk, r2]; simp
end Small
