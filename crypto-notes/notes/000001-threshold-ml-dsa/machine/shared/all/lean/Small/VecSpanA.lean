import Small.VecMapB
import Small.LowT
import Small.LowLoop
/-! A loop with one store over a whole array: rounds in lanes up to a bound, and the entries that are left. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {V : VCtx} {x : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {W : Nat → Prop} {a i k lo n N lim : Nat} {e ix : Expr}
  {S : Nat → Lang.St} {val : Nat → Nat} {inv : VMap} {σ0 : Ir.St} {enter : Fn → Nat → Ir.St → Out} {frame : Nat} {c : Acc}

/-- The states between the rounds, with the words of their events. -/
theorem iter_words {O : Oracle} {dur : Nat → Bool} {c : Nat} (n : Nat) : ∀ {j T t r},
    Iter (fun j s => Big O dur (.put a ix e) ρ (s.set i j)) n j T c t r →
    ∃ (S : Nat → Lang.St) (val : Nat → Nat) (U : Nat → List (List Nat)), S 0 = T ∧ r = some (S n, c) ∧
      t = ((List.range' j n).flatMap U).map .leak ∧ ∀ l < n, (∃ w w', U (j + l) = [w, w', e.leak (ρ.view ((S l).set i (j + l)))]) ∧
      ∃ q, ix.eval (ρ.view ((S l).set i (j + l))) = some q ∧ q < (ρ.at a).len ∧ e.eval (ρ.view ((S l).set i (j + l))) = some (val l) ∧
        S (l + 1) = ((S l).set i (j + l)).change (ρ.at a).a (wr · ((ρ.at a).off + q) (val l)) := by
  induction n with
  | zero => rintro j T _ _ ⟨rfl, rfl⟩; exact ⟨fun _ => T, fun _ => 0, fun _ => [], rfl, rfl, rfl, nofun⟩
  | succ n ih =>
    rintro j T t r ⟨_, _, ⟨q, v, _, ⟨h1, rfl⟩, h2, h3, rfl, rfl⟩, t2, h4, rfl⟩
    obtain ⟨S, val, U, e0, rfl, rfl, e2⟩ := ih h4
    refine ⟨fun l => match l with | 0 => T | l + 1 => S l, fun l => match l with | 0 => v | l + 1 => val l,
      fun z => if z = j then [ix.leak (ρ.view (T.set i j)), [q], e.leak (ρ.view (T.set i j))] else U z, rfl, rfl, ?_, fun l hl => ?_⟩
    · rw [List.range'_succ, List.flatMap_cons, if_pos rfl, List.map_append,
        List.flatMap_def, List.flatMap_def, List.map_congr_left (g := U) fun z hz => if_neg (by have := List.mem_range'_1.1 hz; omega)]
      rfl
    · cases l with
      | zero => exact ⟨⟨_, _, if_pos rfl⟩, q, h1, h3, h2, e0⟩
      | succ l =>
        obtain ⟨⟨w, w', p0⟩, q, p⟩ := e2 l (by omega)
        rw [Nat.add_assoc, Nat.add_comm 1] at p p0
        exact ⟨⟨w, w', (if_neg (by omega)).trans p0⟩, q, p⟩
theorem length_words {U : Nat → List (List Nat)} (m : Nat) : ∀ j, (∀ l < m, (U (j + l)).length = 3) →
    ((List.range' j m).flatMap U).length = m * 3 := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro j h
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ih (j + 1) fun l hl => by
      rw [Nat.add_assoc, Nat.add_comm 1]; exact h _ (by omega), show (U j).length = 3 from h 0 (by omega)]
    omega

theorem span_rounds (hG : G.Ok) (hb : d.base = G.E.base) (h0 : Start V x d bl ρ a i N inv (S 0) σ0) (hR : Rounds W ρ a i k e lo n S val)
    (ht : e.tables = []) (hc : x.acc a = some c) {b v m f} (hE : vecE V x (some i) inv e N = some (b, v, m, f)) (hj : lo + n < 2 ^ 64)
    {M y : Nat} (hM : M ≤ n) (hy : y < N ∧ y ≠ V.iv ∧ σ0.var y = lo + M)
    (R : Nat) : ∀ {r σ} {u : List (List Nat)}, LN V.w * r + LN V.w * (R + 1) = M → u.length = LN V.w * 3 * (R + 1) →
    Along G V bl N lim σ0 (lo + LN V.w * r) (S (LN V.w * r)) σ →
    let q := vplace V.C.both c.base c.disp (sh V.w) V.iv k m
    ∃ t σ', rounds (fun s => (exec G.E enter d.fp frame (.seq (.seq b (.seq q.1 (.ins (.put 16 q.2.1 (.var v)))))
          (.ins (.alu .add 64 V.iv (.var V.iv) (.lit (LN V.w))))) s).andThen fun s =>
        if s.var V.iv < 2 ^ 64 ∧ Opd.val s (.var y) < 2 ^ 64 then some ([], false, s) else none)
        (fun s => s.var V.iv < Opd.val s (.var y)) (R + 1) σ = some (t, false, σ') ∧ Along G V bl N lim σ0 (lo + M) (S M) σ' ∧ noLeak t = [] ∧
      ∀ κ, Turns (K.rep (fun r => do K.skip (LN V.w * 3); K.puts (f d (lo + LN V.w * r) ++ [d.ad.getD a 0 + (lo + LN V.w * r + k) <<< sh V.w]))
        (R + 1) r κ) (u.map .leak) t (κ ()) := by
  have hj' : lo + M < 2 ^ 64 := by omega
  induction R with
  | zero =>
    intro r σ u h hu hm q
    rw [Nat.zero_add, Nat.mul_one] at h hu
    obtain ⟨σ1, a1, a2⟩ := map_round (enter := enter) (frame := frame) hG hb h0 hR ht hc hE (l0 := LN V.w * r) (by omega) hj hm
    rw [h] at a2
    have vy := (a2.var y hy.1 hy.2.1).trans hy.2.2
    refine ⟨leaks1 (f d (lo + LN V.w * r) ++ [d.ad.getD a 0 + (lo + LN V.w * r + k) <<< sh V.w]), σ1,
      rounds_last ?_ (by simp only [Opd.val, a2.iv, vy, Nat.lt_irrefl, decide_false]), a2, noLeak_leaks1 _, fun κ =>
      (Turns.trans (hu ▸ skip_turns u _) (puts_turns _ _)).cast (List.append_nil _) rfl⟩
    simp only [q, a1, Out.andThen, Opd.val, a2.iv, vy, hj', and_self, if_true, Option.map_some, List.append_nil]
  | succ R ih =>
    intro r σ u h hu hm q
    have pos := LN_pos V.w
    rw [Nat.mul_succ, Nat.mul_succ] at h
    obtain ⟨σ1, a1, a2⟩ := map_round (enter := enter) (frame := frame) hG hb h0 hR ht hc hE (l0 := LN V.w * r) (by omega) hj hm
    rw [← Nat.mul_succ] at a2
    have vy := (a2.var y hy.1 hy.2.1).trans hy.2.2
    have lt : lo + LN V.w * (r + 1) < lo + M := by rw [Nat.mul_succ]; omega
    rw [Nat.mul_succ] at hu
    obtain ⟨t, σ2, b1, b2, b3, b4⟩ := ih (r := r + 1) (u := u.drop (LN V.w * 3)) (by rw [Nat.mul_succ, Nat.mul_succ]; omega)
      (by rw [List.length_drop]; omega) a2
    have tk : (u.take (LN V.w * 3)).length = LN V.w * 3 := by rw [List.length_take]; omega
    refine ⟨leaks1 (f d (lo + LN V.w * r) ++ [d.ad.getD a 0 + (lo + LN V.w * r + k) <<< sh V.w]) ++ t, σ2,
      rounds_step (σ' := σ1) ?_ (by simp only [Opd.val, a2.iv, vy, lt, decide_true]) b1, b2,
      by rw [noLeak_append, noLeak_leaks1, b3]; rfl, fun κ =>
      ((Turns.trans (tk ▸ skip_turns (u.take (LN V.w * 3)) _) (puts_turns _ _)).trans (b4 κ)).cast
        (by rw [List.append_nil, ← List.map_append, List.take_append_drop]) rfl⟩
    simp only [q, a1, Out.andThen, Opd.val, a2.iv, vy, hj', Nat.lt_trans lt hj', and_self, if_true, Option.map_some, List.append_nil]

/-- What the rounds entry by entry read in the state σ0; variables below z, but for that of the index, stay. -/
structure Entry (x : Ctx) (d : Dyn) (bl : List Blk) (ρ : Places) (i z : Nat) (m0 : Lang.St) (σ0 : Ir.St) : Prop where
  ix : i < x.h.vars.length ∧ (x.h.var i).w = .u64 ∧ i < m0.vars.size ∧ x.vb + x.h.vars.length ≤ z
  vars : ∀ y < x.h.vars.length, σ0.var (x.vb + y) = m0.var y ∧ m0.var y < (x.h.var y).w.lim
  arr : ∀ b c, x.acc b = some c → Leads c z d.fp σ0 (d.ad.getD b 0) (ρ.at b).len ∧ (∀ y ∈ c.base, x.vb + x.h.vars.length ≤ y) ∧
    (∀ y, c.len = .var y → x.vb + x.h.vars.length ≤ y) ∧ ∃ wr, Lies bl (ρ.at b) (x.h.arr b).w wr (d.ad.getD b 0)
structure After (G : Globe) (bl : List Blk) (y z lim : Nat) (σ0 : Ir.St) (T : Lang.St) (σ : Ir.St) : Prop where
  mem : Mem G bl T σ lim
  framed : Framed G bl lim σ0 σ
  rest : σ.write = σ0.write ∧ σ.done = σ0.done
  var : ∀ v < z, v ≠ y → σ.var v = σ0.var v
theorem After.same {y z z' T σ σ'} (h : After G bl y z lim σ0 T σ) (k : Same z' σ σ') (hz : z ≤ z') : After G bl y z lim σ0 T σ' :=
  ⟨h.mem.same k, h.framed.trans (.of_mem k.mem), ⟨k.write.trans h.rest.1, k.done.trans h.rest.2⟩,
    fun v p q => (k.var v (by omega)).trans (h.var v p q)⟩

theorem tail_round {C : Cfg} {z t j : Nat} (hG : G.Ok) (hb : d.base = G.E.base) (h0 : Entry x d bl ρ i z (S 0) σ0)
    (hR : Rounds W ρ a i k e 0 n S val) (ht : e.tables = []) (hc : x.acc a = some c) (hw : fits x.h e (x.h.arr a).w = true)
    (ho : Lies bl (ρ.at a) (x.h.arr a).w true (d.ad.getD a 0)) {p o m g} (hE : lowE C x false e N = some (p, o, m, g))
    (hz : z ≤ t ∧ t + 1 < N) (hj : j < n ∧ n < 2 ^ 64) {σ} (hm : After G bl (x.vb + i) z lim σ0 (S j) σ) (hv : σ.var t = j) :
    let q := vplace C.both c.base c.disp (sh (x.h.arr a).w) t k m
    ∃ u σ1, exec G.E enter d.fp frame (.seq (.ins (.mov (x.vb + i) (.var t))) (.seq p (.seq q.1 (.ins (.put (nb (x.h.arr a).w) q.2.1 o))))) σ =
      some (u, false, σ1) ∧ After G bl (x.vb + i) z lim σ0 (S (j + 1)) σ1 ∧ σ1.var t = σ.var t ∧ σ1.var (t + 1) = σ.var (t + 1) ∧ noLeak u = [] ∧
      ∀ κ, Turns ((do g.run d; K.put [d.ad.getD a 0 + (j + k) <<< sh (x.h.arr a).w] : K Unit) κ)
        [.leak (e.leak (ρ.view ((S j).set i (0 + j))))] u (κ ()) := by
  intro q
  obtain ⟨i1, i2, i3, i4⟩ := h0.ix
  have m1 : After G bl (x.vb + i) z lim σ0 (S j) (σ.set (x.vb + i) j) :=
    ⟨hm.mem.same (.set (Nat.le_refl _)), hm.framed, hm.rest, fun v p r => (var_set_ne _ _ r).trans (hm.var v p r)⟩
  have lead : ∀ b c, x.acc b = some c → Leads c z d.fp (σ.set (x.vb + i) j) (d.ad.getD b 0) (ρ.at b).len := fun b c p => by
    obtain ⟨p1, p2, p3, _⟩ := h0.arr b c p
    refine ⟨?_, ?_, p1.low⟩
    · rw [← p1.at_]
      cases hc : c.base with
      | none => rfl
      | some y => have := p2 y hc; exact congrArg (· + c.disp) (m1.var y (p1.low.1 y hc) (by omega))
    · rw [← p1.len]
      cases hc : c.len with
      | lit _ => rfl
      | var y => have := p3 y hc; have l := p1.low.2; rw [hc] at l; exact m1.var y l (by omega)
  have view : View x z d (fun _ => True) (ρ.view ((S j).set i (0 + j))) (σ.set (x.vb + i) j) :=
    ⟨fun y _ hy => by
      by_cases e : y = i
      · subst e
        have : (ρ.view ((S j).set y (0 + j))).var y = 0 + j := rd_wr_same (by rw [(hR.var j (by omega)).1]; exact i3)
        rw [this, var_set_same, i2]
        exact ⟨(Nat.zero_add _).symm, by show _ < 2 ^ 64; omega⟩
      · have : (ρ.view ((S j).set i (0 + j))).var y = (S 0).var y := (rd_wr_ne e).trans ((hR.var j (by omega)).2 y e)
        rw [this, m1.var _ (by omega) (by omega)]
        exact h0.vars y hy,
    i4, fun b c p => by
      obtain ⟨_, _, _, wr, p4⟩ := h0.arr b c p
      obtain ⟨x1, x2, _⟩ := m1.mem.holds p4
      have e : (ρ.view ((S j).set i (0 + j))).arr b = (S j).read (ρ.at b) := view_arr ρ _ b
      rw [e, x1]
      exact ⟨lead b c p, x2⟩, m1.mem.ends hG⟩
  obtain ⟨l1, l2, l3, u, σ2, e1, k1, v1, w1⟩ := lowE_sound (enter := enter) (frame := frame) hb e hE (by omega) view (only_true _)
    (fun T p => by rw [ht] at p; cases p) (hR.val j 0 (by omega))
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at v1 l3
  obtain ⟨r1, r2⟩ := hR.step j hj.1
  have m2 := m1.same k1 (by omega)
  have at2 := ((lead a c hc).same k1 (by omega)).at_
  have vt : σ2.var t = j := (k1.var t (by omega)).trans ((var_set_ne _ _ (by omega)).trans hv)
  have wr := (m2.mem.holds ho).2.2 rfl
  have top := inside_le (k := 2 ^ 64 - 2 ^ 33) wr fun r hr => by have := m2.mem.ends hG r (List.mem_append_right _ hr); omega
  have le : (j + k) * nb (x.h.arr a).w ≤ (ρ.at a).len * nb (x.h.arr a).w := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨b1, σ3, b2, b3, b4⟩ := vplace_sound (E := G.E) (enter := enter) (fp := d.fp) (frame := frame) (σ := σ2) (n := m)
    (show vplace C.both c.base c.disp (sh (x.h.arr a).w) t k m = (q.1, q.2.1, q.2.2) from rfl) (by rw [at2, vt, shl_sh]; omega)
  rw [at2, vt] at b4
  have m3 := m2.same b3 (by omega)
  have lt : val j < (x.h.arr a).w.lim := Nat.lt_of_lt_of_le l3 (by
    rw [lim_eq, lim_eq]; exact Nat.pow_le_pow_right (by omega) (by simpa [fits] using hw))
  obtain ⟨c0, c1, c2⟩ := (m3.mem.vars (m' := (S j).set i (0 + j)) rfl).put (fp := lim) hG ho r1 lt
  rw [Nat.zero_add] at c0 c1 c2 r2
  have e3 := exec_put (E := G.E) (enter := enter) (frame := frame) (k := nb (x.h.arr a).w) (o := o) b4 c0
  rw [(b3.opd l2).trans v1] at e3
  have e0 := exec_mov (E := G.E) (enter := enter) (fp := d.fp) (frame := frame) (s := σ) (x.vb + i) (.var t)
  rw [show Opd.val σ (.var t) = j from hv] at e0
  have keep : ∀ y < N, y ≠ x.vb + i → σ3.var y = σ.var y := fun y p r => (b3.var y (by omega)).trans ((k1.var y p).trans (var_set_ne _ _ r))
  exact ⟨_, _, exec_seq e0 (exec_seq e1 (exec_seq b2 e3)), ⟨r2 ▸ c1, m3.framed.trans c2, m3.rest, m3.var⟩, keep t (by omega) (by omega),
    keep _ (by omega) (by omega), by rw [List.nil_append, noLeak_append, noLeak_leaks]; rfl,
    fun κ => ((Words.run_turns w1 _).trans (Turns.put_one _ _)).cast (List.append_nil _) rfl⟩

end Small.Vec
