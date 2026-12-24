import Small.VecSpanA
/-! A loop with one store over a whole array: both parts. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {V : VCtx} {x : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {W : Nat → Prop} {a i k n N lim : Nat} {e : Expr}
  {S : Nat → Lang.St} {val : Nat → Nat} {inv : VMap} {σ0 : Ir.St} {enter : Fn → Nat → Ir.St → Out} {frame : Nat} {c : Acc}

/-- The rounds in lanes, if there are any. -/
theorem span_lanes (hG : G.Ok) (hb : d.base = G.E.base) (h0 : Start V x d bl ρ a i N inv (S 0) σ0) (hR : Rounds W ρ a i k e 0 n S val)
    (ht : e.tables = []) (hc : x.acc a = some c) {b v m f} (hE : vecE V x (some i) inv e N = some (b, v, m, f)) (hj : n < 2 ^ 64)
    {y : Nat} (hy : y < N ∧ y ≠ V.iv ∧ σ0.var y = LN V.w * (n / LN V.w)) {u : List (List Nat)} (hu : u.length = LN V.w * (n / LN V.w) * 3)
    (hm : Along G V bl N lim σ0 0 (S 0) σ0) :
    let q := vplace V.C.both c.base c.disp (sh V.w) V.iv k m
    ∃ t σ', exec G.E enter d.fp frame (.ite .lt (.var V.iv) (.var y) (.loop V.iv (.var y) (LN V.w)
        (.seq (.seq b (.seq q.1 (.ins (.put 16 q.2.1 (.var v))))) (.ins (.alu .add 64 V.iv (.var V.iv) (.lit (LN V.w)))))) .skip) σ0 =
      some (t, false, σ') ∧ Along G V bl N lim σ0 (LN V.w * (n / LN V.w)) (S (LN V.w * (n / LN V.w))) σ' ∧ noLeak t = [] ∧
      ∀ κ, Turns ((do
        (if 0 < n / LN V.w then do K.put [1]; K.put [n / LN V.w] else K.put [0] : K Unit)
        K.rep (fun r => do K.skip (LN V.w * 3); K.puts (f d (0 + LN V.w * r) ++ [d.ad.getD a 0 + (0 + LN V.w * r + k) <<< sh V.w]))
          (n / LN V.w) 0 : K Unit) κ) (u.map .leak) t (κ ()) := by
  intro q
  have pos := LN_pos V.w
  have le := Nat.mul_div_le n (LN V.w)
  have v0 := hm.iv
  cases hq : n / LN V.w with
  | zero =>
    rw [hq] at hy hu
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨[.leak [0]], σ0, ?_, hm, rfl, fun κ => Turns.put_one _ _⟩
    rw [Ir.exec]
    simp only [Opd.val, v0, hy.2.2, Nat.mul_zero, Cond.holds, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, exec_skip]; rfl
  | succ R =>
    rw [hq] at hy hu le
    obtain ⟨t, σ', d1, d2, d3, d4⟩ := span_rounds (enter := enter) (frame := frame) (lim := lim) (r := 0) (u := u) hG hb h0 hR ht hc hE
      (by omega) le ⟨hy.1, hy.2.1, hy.2.2.trans (Nat.zero_add _).symm⟩ R (by omega) (by rw [hu, Nat.mul_right_comm]) hm
    rw [Nat.zero_add] at d2
    refine ⟨.leak [1] :: .leak [R + 1] :: t, σ', ?_, d2, d3, fun κ => ((d4 κ).put [R + 1]).put [1]⟩
    have lt : 0 < LN V.w * (R + 1) := Nat.mul_pos pos (by omega)
    have cnt : (LN V.w * (R + 1) - 0 + LN V.w - 1) / LN V.w = R + 1 := by
      rw [show LN V.w * (R + 1) - 0 + LN V.w - 1 = LN V.w - 1 + LN V.w * (R + 1) by omega, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have r64 : R + 1 < 2 ^ 64 := by have := Nat.le_mul_of_pos_left (R + 1) pos; omega
    have b64 : LN V.w * (R + 1) < 2 ^ 64 := by omega
    rw [Ir.exec, if_pos ⟨by show σ0.var V.iv < _; omega, by show σ0.var y < _; omega⟩]
    simp only [show Cond.lt.holds (Opd.val σ0 (.var V.iv)) (Opd.val σ0 (.var y)) = true by
      simp only [Opd.val, v0, hy.2.2, Cond.holds, lt, decide_true], if_true]
    rw [Ir.exec]
    simp only [show Opd.val σ0 (.var y) = LN V.w * (R + 1) from hy.2.2, v0, cnt, r64, if_true]
    exact congrArg (fun z => (Option.map _ z).map _) d1

/-- The entries from M on, one by one. -/
theorem span_tail {C : Cfg} {z t y M : Nat} {hi : Opd} {U : Nat → List (List Nat)} (hG : G.Ok) (hb : d.base = G.E.base)
    (h0 : Entry x d bl ρ i z (S 0) σ0) (hR : Rounds W ρ a i k e 0 n S val) (ht : e.tables = []) (hc : x.acc a = some c)
    (hw : fits x.h e (x.h.arr a).w = true) (ho : Lies bl (ρ.at a) (x.h.arr a).w true (d.ad.getD a 0)) {p o m g}
    (hE : lowE C x false e N = some (p, o, m, g)) (hz : z ≤ t ∧ t + 1 < N) (hn : M ≤ n ∧ n < 2 ^ 64)
    (hU : ∀ l < n, ∃ w w', U (0 + l) = [w, w', e.leak (ρ.view ((S l).set i (0 + l)))])
    {σ} (hm : After G bl (x.vb + i) z lim σ0 (S M) σ) (hy : σ.var y = M ∧ y ≠ t + 1) (hh : hi.val σ = n) :
    let q := vplace C.both c.base c.disp (sh (x.h.arr a).w) t k m
    let T := counted t (.var y) hi (t + 1) (.seq (.ins (.mov (x.vb + i) (.var t))) (.seq p (.seq q.1 (.ins (.put (nb (x.h.arr a).w) q.2.1 o)))))
    ∃ u σ', exec G.E enter d.fp frame T.1 σ = some (u, false, σ') ∧ After G bl (x.vb + i) z lim σ0 (S n) σ' ∧ noLeak u = [] ∧
      ∀ κ, Turns ((do
        T.2 M n
        K.rep (fun j => do K.skip 2; g.run d; K.put [d.ad.getD a 0 + (j + k) <<< sh (x.h.arr a).w]) (n - M) M : K Unit) κ)
        (((List.range' M (n - M)).flatMap U).map .leak) u (κ ()) := by
  intro q T
  obtain ⟨u0, u, b, s3, e3, w3, k3⟩ := counted_sound (E := G.E) (enter := enter) (fp := d.fp) (frame := frame) (i := t) (n := t + 1)
    (l := M) (h := n) (lo := .var y) (hi := hi) (s := σ)
    (body := .seq (.ins (.mov (x.vb + i) (.var t))) (.seq p (.seq q.1 (.ins (.put (nb (x.h.arr a).w) q.2.1 o)))))
    (fun j s u => After G bl (x.vb + i) z lim σ0 (S j) s ∧ noLeak u = [] ∧ ∀ κ,
      Turns (K.rep (fun j => do K.skip 2; g.run d; K.put [d.ad.getD a 0 + (j + k) <<< sh (x.h.arr a).w]) (n - M) M κ)
        (((List.range' M (j - M)).flatMap U).map .leak) u
        (K.rep (fun j => do K.skip 2; g.run d; K.put [d.ad.getD a 0 + (j + k) <<< sh (x.h.arr a).w]) (n - j) j κ))
    (fun _ _ => False) (by omega) ⟨hy.1, fun e => hy.2 (Opd.var.inj e)⟩ hh ⟨by omega, hn.2⟩
    (fun v v' => by
      rw [Nat.sub_self]
      exact ⟨⟨(hm.same (.set (Nat.le_refl _)) (by omega)).same (.set (Nat.le_refl _)) hz.1, rfl, fun _ => .refl _⟩,
        ⟨hm.same (.set (Nat.le_refl _)) hz.1, rfl, fun _ => .refl _⟩, hm, rfl, fun _ => .refl _⟩)
    (fun j s u v ⟨p1, p2⟩ => ⟨p1.same (.set (Nat.le_refl _)) hz.1, p2⟩)
    fun j s u lj jh ⟨p1, p2, p3⟩ vj => by
      obtain ⟨u1, σ1, a1, a2, a3, a4, a5, a6⟩ := tail_round (enter := enter) (frame := frame) hG hb h0 hR ht hc hw ho hE hz ⟨jh, hn.2⟩ p1 vj
      obtain ⟨w, w', eU⟩ := hU j jh
      rw [Nat.zero_add] at eU
      refine ⟨u1, false, σ1, a1, ⟨a2, by rw [noLeak_append, p2, a5]; rfl, fun κ => ?_⟩, a3, a4⟩
      have := p3 κ
      rw [show n - j = n - (j + 1) + 1 by omega] at this
      refine (this.trans ((skip_turns [w, w'] _).trans (a6 _))).cast ?_ rfl
      rw [show j + 1 - M = j - M + 1 by omega, List.range'_concat, List.flatMap_append, List.map_append,
        show M + 1 * (j - M) = j by omega, List.flatMap_singleton, eU, Nat.zero_add]
      rfl
  cases b
  · obtain ⟨a1, a2, a3⟩ := k3
    rw [Nat.max_eq_right hn.1] at a1 a3
    refine ⟨_, s3, e3, a1, by rw [noLeak_append, noLeak_leaks, a2]; rfl, fun κ => ?_⟩
    have := a3 κ
    rw [Nat.sub_self] at this
    exact (w3 _).trans this
  · exact k3.elim

end Small.Vec
