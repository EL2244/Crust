import Small.VecMapA
/-! A loop with one store: the rounds in lanes. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {V : VCtx} {x : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {W : Nat → Prop} {a i k lo n N lim : Nat} {e : Expr}
  {S : Nat → Lang.St} {val : Nat → Nat} {inv : VMap} {σ0 : Ir.St} {enter : Fn → Nat → Ir.St → Out} {frame : Nat} {c : Acc}

/-- What holds before the loop, in the state σ0. -/
structure Start (V : VCtx) (x : Ctx) (d : Dyn) (bl : List Blk) (ρ : Places) (a i N : Nat) (inv : VMap) (m0 : Lang.St) (σ0 : Ir.St) : Prop where
  inv : ∀ y v, inv.lookup y = some v → y ≠ i ∧ v ≠ V.iv ∧ InL V.w (fun _ => True) N σ0 v fun _ => m0.var y
  pool : ∀ y v, V.pool.lookup y = some v → v ≠ V.iv ∧ InL V.w (fun _ => True) N σ0 v fun _ => y
  iv : V.iv < N ∧ i < m0.vars.size
  arr : ∀ b c, x.acc b = some c → (∀ z ∈ c.base, z < V.iv) ∧ c.base.elim d.fp σ0.var + c.disp = d.ad.getD b 0 ∧
    ∃ wr, Lies bl (ρ.at b) (x.h.arr b).w wr (d.ad.getD b 0)
  out : Lies bl (ρ.at a) V.w true (d.ad.getD a 0)
/-- Between two rounds. -/
structure Along (G : Globe) (V : VCtx) (bl : List Blk) (N lim : Nat) (σ0 : Ir.St) (j : Nat) (T : Lang.St) (σ : Ir.St) : Prop where
  mem : Mem G bl T σ lim
  framed : Framed G bl lim σ0 σ
  rest : σ.write = σ0.write ∧ σ.done = σ0.done
  var : ∀ z < N, z ≠ V.iv → σ.var z = σ0.var z
  iv : σ.var V.iv = j

theorem map_round (hG : G.Ok) (hb : d.base = G.E.base) (h0 : Start V x d bl ρ a i N inv (S 0) σ0) (hR : Rounds W ρ a i k e lo n S val)
    (ht : e.tables = []) (hc : x.acc a = some c) {b v m f} (hE : vecE V x (some i) inv e N = some (b, v, m, f)) {l0 σ}
    (hl : l0 + LN V.w ≤ n) (hj : lo + n < 2 ^ 64) (hm : Along G V bl N lim σ0 (lo + l0) (S l0) σ) :
    let q := vplace V.C.both c.base c.disp (sh V.w) V.iv k m
    ∃ σ1, exec G.E enter d.fp frame (.seq (.seq b (.seq q.1 (.ins (.put 16 q.2.1 (.var v))))) (.ins (.alu .add 64 V.iv (.var V.iv) (.lit (LN V.w))))) σ =
      some (leaks1 (f d (lo + l0) ++ [d.ad.getD a 0 + (lo + l0 + k) <<< sh V.w]), false, σ1) ∧
      Along G V bl N lim σ0 (lo + (l0 + LN V.w)) (S (l0 + LN V.w)) σ1 := by
  intro q
  have pos := LN_pos V.w
  have keep : ∀ {a g}, a ≠ V.iv → InL V.w (fun _ => True) N σ0 a g → InL V.w (fun _ => True) N σ a g := fun p q =>
    ⟨q.1, q.2.1, fun l hl => by rw [hm.var _ q.1 p]; exact q.2.2 l hl⟩
  have adr : ∀ b c, x.acc b = some c → c.base.elim d.fp σ.var + c.disp = d.ad.getD b 0 := fun b c p => by
    obtain ⟨p1, p2, _⟩ := h0.arr b c p
    rw [← p2]
    cases hc : c.base with
    | none => rfl
    | some z => have := p1 z hc; have := h0.iv.1; exact congrArg (· + c.disp) (hm.var z (by omega) (by omega))
  have hs : Sees V (fun _ => True) x (some i) inv N d (lo + l0)
      (fun l => ⟨((S (l0 + l)).set i (lo + (l0 + l))).vars, (ρ.view (S l0)).arrs⟩) σ :=
    ⟨fun y u p => (keep (h0.inv y u p).2.1 (h0.inv y u p).2.2).congr fun l hl' =>
        ((rd_wr_ne (h0.inv y u p).1).trans ((hR.var _ (by omega)).2 y (h0.inv y u p).1)).symm,
      fun y u p => keep (h0.pool y u p).1 (h0.pool y u p).2, ⟨h0.iv.1, trivial, hm.iv⟩,
      fun y p l hl' => by
        cases p
        exact (rd_wr_same (by rw [(hR.var _ (by omega)).1]; exact h0.iv.2)).trans (Nat.add_assoc ..).symm,
      fun b c p => by
        obtain ⟨p1, _, wr, p3⟩ := h0.arr b c p
        exact ⟨fun z hz => ⟨by have := p1 z hz; have := h0.iv.1; omega, trivial⟩, adr b c p, _, (hm.mem.holds p3).2.1, fun _ _ => view_arr ρ (S l0) b⟩,
      hm.mem.ends hG, fun _ _ => trivial⟩
  obtain ⟨a1, σ1, a2, a3, a4⟩ := vecE_sound (enter := enter) (frame := frame) (val := fun l => val (l0 + l)) hb e hE hs
    (fun _ T p => by rw [ht] at p; cases p) fun l hl' => hR.val l0 l (by omega)
  have len := (hR.step (l0 + LN V.w - 1) (by omega)).1
  have wr := (hm.mem.holds h0.out).2.2 rfl
  have top := inside_le (k := 2 ^ 64 - 2 ^ 33) wr fun r hr => by have := hm.mem.ends hG r (List.mem_append_right _ hr); omega
  have e16 := LN_nb V.w
  have le : (lo + l0 + k + LN V.w) * nb V.w ≤ (ρ.at a).len * nb V.w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.mul_comm (LN V.w), e16] at le
  have s1 := hs.kept a3.kept a1
  obtain ⟨p1, p2, _⟩ := s1.arr a c hc
  obtain ⟨b1, σ2, b2, b3, b4⟩ := vplace_sound (E := G.E) (enter := enter) (fp := d.fp) (frame := frame) (σ := σ1) (n := m)
    (show vplace V.C.both c.base c.disp (sh V.w) V.iv k m = (q.1, q.2.1, q.2.2) from rfl)
    (by rw [p2, s1.iv.2.2, shl_sh]; omega)
  rw [p2, s1.iv.2.2] at b4
  have s2 : Same N σ σ2 := a3.trans b3 a1
  have c1 := exec_put (E := G.E) (enter := enter) (frame := frame) (k := 16) (o := .var v) b4
    (by rw [s2.write]; exact inside_sub wr (Nat.le_add_right _ _) (by rw [shl_sh]; omega))
  have lanes : ∀ l < LN V.w, lane V.w.bits l (σ2.var v) = val (l0 + l) := (a4.kept b3.kept (Nat.le_refl _)).2.2
  rw [Opd.val] at c1
  generalize σ2.var v = U at c1 lanes
  have st : ∀ l ≤ LN V.w, Mem G bl (S (l0 + l)) { σ2 with mem := store σ2.mem (d.ad.getD a 0 + (lo + l0 + k) <<< sh V.w) U (nb V.w * l) } lim ∧
      Framed G bl lim σ2 { σ2 with mem := store σ2.mem (d.ad.getD a 0 + (lo + l0 + k) <<< sh V.w) U (nb V.w * l) } := fun l => by
    induction l with
    | zero => exact fun _ => ⟨hm.mem.same s2, .refl⟩
    | succ l ih =>
      intro hl'
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨r1, r2⟩ := hR.step (l0 + l) (by omega)
      obtain ⟨_, m1, m2⟩ := (i1.vars (m' := (S (l0 + l)).set i (lo + (l0 + l))) rfl).put (fp := lim) hG h0.out r1
        (show val (l0 + l) < V.w.lim by rw [lim_eq, ← lanes l hl']; exact lane_lt)
      rw [← Nat.add_assoc l0, r2, store_lane, lanes l hl', show d.ad.getD a 0 + (lo + l0 + k) <<< sh V.w + nb V.w * l =
        d.ad.getD a 0 + (lo + (l0 + l) + k) <<< sh V.w by simp only [shl_sh, Nat.add_mul, Nat.mul_comm l]; omega]
      exact ⟨m1, i2.trans m2⟩
  obtain ⟨m1, m2⟩ := st _ (Nat.le_refl _)
  rw [e16] at m1 m2
  generalize store σ2.mem _ U 16 = M at c1 m1 m2
  refine ⟨_, (exec_seq (exec_seq a2 (exec_seq b2 c1)) exec_add).trans (by rw [List.append_nil, leaks1_append]; rfl),
    m1.same (.set (Nat.zero_le _)), (hm.framed.trans (.of_mem s2.mem)).trans (m2.trans (.of_mem rfl)),
    ⟨s2.write.trans hm.rest.1, s2.done.trans hm.rest.2⟩, fun z p r => (var_set_ne _ _ r).trans ((s2.var z p).trans (hm.var z p r)), ?_⟩
  rw [var_set_same]
  simp only [Opd.val, s2.var _ h0.iv.1, hm.iv]
  omega

theorem map_rounds (hG : G.Ok) (hb : d.base = G.E.base) (h0 : Start V x d bl ρ a i N inv (S 0) σ0) (hR : Rounds W ρ a i k e lo n S val)
    (ht : e.tables = []) (hc : x.acc a = some c) {b v m f} (hE : vecE V x (some i) inv e N = some (b, v, m, f)) (hj : lo + n < 2 ^ 64)
    (R : Nat) : ∀ {r σ} {u : List (List Nat)}, LN V.w * r + LN V.w * (R + 1) = n → u.length = LN V.w * 3 * (R + 1) →
    Along G V bl N lim σ0 (lo + LN V.w * r) (S (LN V.w * r)) σ →
    let q := vplace V.C.both c.base c.disp (sh V.w) V.iv k m
    ∃ t σ', rounds (fun s => (exec G.E enter d.fp frame (.seq (.seq b (.seq q.1 (.ins (.put 16 q.2.1 (.var v)))))
          (.ins (.alu .add 64 V.iv (.var V.iv) (.lit (LN V.w))))) s).andThen fun s =>
        if s.var V.iv < 2 ^ 64 ∧ Opd.val s (.lit (lo + n)) < 2 ^ 64 then some ([], false, s) else none)
        (fun s => s.var V.iv < Opd.val s (.lit (lo + n))) (R + 1) σ = some (t, false, σ') ∧ Along G V bl N lim σ0 (lo + n) (S n) σ' ∧ noLeak t = [] ∧
      ∀ κ, Turns (K.rep (fun r => do K.skip (LN V.w * 3); K.puts (f d (lo + LN V.w * r) ++ [d.ad.getD a 0 + (lo + LN V.w * r + k) <<< sh V.w]))
        (R + 1) r κ) (u.map .leak) t (κ ()) := by
  induction R with
  | zero =>
    intro r σ u h hu hm q
    rw [Nat.zero_add, Nat.mul_one] at h hu
    obtain ⟨σ1, a1, a2⟩ := map_round (enter := enter) (frame := frame) hG hb h0 hR ht hc hE (Nat.le_of_eq h) hj hm
    rw [h] at a2
    refine ⟨leaks1 (f d (lo + LN V.w * r) ++ [d.ad.getD a 0 + (lo + LN V.w * r + k) <<< sh V.w]), σ1, rounds_last ?_ (by simp only [Opd.val, a2.iv, Nat.lt_irrefl, decide_false]), a2, noLeak_leaks1 _, fun κ =>
      (Turns.trans (hu ▸ skip_turns u _) (puts_turns _ _)).cast (List.append_nil _) rfl⟩
    simp only [q, a1, Out.andThen, Opd.val, a2.iv, hj, and_self, if_true, Option.map_some, List.append_nil]
  | succ R ih =>
    intro r σ u h hu hm q
    have pos := LN_pos V.w
    rw [Nat.mul_succ, Nat.mul_succ] at h
    obtain ⟨σ1, a1, a2⟩ := map_round (enter := enter) (frame := frame) hG hb h0 hR ht hc hE (l0 := LN V.w * r) (by omega) hj hm
    rw [← Nat.mul_succ] at a2
    have lt : lo + LN V.w * (r + 1) < lo + n := by rw [Nat.mul_succ]; omega
    rw [Nat.mul_succ] at hu
    obtain ⟨t, σ2, b1, b2, b3, b4⟩ := ih (r := r + 1) (u := u.drop (LN V.w * 3)) (by rw [Nat.mul_succ, Nat.mul_succ]; omega)
      (by rw [List.length_drop]; omega) a2
    have tk : (u.take (LN V.w * 3)).length = LN V.w * 3 := by rw [List.length_take]; omega
    refine ⟨leaks1 (f d (lo + LN V.w * r) ++ [d.ad.getD a 0 + (lo + LN V.w * r + k) <<< sh V.w]) ++ t, σ2, rounds_step (σ' := σ1) ?_ (by simp only [Opd.val, a2.iv, lt, decide_true]) b1, b2,
      by rw [noLeak_append, noLeak_leaks1, b3]; rfl, fun κ =>
      ((Turns.trans (tk ▸ skip_turns (u.take (LN V.w * 3)) _) (puts_turns _ _)).trans (b4 κ)).cast
        (by rw [List.append_nil, ← List.map_append, List.take_append_drop]) rfl⟩
    simp only [q, a1, Out.andThen, Opd.val, a2.iv, hj, Nat.lt_trans lt hj, and_self, if_true, Option.map_some, List.append_nil]

end Small.Vec
