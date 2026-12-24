import Small.VecStmt
import Small.VecEdge
/-! The rounds of a loop in lanes. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {V : VCtx} {d : Dyn} {E : Env} {enter : Fn → Nat → Ir.St → Out} {frame : Nat}

theorem vecS_flat (c : Stmt) : ∀ {x i acc m n r}, vecS V c x i acc m n = some r → flat c = true := by
  induction c with
  | skip => intros; rfl
  | set => intros; rfl
  | seq a b iha ihb =>
    intro x i acc m n r h
    simp only [vecS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, _⟩ := h
    simp [flat, iha h1, ihb h2]
  | call g body res dst args arrs ih =>
    intro x i acc m n r h
    simp only [vecS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, h2, _⟩ := h
    exact ih h2
  | _ => intro x i acc m n r h; simp [vecS] at h

/-- What holds before the loop: v0 and σ0 are the states there. -/
structure Before (V : VCtx) (G : Nat → Prop) (x : Ctx) (i : Nat) (body : Stmt) (acc inv : VMap) (N : Nat) (d : Dyn) (lo : Nat)
    (v0 : Lang.St) (σ0 : Ir.St) : Prop where
  sees : Sees V G x none inv N d lo (fun _ => v0) σ0
  sums : Sums G acc N
  apart : ∀ y a, acc.lookup y = some a → inv.lookup y = none ∧ y ≠ i
  inv : ∀ y a, inv.lookup y = some a → y ≠ i ∧ y ∉ sets body ∧ a ≠ V.iv
  pool : ∀ y a, V.pool.lookup y = some a → a ≠ V.iv
  base : ∀ a c, x.acc a = some c → ∀ b ∈ c.base, b ≠ V.iv
  tabs : Tabs V (some i) d σ0 (body.exprs.flatMap (·.tables))
  size : i < x.h.vars.length ∧ x.h.vars.length ≤ v0.vars.size
/-- Between two rounds, at index j. -/
structure Mid (V : VCtx) (i : Nat) (body : Stmt) (acc : VMap) (N : Nat) (v0 : Lang.St) (σ0 : Ir.St) (j : Nat) (S : Lang.St) (σ : Ir.St) : Prop where
  kept : Kept (fun z => Off acc z ∧ z ≠ V.iv) N σ0 σ
  iv : σ.var V.iv = j
  arrs : S.arrs = v0.arrs ∧ S.vars.size = v0.vars.size
  var : ∀ y, y ≠ i → y ∉ sets body → S.var y = v0.var y
  sum : ∀ y a, acc.lookup y = some a → S.var y < 2 ^ V.w.bits ∧
    S.var y % 2 ^ V.w.bits = (v0.var y + sumTo (fun l => lane V.w.bits l (σ.var a)) (LN V.w)) % 2 ^ V.w.bits

variable {G : Nat → Prop} {x : Ctx} {i N lo : Nat} {body : Stmt} {acc inv m' : VMap} {v0 : Lang.St} {σ0 : Ir.St} {b : Code} {n' : Nat} {f : Adrs}
theorem round_sound (hb : d.base = E.base) (hS : vecS V body x (some i) acc inv N = some (b, m', n', f))
    (h0 : Before V G x i body acc inv N d lo v0 σ0) {j S S1 u σ} (hj : j + LN V.w < 2 ^ 64)
    (hr : ploop (fun k s => prun body (s.set i k)) (LN V.w) j S = some (S1, u)) (hm : Mid V i body acc N v0 σ0 j S σ) :
    u.length = LN V.w * count body ∧ ∃ σ1, exec E enter d.fp frame (.seq b (.ins (.alu .add 64 V.iv (.var V.iv) (.lit (LN V.w))))) σ =
      some (leaks1 (f d j), false, σ1) ∧ Mid V i body acc N v0 σ0 (j + LN V.w) S1 σ1 := by
  have fl := vecS_flat body hS
  obtain ⟨T, rfl, rfl, e2, e3⟩ := ploop_states (c := count body) (fun k s r h => (prun_flat body fl (s' := r.1) (u := r.2) h).2.2.1) _ hr
  have st : ∀ l, l ≤ LN V.w → ((T l).arrs = v0.arrs ∧ (T l).vars.size = v0.vars.size) ∧ ∀ y, y ≠ i → y ∉ sets body → (T l).var y = v0.var y := fun l => by
    induction l with
    | zero => exact fun _ => ⟨hm.arrs, hm.var⟩
    | succ l ih =>
      intro hl
      obtain ⟨w, k⟩ := e3 l hl
      obtain ⟨a1, a2, _, a4⟩ := prun_flat body fl k
      obtain ⟨b1, b2⟩ := ih (by omega)
      exact ⟨⟨a1.trans b1.1, (a2.trans size_wr).trans b1.2⟩, fun y p q => ((a4 y q).trans (rd_wr_ne p)).trans (b2 y p q)⟩
  have off : ∀ z, G z → Off acc z := fun z g y e => (h0.sums.own y z e).2 g
  have keep : ∀ {a g}, a ≠ V.iv → InL V.w G N σ0 a g → InL V.w G N σ a g := fun p q =>
    ⟨q.1, q.2.1, fun l hl => by rw [hm.kept.var _ q.1 ⟨off _ q.2.1, p⟩]; exact q.2.2 l hl⟩
  have hs : Sees V G x (some i) inv N d j (fun l => (T l).set i (j + l)) σ :=
    ⟨fun y a e => (keep (h0.inv y a e).2.2 (h0.sees.vars y a e)).congr fun l hl =>
        ((rd_wr_ne (h0.inv y a e).1).trans ((st l (by omega)).2 y (h0.inv y a e).1 (h0.inv y a e).2.1)).symm,
      fun y a e => keep (h0.pool y a e) (h0.sees.pool y a e), ⟨h0.sees.iv.1, h0.sees.iv.2.1, hm.iv⟩,
      fun y e l hl => by cases e; exact rd_wr_same (by have := (st l (by omega)).1.2; have := h0.size; omega),
      fun a c e => by
        obtain ⟨p, q, A, r, t⟩ := h0.sees.arr a c e
        refine ⟨p, ?_, A, r.kept hm.kept, fun l hl => ?_⟩
        · rw [← q]
          cases hc : c.base with
          | none => rfl
          | some z => exact congrArg (· + c.disp) (hm.kept.var z (p z hc).1 ⟨off z (p z hc).2, h0.base a c e z hc⟩)
        · rw [← t l hl]; simp only [Lang.St.arr, Lang.St.set, (st l (by omega)).1.1],
      by rw [hm.kept.read, hm.kept.write]; exact h0.sees.ends, h0.sees.fresh⟩
  obtain ⟨_, _, _, σ1, a3, a4, a5, a6⟩ := vecS_sound (enter := enter) (frame := frame) (s' := fun l => T (l + 1)) hb body hS hs h0.sums
    (fun y a e => (h0.apart y a e).1) (h0.tabs.kept hm.kept) fun l hl =>
      ⟨by have := (st l (by omega)).1.2; have := h0.size.2; simp only [Lang.St.set, size_wr]; omega, e3 l hl⟩
  have ne : ∀ y a, acc.lookup y = some a → a ≠ V.iv := fun y a e k => (h0.sums.own y a e).2 (k ▸ h0.sees.iv.2.1)
  refine ⟨e2, _, (exec_seq a3 exec_add).trans (by rw [List.append_nil]), ?_, ?_, (st _ (Nat.le_refl _)).1,
    (st _ (Nat.le_refl _)).2, fun y a e => ?_⟩
  · exact hm.kept.trans (n' := N) ⟨a4.mem, a4.read, a4.write, a4.done, fun z p q => (var_set_ne _ _ q.2).trans (a4.var z p q.1)⟩ (Nat.le_refl _)
  · rw [var_set_same]
    simp only [Opd.val, a5.iv.2.2]
    omega
  · have g := fun l hl => a6 y a e l hl
    have yi := (h0.apart y a e).2
    simp only [show ∀ l, ((T l).set i (j + l)).var y = (T l).var y from fun l => rd_wr_ne yi] at g
    have lt : ∀ l, l ≤ LN V.w → (T l).var y < 2 ^ V.w.bits := fun l => by
      induction l with
      | zero => exact fun _ => (hm.sum y a e).1
      | succ l ih => exact fun hl => (g l hl).2 (ih (by omega))
    refine ⟨lt _ (Nat.le_refl _), mod_cancel (c := sumTo (fun l => lane V.w.bits l (σ.var a)) (LN V.w)) ?_⟩
    rw [telescope (f := fun l => (T l).var y) fun l hl => (g l hl).1, var_set_ne _ _ (ne y a e), Nat.add_mod, (hm.sum y a e).2, ← Nat.add_mod,
      Nat.add_right_comm]

theorem rounds_sound (hb : d.base = E.base) (hS : vecS V body x (some i) acc inv N = some (b, m', n', f))
    (h0 : Before V G x i body acc inv N d lo v0 σ0) {hi : Nat} (hh : hi < 2 ^ 64) (R : Nat) : ∀ {r S S' u σ},
    lo + LN V.w * r + LN V.w * (R + 1) = hi → ploop (fun k s => prun body (s.set i k)) (LN V.w * (R + 1)) (lo + LN V.w * r) S = some (S', u) →
    Mid V i body acc N v0 σ0 (lo + LN V.w * r) S σ →
    ∃ t σ', rounds (fun s => (exec E enter d.fp frame (.seq b (.ins (.alu .add 64 V.iv (.var V.iv) (.lit (LN V.w))))) s).andThen fun s =>
        if s.var V.iv < 2 ^ 64 ∧ Opd.val s (.lit hi) < 2 ^ 64 then some ([], false, s) else none)
        (fun s => s.var V.iv < Opd.val s (.lit hi)) (R + 1) σ = some (t, false, σ') ∧ Mid V i body acc N v0 σ0 hi S' σ' ∧ noLeak t = [] ∧
      ∀ κ, Turns (K.rep (fun r => do K.skip (LN V.w * count body); K.puts (f d (lo + LN V.w * r))) (R + 1) r κ) (u.map .leak) t (κ ()) := by
  induction R with
  | zero =>
    intro r S S' u σ e hr hm
    rw [Nat.zero_add, Nat.mul_one] at e hr
    obtain ⟨a0, σ1, a1, a2⟩ := round_sound (enter := enter) (frame := frame) hb hS h0 (by omega) hr hm
    rw [e] at a2
    refine ⟨leaks1 (f d (lo + LN V.w * r)), σ1, ?_, a2, noLeak_leaks1 _, fun κ => ?_⟩
    · refine rounds_last ?_ (by simp only [Opd.val, a2.iv, Nat.lt_irrefl, decide_false])
      simp only [a1, Out.andThen, Opd.val, a2.iv, hh, and_self, if_true, Option.map_some, List.append_nil]
    · exact (Turns.trans (a0 ▸ skip_turns u _) (puts_turns _ _)).cast (List.append_nil _) rfl
  | succ R ih =>
    intro r S S' u σ e hr hm
    have p := LN_pos V.w
    rw [Nat.mul_succ, Nat.add_comm (_ * _)] at hr
    rw [Nat.mul_succ] at e
    obtain ⟨S1, u1, u2, h1, h2, rfl⟩ := ploop_add _ _ hr
    have lt : lo + LN V.w * r + LN V.w < hi := by rw [Nat.mul_succ] at e; omega
    obtain ⟨a0, σ1, a1, a2⟩ := round_sound (enter := enter) (frame := frame) hb hS h0 (by omega) h1 hm
    have q : lo + LN V.w * r + LN V.w = lo + LN V.w * (r + 1) := by rw [Nat.mul_succ]; omega
    rw [q] at h2 a2 lt
    obtain ⟨t, σ2, b1, b2, b3, b4⟩ := ih (by omega) h2 a2
    refine ⟨leaks1 (f d (lo + LN V.w * r)) ++ t, σ2, ?_, b2, by rw [noLeak_append, noLeak_leaks1, b3]; rfl, fun κ => ?_⟩
    · refine rounds_step (σ' := σ1) ?_ (by simp only [Opd.val, a2.iv, lt, decide_true]) b1
      simp only [a1, Out.andThen, Opd.val, a2.iv, hh, Nat.lt_trans lt hh, and_self, if_true, Option.map_some, List.append_nil]
    · exact ((Turns.trans (a0 ▸ skip_turns u1 _) (puts_turns _ _)).trans (b4 κ)).cast (by simp) rfl

end Small.Vec
