import Sylvanite.Spec.Code.ReduceTableCode
import Sylvanite.Proof.Impl.ReduceTableSteps
import Sylvanite.Proof.Math.Cost.DriveRule
import Sylvanite.Proof.Math.Protocol.Client.GameTools
/-! `Upper.compile` on programs that `Fit`: the law is the ideal one, and the time is linear in the strings. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Cost
open Final Impl Impl.Table Leak Privacy Machine _root_.Sylvanite.Comp
variable {X α : Type} {RX : X → Type}

def RepO (m : ℕ) (T : Option table.Table) (t : Tabs) : Prop := ∃ T', T = some T' ∧ Rep m T' t

theorem toSlice_some {b : Bytes} (h : b.length < 2 ^ 31) :
    ∃ s, toSlice b = some s ∧ bytesV s.val = b ∧ s.length = b.length :=
  ⟨_, dif_pos h, by simp, by simp [Slice.length]⟩

@[simp] theorem blockV_toBlock (v : Block) : blockV (toBlock v) = v :=
  funext fun i => congrArg UScalar.bv (arrayOf_get _ _ _ i.2)

theorem short_of {m T t} {b : Bytes} (h : Rep ((if b.length < 2 ^ 31 then 0 else 2 ^ 64) + m) T t) :
    b.length < 2 ^ 31 ∧ Rep m T t := by
  refine ⟨?_, h.mono (by omega)⟩
  by_contra e; have := h.room; rw [if_neg e] at this; omega

theorem ofResult_spec {m : Result α} {P} (h : WP.spec m P) : ∃ a, Option.ofResult m = some a ∧ P a := by
  obtain ⟨a, rfl, p⟩ := WP.spec_imp_exists h; exact ⟨a, by simp [Option.ofResult], p⟩

theorem op_cost (w : Op ⊕ X → ℕ) (q : Op) : (op q : Machine X RX _).Cost w (w (.inl q)) := Comp.Cost.ask _

theorem exec_bound (m : Result α) (t : Trace) {n} (h : t.length ≤ n) :
    (exec m t : Machine X RX _).Bound wTime n (· = Option.ofResult m) :=
  ((Bound.ask _).map (P' := (· = Option.ofResult m)) _ fun _ _ => rfl).mono h fun _ h => h

theorem exec_eval (G) (m : Result α) (t : Trace) :
    (exec m t : Machine X RX _).prog.eval G = PMF.pure (Option.ofResult m) := rfl

theorem prog_bind {β} (c : Machine X RX α) (k : α → Machine X RX β) :
    Machine.prog (c >>= k) = c.prog >>= fun a => (k a).prog := subst_bind ..
theorem prog_map {β} (c : Machine X RX α) (k : α → β) : Machine.prog (k <$> c) = k <$> c.prog := subst_map ..
theorem word_eval (G) : (Machine.prog (op .word : Machine X RX _)).eval G = PMF.uniformOfFintype Word :=
  (congrArg _ (subst_ask ..)).trans (eval_coin ..)

theorem forFin_eval (G) {c : Machine X RX α} {p} (h : c.prog.eval G = p) (n : ℕ) :
    (Machine.prog (Suite.forFin fun _ : Fin n => c)).eval G = piPMF fun _ => p := by
  induction n with
  | zero => ext x; simp [Suite.forFin, Machine.prog, piPMF_apply, Subsingleton.elim x Fin.elim0]
  | succ n ih =>
    rw [piPMF_fin_succ, ← ih, Suite.forFin, prog_bind, eval_bind, h]
    congr 1; funext a; rw [prog_bind, eval_bind]; rfl

theorem unif_inst {α} (i j : Fintype α) (n m : Nonempty α) :
    @PMF.uniformOfFintype α i n = @PMF.uniformOfFintype α j m := by rw [Subsingleton.elim i j]

theorem words_eval (G) (b : Bytes) :
    (Machine.prog (Suite.forFin fun _ : Fin 17 => (op .word : Machine X RX _))).eval G =
      unif (fun _ : Bytes => Block) b :=
  (forFin_eval G (word_eval G) 17).trans (piPMF_uniform.trans (unif_inst ..))

theorem answer_lift (G) {b : Bytes} {f t} {L : Cost.Table} {Φ : Option table.Table → Cost.Table → Prop}
    (hb : b.length < 2 ^ 31)
    (h : ∀ s v, bytesV s.val = b → s.length = b.length → f s v ⦃ T' a => (L.get b = some (blockV a) ∧ Φ (some T') L) ∨
      (L.get b = none ∧ a = v ∧ Φ (some T') (⟨b, blockV v⟩ :: L)) ⦄) :
    Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0
      ((Machine.answer b f t : Machine X RX _).prog.eval G) (ro (unif _) b L) := by
  obtain ⟨s, e, h1, h2⟩ := toSlice_some hb
  simp only [Machine.answer, e, prog_bind, prog_map, eval_bind, eval_map, words_eval G b, exec_eval, PMF.pure_map]
  cases e' : L.get b with
  | some r =>
    rw [ro_of_some _ e']
    refine .bind_left fun v _ => .pure ?_
    obtain ⟨⟨T', a⟩, ea, ⟨k1, k2⟩ | ⟨k1, -⟩⟩ := ofResult_spec (h s (toBlock v) h1 h2)
    · rw [ea]; exact ⟨Option.some.inj (k1.symm.trans e'), k2⟩
    · cases k1.symm.trans e'
  | none =>
    rw [ro_of_none _ e']
    refine .bind_same _ fun v _ => .pure ?_
    obtain ⟨⟨T', a⟩, ea, ⟨k1, -⟩ | ⟨-, rfl, k2⟩⟩ := ofResult_spec (h s (toBlock v) h1 h2)
    · cases k1.symm.trans e'
    · rw [ea]; exact ⟨blockV_toBlock v, by simpa using k2⟩

theorem table_lift (G) (q : TOp) (T t m) (h : RepO (opUse q + m) T t) :
    Lift (fun o o' => o.1 = o'.1 ∧ RepO m o.2 o'.2) 0
      ((tableCode q T : Machine X RX _).prog.eval G) (sem q t) := by
  obtain ⟨T, rfl, h⟩ := h
  cases q with
  | tick n => exact .pure ⟨rfl, _, rfl, h.mono (by omega)⟩
  | word =>
    simp only [tableCode, prog_map, eval_map, sem]
    refine .map_iff ((Lift.of_eq ((word_eval G).trans (unif_inst ..))).mono ?_ le_rfl)
    rintro _ _ rfl; exact ⟨rfl, _, rfl, h.mono (by omega)⟩
  | hash b =>
    replace h := short_of (m := m) (b := b) h
    obtain ⟨hb, h⟩ := h
    refine .map_right (answer_lift G (Φ := fun T L => RepO m T { t with pub := L }) hb fun s v e l => ?_)
    subst e
    exact WP.spec_mono (hash_spec h s (by omega) v) fun ⟨_, _⟩ =>
      Or.imp (fun k => ⟨k.1, _, rfl, k.2⟩) fun k => ⟨k.1, k.2.1, _, rfl, k.2.2⟩
  | priv b =>
    replace h := short_of (m := m) (b := b) h
    obtain ⟨hb, h⟩ := h
    refine .map_right (answer_lift G (Φ := fun T L => RepO m T { t with priv := L }) hb fun s v e l => ?_)
    subst e
    exact WP.spec_mono (private_spec h s (by omega) v) fun ⟨_, _⟩ =>
      Or.imp (fun k => ⟨k.1, _, rfl, k.2⟩) fun k => ⟨k.1, k.2.1, _, rfl, k.2.2⟩
  | put b v =>
    replace h := short_of (m := m) (b := b) h
    obtain ⟨hb, h⟩ := h
    obtain ⟨s, e, rfl, h2⟩ := toSlice_some hb
    obtain ⟨T', ea, k⟩ := ofResult_spec (put_spec h s (by omega) (toBlock v))
    simp only [tableCode, e, prog_map, eval_map, exec_eval, PMF.pure_map, ea, sem]
    exact .pure ⟨trivial, _, rfl, by simpa using k⟩
  | mark =>
    obtain ⟨T', ea, k⟩ := ofResult_spec (mark_spec h)
    simp only [tableCode, prog_map, eval_map, exec_eval, PMF.pure_map, ea, sem]
    exact .pure ⟨trivial, _, rfl, k⟩
  | undo =>
    obtain ⟨T', ea, k⟩ := ofResult_spec (undo_spec h)
    simp only [tableCode, prog_map, eval_map, exec_eval, PMF.pure_map, ea, sem]
    exact .pure ⟨trivial, _, rfl, k⟩

theorem answer_bound {b : Bytes} {f t} {Φ : Option table.Table → Prop} {n} (hb : b.length < 2 ^ 31)
    (h : ∀ s v, bytesV s.val = b → s.length = b.length →
      (t s v).length ≤ n ∧ f s v ⦃ T' _ => Φ (some T') ⦄) :
    (Machine.answer b f t : Machine X RX _).Bound wTime (17 + n) fun o => Φ o.2 := by
  obtain ⟨s, e, h1, h2⟩ := toSlice_some hb
  simp only [Machine.answer, e]
  refine (Bound.of_cost (Client.forFin_cost (w := wTime) (a := 1) fun _ => op_cost _ .word)).bind
    (m := n) (fun v _ => ?_) le_rfl
  obtain ⟨k1, k2⟩ := h s (toBlock v) h1 h2
  obtain ⟨a, ea, k⟩ := ofResult_spec k2
  exact (exec_bound _ _ k1).map _ fun o ho => by rw [ho, ea]; exact k

theorem table_bound (q : TOp) (T m) (h : ∃ t, RepO (opUse q + m) T t) :
    (tableCode q T : Machine X RX _).Bound wTime (opCost q) fun o => ∃ t, RepO m o.2 t := by
  obtain ⟨t, T, rfl, h⟩ := h
  cases q with
  | tick n => exact (Bound.ask _).map _ fun _ _ => ⟨t, _, rfl, h.mono (by omega)⟩
  | word => exact (Bound.ask _).map _ fun _ _ => ⟨t, _, rfl, h.mono (by omega)⟩
  | hash b =>
    replace h := short_of (m := m) (b := b) h
    obtain ⟨hb, h⟩ := h
    refine (answer_bound (Φ := fun T => ∃ t, RepO m T t) (n := 697 * b.length + 2625) hb
      fun s v e l => ⟨l ▸ hash_steps _ _ _ (by omega), ?_⟩).mono (by simp [opCost]; omega) fun _ h => h
    exact WP.spec_mono (hash_spec h s (by omega) v) fun ⟨_, _⟩ k =>
      k.elim (fun k => ⟨_, _, rfl, k.2⟩) fun k => ⟨_, _, rfl, k.2.2⟩
  | priv b =>
    replace h := short_of (m := m) (b := b) h
    obtain ⟨hb, h⟩ := h
    refine (answer_bound (Φ := fun T => ∃ t, RepO m T t) (n := 697 * b.length + 8250) hb
      fun s v e l => ⟨l ▸ private_steps _ _ _ (by omega), ?_⟩).mono (by simp [opCost]; omega) fun _ h => h
    exact WP.spec_mono (private_spec h s (by omega) v) fun ⟨_, _⟩ k =>
      k.elim (fun k => ⟨_, _, rfl, k.2⟩) fun k => ⟨_, _, rfl, k.2.2⟩
  | put b v =>
    replace h := short_of (m := m) (b := b) h
    obtain ⟨hb, h⟩ := h
    obtain ⟨s, e, h1, h2⟩ := toSlice_some hb
    obtain ⟨T', ea, k⟩ := ofResult_spec (put_spec h s (by omega) (toBlock v))
    simp only [tableCode, e]
    exact (exec_bound _ _ ((put_steps _ _ _ (by omega)).trans (by rw [h2]; rfl))).map _ fun o ho => ⟨_, _, ho.trans ea, k⟩
  | mark =>
    obtain ⟨T', ea, k⟩ := ofResult_spec (mark_spec h)
    exact (exec_bound _ _ (mark_steps _)).map _ fun o ho => ⟨_, _, ho.trans ea, k⟩
  | undo =>
    obtain ⟨T', ea, k⟩ := ofResult_spec (undo_spec h)
    exact (exec_bound _ _ (undo_steps _)).map _ fun o ho => ⟨_, _, ho.trans ea, k⟩

theorem table_calls (q : TOp) (T) : (tableCode q T : Machine X RX _).Calls 0 := by
  have ex : ∀ {α} (m : Result α) t, (exec m t : Machine X RX _).Calls 0 := fun _ _ => (Comp.Cost.ask _).map _
  have an : ∀ b f t, (Machine.answer b f t : Machine X RX _).Calls 0 := fun b f t => by
    unfold Machine.answer; split
    · exact .pure _ _
    · exact Comp.Cost.bind' (Client.forFin_cost (a := 0) fun _ => op_cost _ .word)
        (fun _ => (ex ..).map _) le_rfl
  cases q <;> cases T <;> first
    | exact (Comp.Cost.ask _).map _ | exact .pure _ _ | exact an .. | exact (ex ..).map _ | skip
  simp only [tableCode]; split
  exacts [.pure _ _, (ex ..).map _]

variable {U : Upper X RX (Option α)}

/-- **The table code is the ideal table.** -/
theorem Upper.compile_eval (G) (h : U.Fit) : U.compile.prog.eval G = U.out G {} := by
  obtain ⟨m, hm, h⟩ := h
  rw [Upper.compile, prog_map, eval_map, Upper.out]
  refine close_zero ((Upper.machine_eval G RepO (fun _ _ _ ⟨T, e, h⟩ => ⟨T, e, h.mono (Nat.zero_le _)⟩)
    (table_lift G) h ⟨_, rfl, rep_empty hm⟩).close ?_)
  rintro ⟨a, _⟩ ⟨_, t⟩ ⟨rfl, T, rfl, -⟩; rfl

/-- **Time on the table code.** -/
theorem Upper.compile_runs (h : U.Fit) {n} (hU : U.Bound (wU opCost) n (·.isSome)) : U.compile.Runs n := by
  obtain ⟨m, hm, h⟩ := h
  refine (Upper.machine_time (fun m T => ∃ t, RepO m T t)
    (fun _ _ _ e ⟨t, T, e', h⟩ => ⟨t, T, e', h.mono e⟩) table_bound hU h
    ⟨_, _, rfl, rep_empty hm⟩).map _ ?_
  rintro ⟨a, _⟩ ⟨h, t, T, rfl, -⟩; exact h

theorem Upper.compile_calls {n} (hU : U.Cost (Sum.elim (fun _ => 0) fun _ => 1) n) : U.compile.Calls n :=
  (Upper.machine_calls table_calls hU).map _

end Sylvanite.Cost
