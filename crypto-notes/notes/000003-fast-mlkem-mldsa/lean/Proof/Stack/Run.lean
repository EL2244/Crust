import Proof.Ours
import Proof.Stack.Step
import Isa.Kernel.Meanings
import TCB.Stack
/-! # From the check to `Undisturbed`, by comparison with a run whose stack lies elsewhere -/
namespace PQ.Stack
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi

section
variable (G : Arch) (K : Trie Kind)

/-- The check accepts the next `n` steps. -/
def Ok : Nat → Nat → St → Prop
  | 0, _, _ => True
  | n + 1, pc, A => A.inside = true ∧ ∃ k A' l, K.get pc = some k ∧ k.step G pc A = some (A', l) ∧ ∀ j, some j ∈ l → Ok n j A'

variable {G K}

theorem Ok.less : ∀ {n pc A}, Ok G K (n + 1) pc A → Ok G K n pc A
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨i, k, A', l, a, b, c⟩ => ⟨i, k, A', l, a, b, fun j m => (c j m).less⟩

theorem known_ok {cuts : Cuts} {n j A} (h : ∀ c ∈ cuts, Ok G K n c.1 c.2) (k : known cuts j A = true) : Ok G K n j A := by
  obtain ⟨c, m, e⟩ := List.any_eq_true.1 k
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at e
  exact e.1 ▸ e.2 ▸ h c m

theorem walk_ok {cuts : Cuts} {n} (h : ∀ c ∈ cuts, Ok G K n c.1 c.2) : ∀ {f pc A}, walk G K cuts f pc A = true → A.inside = true → Ok G K (n + 1) pc A
  | f + 1, pc, A, w, i => by
    unfold walk at w
    split at w
    · cases w
    · exact ⟨i, _, A, _, ‹_›, rfl, fun j m => by cases List.mem_singleton.1 m; exact (walk_ok h w i).less⟩
    · split at w
      · cases w
      · simp only [Bool.and_eq_true] at w
        refine ⟨i, _, _, _, ‹_›, ‹_›, fun j m => ?_⟩
        cases List.mem_singleton.1 m
        split at w
        · exact (walk_ok h w.2 w.1).less
        · exact known_ok h w.2
      · refine ⟨i, _, _, _, ‹_›, ‹_›, fun j m => ?_⟩
        have := List.all_eq_true.1 w _ m
        simp only [Option.elim, Bool.and_eq_true] at this
        exact known_ok h this.2

theorem closed_ok {cuts f} (h : closed G K cuts f = true) : ∀ n, ∀ c ∈ cuts, Ok G K n c.1 c.2
  | 0, _, _ => trivial
  | n + 1, c, m => by
    have := List.all_eq_true.1 h c m
    simp only [Bool.and_eq_true] at this
    exact walk_ok (closed_ok h n) this.2 this.1

theorem getC_kinds : ∀ (t : Trie (Mn × Micro)) (k : Nat), (kinds G t).getC k = (t.getC k).bind (kind G ·.2)
  | .nil, _ => rfl
  | .node v l r, k => by
    simp only [kinds, Trie.getC]
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> simp [getC_kinds]

theorem get_kinds {p : Program} {i k} (h : (kinds G (Trie.ofList p.code).meanings).get i = some k) :
    ∃ ins μ, p.code[i]? = some ins ∧ sem ins = some μ ∧ kind G μ = some k := by
  have : (kinds G (Trie.ofList p.code).meanings).get i = ((Trie.ofList p.code).meanings.get i).bind (kind G ·.2) := by
    simp only [Trie.get, Trie.getR_eq]; exact getC_kinds ..
  rw [this, Trie.get_meanings, Trie.get_ofList] at h
  simp only [Option.bind_eq_some_iff, meaning, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨ins, a, μ, b, rfl⟩, c⟩ := h
  exact ⟨ins, μ, a, b, c⟩
end

theorem depth {B : W} {o} (h : o ≤ 1024) : (pos B 1024 - pos B o).toNat = 1024 - o := by
  have : pos B 1024 - pos B o = BitVec.ofNat 64 (1024 - o) := by
    rw [show 1024 = o + (1024 - o) by omega, ← pos_pos, pos, BitVec.add_comm, BitVec.add_sub_cancel]; congr 1; omega
  rw [this, BitVec.toNat_ofNat]; omega

theorem depth_above {B : W} {o} (h : 1024 < o) (k : o < 1032) : 512 < (pos B 1024 - pos B o).toNat := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  simp only [pos]; bv_omega

theorem at_depth {B a : W} (h : (pos B 1024 - a).toNat ≤ 1024) : a = pos B (1024 - (pos B 1024 - a).toNat) := by
  generalize e : (pos B 1024 - a).toNat = d at h ⊢
  simp only [pos] at e ⊢; bv_omega

/-- The run reaches the return address, and its events satisfy `Q`. -/
def Runs (env : Env) (back : W) (Q : Event → Prop) (u : Nat → Loc → W) (s : State) : Prop :=
  ∃ s' tr, Steps env u s s' tr ∧ s'.rip = back ∧ ∀ e ∈ tr, Q e

theorem Runs.next {env back Q u s} (h : Runs env back Q u s) (n : s.rip ≠ back) :
    ∃ s1 e, step env (u 0) s = some (s1, e) ∧ Q e ∧ Runs env back Q (fun t => u (t + 1)) s1 := by
  obtain ⟨s', tr, st, r, q⟩ := h
  cases st with
  | done => exact absurd r n
  | step a b => exact ⟨_, _, a, q _ (List.mem_cons_self ..), _, _, b, r, fun e m => q e (List.mem_cons_of_mem _ m)⟩

/-- `Q` and `Q'` confine the events of the runs with the stack at `B` and at `C`; `N` is the other memory. -/
structure Twin (G : Arch) (S : Nat) (B C : W) (N : W → Prop) (Q Q' : Event → Prop) : Prop where
  other : ∀ e e', Q e → Q' e' → e'.addr = e.addr → e'.size = e.size → e'.isStore = e.isStore → ∀ k < e.size,
    N (pos e.addr k) ∧ (e.isStore = true → ∀ o, Area G S o → pos e.addr k ≠ pos B o)
  own : ∀ e' o, Q' e' → e'.isStore = true → e'.addr = pos C o → o + e'.size ≤ 1024 → 0 < e'.size → 1024 - S ≤ o
  far : ∀ a, N a → (∀ o < 1032, a ≠ pos C o) ∧ ∀ o, 1024 - S ≤ o → o < 1024 → a ≠ pos B o

variable {env : Env} {p : Program} {g : Sig} {fixed : List Loc} {B C back : W} {N Q Q'}

theorem follow (hp : Loaded env p) (hS : g.stack ≤ 512) (T : Twin (arch g.a64 fixed) g.stack B C N Q Q') {u s s' tr} (run : Steps env u s s' tr) :
    (∀ e ∈ tr, e.rip ≠ back) → ∀ (A : St) t r h,
      (s.rip = back ∨ ∃ pc, s.rip = env.sym (.code pc) ∧
        Ok (arch g.a64 fixed) (kinds (arch g.a64 fixed) (Trie.ofList p.code).meanings) tr.length pc A) →
      s.reg (arch g.a64 fixed).sp = pos B A.sp → Held (arch g.a64 fixed) g.stack env.sym back B A s → Rel (arch g.a64 fixed) B N C A s t →
      Rel (arch g.a64 fixed) B (fun a => ¬(0 < (pos B 1024 - a).toNat ∧ (pos B 1024 - a).toNat ≤ g.stack)) B A s r →
      Runs env back Q u s → Runs env back Q' u t →
      ∃ r', Interrupted env g fixed (pos B 1024) u h r r' tr ∧ r'.reg = s'.reg ∧ r'.rip = s'.rip ∧
        ∀ a, r'.mem a = s'.mem a ∨ 0 < (pos B 1024 - a).toNat ∧ (pos B 1024 - a).toNat ≤ g.stack := by
  have ⟨gsp, gred, gfix, stop, stop'⟩ : (arch g.a64 fixed).sp = g.sp ∧ (arch g.a64 fixed).red = (if g.a64 then 0 else 128) ∧
      (arch g.a64 fixed).fixed = fixed ∧ (arch g.a64 fixed).stop ≤ 1032 ∧ 1024 ≤ (arch g.a64 fixed).stop := by
    unfold Sig.sp; cases g.a64 <;> exact ⟨rfl, rfl, rfl, by simp [arch], by simp [arch]⟩
  generalize arch g.a64 fixed = G at *
  have same {A s r M} (sp : s.reg G.sp = pos B A.sp) (R : Rel G B M B A s r) : r.reg = s.reg := funext fun l => by
    by_cases e : l = G.sp
    · rw [e, sp, R.sp]
    · exact R.regs l e
  induction run with
  | done => exact fun _ A t r h _ sp _ _ R _ _ => ⟨r, .done, same sp R, R.rip, fun a => (Classical.em _).symm.imp (R.mem a) id⟩
  | @step u s s1 e s' tr st _ ih =>
    intro nb A t r h at' sp H R R1 run run'
    have er : e.rip = s.rip := by
      unfold step at st
      split at st; · cases st
      split at st; · cases st
      rw [step_eq] at st
      split at st <;> cases st
      rfl
    have nb0 : s.rip ≠ back := er ▸ nb e (List.mem_cons_self ..)
    obtain ⟨pc, rip, ins', k, A', l, hk, hstep, succ⟩ := at'.resolve_left nb0
    obtain ⟨ins, μ, hi, hμ, kd⟩ := get_kinds hk
    obtain ⟨use, move, link, falls, target, Y, e'⟩ := kind_says kd
    have stepping (x : State) (hx : x.rip = s.rip) (v) : step env v x = μ.step env.sym (env.sym (.code (pc + 1))) v x := by
      simp only [step, hx, rip, hp pc ins hi, hμ]
    generalize hnx : env.sym (.code (pc + 1)) = nx at stepping
    obtain ⟨_, _, a0, q, run⟩ := run.next nb0
    cases st.symm.trans a0
    obtain ⟨t1, e2, a2, q', run'⟩ := run'.next (R.rip ▸ nb0)
    rw [stepping _ rfl, step_eq] at st
    rw [stepping _ R.rip, step_eq] at a2
    split at st <;> cases st
    split at a2 <;> cases a2
    have fs : fine μ env.sym nx s = true := ‹_›
    rw [e', Kind.step] at hstep
    obtain ⟨⟨ld, live, rets⟩, acc, hstep⟩ := Option.bind_eq_some_iff.1 hstep
    simp only [St.inside, Bool.and_eq_true, Nat.ble_eq] at ins'
    have st (h : sto μ ≠ []) : (!(sto μ).isEmpty) = true := by simpa using h
    have F : Facts G g.stack μ use A (adr μ env.sym nx s.reg) N B := ⟨fun e k hk =>
      (T.other _ _ q q' (Y.other e _ _ _ _ R.regs) rfl rfl k hk).imp id fun x h => x (st h), fun x hx h z => by
        obtain ⟨h1, h2, -, h4⟩ := Y.own x hx
        rcases access_some acc with ⟨e, -⟩ | ⟨y, hy, -, -, -, -, ⟨e, -⟩ | ⟨-, b, -⟩⟩
        · cases hx.symm.trans e
        · cases hx.symm.trans hy; exact absurd (by simpa [h4] using e) h
        · cases hx.symm.trans hy
          exact T.own _ _ q' (st h) ((h1 ..).trans (by rw [R.sp, pos_moved])) (by show _ + sz μ ≤ _; omega) z⟩
    have F' : Facts G g.stack μ use A (adr μ env.sym nx s.reg) N C :=
      ⟨fun e k hk => ⟨(F.out e k hk).1, fun _ o a => (T.far _ (F.out e k hk).1).1 o (by have := a.2; omega)⟩, F.own⟩
    have sub a (n : N a) : ¬(0 < (pos B 1024 - a).toNat ∧ (pos B 1024 - a).toNat ≤ g.stack) := fun c =>
      (T.far a n).2 _ (by omega) (by omega) (at_depth (by omega))
    have F1 : Facts G g.stack μ use A (adr μ env.sym nx s.reg) (fun a => ¬(0 < (pos B 1024 - a).toNat ∧ (pos B 1024 - a).toNat ≤ g.stack)) B :=
      ⟨fun e k hk => ⟨sub _ (F.out e k hk).1, (F.out e k hk).2⟩, F.own⟩
    have ex a : g.exposed (pos B 1024) r a = true ↔ 1024 - A.sp + G.red < (pos B 1024 - a).toNat ∧ (pos B 1024 - a).toNat ≤ g.stack := by
      simp only [Sig.exposed, ← gsp, ← gred, R1.sp, depth ins'.2, Bool.and_eq_true, decide_eq_true_eq]
    have safe o (h1 : A.sp ≤ o + G.red) (h2 : o < 1032) : ¬g.exposed (pos B 1024) r (pos B o) = true := by
      rw [ex]
      by_cases c : o ≤ 1024
      · rw [depth c]; omega
      · have := depth_above (B := B) (Nat.lt_of_not_le c) h2; omega
    have R2 : Rel G B (fun a => ¬(0 < (pos B 1024 - a).toNat ∧ (pos B 1024 - a).toNat ≤ g.stack)) B A s
        { r with mem := fun a => if g.exposed (pos B 1024) r a then h 0 a else r.mem a } :=
      ⟨R1.rip, R1.regs, R1.sp, fun a n => by
        have : ¬g.exposed (pos B 1024) r a = true := fun c => n ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) ((ex a).1 c).1, ((ex a).1 c).2⟩
        simp only [this]; exact R1.mem a n, fun o b => by
        have := safe o (H.live o b).2 (by have := (H.live o b).1.2; omega)
        simp only [this]; exact R1.live o b⟩
    generalize hr : ({ r with mem := fun a => if g.exposed (pos B 1024) r a then h 0 a else r.mem a } : State) = r0 at R2
    subst hnx
    obtain ⟨H', val⟩ := held_step (u 0) Y stop stop' H sp acc F
    have R' := (rel_step (u 0) _ (link.elim A.link (·.val pc A ld)) Y stop H sp acc R F F' fun o a b =>
      ⟨fun n => (T.far _ n).2 o a b rfl, fun n => (T.far _ n).1 o (by omega) rfl⟩).2
    obtain ⟨L1, R1'⟩ := rel_step (u 0) _ (link.elim A.link (·.val pc A ld)) Y stop H sp acc R2 F1 F1 fun o a b => by
      rw [and_self, depth (by omega)]; omega
    have hA : A' = lift G ⟨A.sp, live, link.elim A.link (·.val pc A ld), rets⟩ move ∧
        ∃ x ∈ l, (post μ env.sym (env.sym (.code (pc + 1))) (u 0) s).rip = place env.sym back x := by
      rcases Y.next env.sym (env.sym (.code (pc + 1))) (u 0) s with ⟨rfl, z⟩ | ⟨x, rfl, z⟩
      · cases target with
        | none => cases hstep; exact ⟨rfl, _, List.mem_cons_self .., z⟩
        | some τ =>
          obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 hstep
          cases e; exact ⟨rfl, some (pc + 1), by simp, z⟩
      · obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hstep
        cases e; exact ⟨rfl, y, List.mem_cons_self .., z.trans (val x y hy)⟩
    obtain ⟨rfl, x, mx, hx⟩ := hA
    obtain ⟨r', I, rest⟩ := ih (fun e m => nb e (List.mem_cons_of_mem _ m)) _ _ _ (fun t => h (t + 1))
      (by cases x with
        | none => exact .inl hx
        | some j => exact .inr ⟨j, hx, succ j mx⟩)
      (by rw [Y.sp, sp]; exact lift_sp ⟨A.sp, live, _, rets⟩ move) (H'.lift move) R' R1' run run'
    have regs := same sp R2
    have evs : ev μ env.sym (env.sym (.code (pc + 1))) r0 = ev μ env.sym (env.sym (.code (pc + 1))) s := by rw [ev, ev, L1, regs]
    refine ⟨r', .step ?_ ?_ (fun k hk => ?_) (fun l m => ?_) I, rest⟩
    · rw [hr, stepping _ R2.rip, step_eq, if_pos (by rw [fine, evs, regs]; exact fs), event, evs, regs, R2.rip]; rfl
    · rw [← gsp, R1.sp, depth ins'.2]; omega
    · refine Bool.eq_false_iff.2 ?_
      rcases access_some acc with ⟨z, -⟩ | ⟨y, hy, b1, b2, -⟩
      · exact fun c => (F1.out z k hk).1 (by have := (ex _).1 c; exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) this.1, this.2⟩)
      · obtain ⟨h1, h2, -⟩ := Y.own y hy
        have : k < y.size := h2 ▸ hk
        show ¬g.exposed _ _ (pos (adr ..) k) = true
        rw [h1, sp, pos_moved, pos_pos]
        exact safe _ (by omega) (by omega)
    · rw [Y.fixed _ _ _ _ l (gfix ▸ m), ← hr]

/-- The states at the call: `t` is `s` with the stack pointer and the return address moved. -/
theorem undisturbed (hp : Loaded env p) (hS : g.stack ≤ 512) {entry u s t}
    (ok : ∀ n, Ok (arch g.a64 fixed) (kinds (arch g.a64 fixed) (Trie.ofList p.code).meanings) n entry (start g.a64))
    (T : Twin (arch g.a64 fixed) g.stack (s.reg g.sp - 1024) (t.reg g.sp - 1024) N Q Q')
    (rip : s.rip = env.sym (.code entry)) (rip' : t.rip = s.rip) (regs : ∀ l, l ≠ g.sp → t.reg l = s.reg l) (mem : ∀ a, N a → t.mem a = s.mem a)
    (cell : g.a64 = false → ∀ k < 8, t.mem (pos (t.reg g.sp) k) = s.mem (pos (s.reg g.sp) k))
    (hb : back = if g.a64 then s.reg A64.link else s.mem.word (s.reg g.sp) 8 0)
    (run : Runs env back Q u s) (run' : Runs env back Q' u t) : Undisturbed env g fixed u s := by
  intro s' tr h st nb
  have top (x : W) : pos (x - 1024) 1024 = x := BitVec.sub_add_cancel ..
  have gsp : (arch g.a64 fixed).sp = g.sp := by unfold Sig.sp; cases g.a64 <;> rfl
  have sp0 : (start g.a64).sp = 1024 := by cases g.a64 <;> rfl
  have lv o (b : (start g.a64).live.testBit o = true) : g.a64 = false ∧ 1024 ≤ o ∧ o < 1024 + 8 := by
    cases e : g.a64 <;> rw [e] at b
    · exact ⟨rfl, bits_test.1 b⟩
    · simp [start] at b
  have := follow (back := back) hp hS T st (hb ▸ nb) (start g.a64) t s h (.inr ⟨entry, rip, ok _⟩) (by rw [gsp, sp0, top]) ?_
    ⟨rip', gsp ▸ regs, by rw [gsp, sp0, top], mem, fun o b => ?_⟩ ⟨rfl, fun _ _ => rfl, by rw [gsp, sp0, top], fun _ _ => rfl, fun _ _ => rfl⟩ run run'
  · rwa [top] at this
  · refine ⟨fun r q => ?_, fun x q => ?_, fun o b => ?_⟩
    · cases e : g.a64 <;> rw [e] at q hb <;> cases q
      exact hb.symm
    · cases e : g.a64 <;> rw [e] at q hb <;> simp only [start, if_true, Bool.false_eq_true, if_false, List.mem_singleton, List.not_mem_nil] at q
      subst q
      exact ⟨by rw [top]; exact hb.symm, Nat.sub_le .., Nat.le_refl _⟩
    · obtain ⟨e, a, b⟩ := lv o b
      rw [sp0, e]
      exact ⟨⟨by omega, b⟩, by omega⟩
  · obtain ⟨e, a, b⟩ := lv o b
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le a
    rw [← pos_pos, ← pos_pos, top, top]
    exact cell e k (by omega)

end PQ.Stack
