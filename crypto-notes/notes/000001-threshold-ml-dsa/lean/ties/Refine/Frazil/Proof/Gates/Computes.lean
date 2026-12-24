import Refine.Frazil.Proof.Gates.Base
import Refine.Frazil.Proof.Tables.Sim
/-! # The builder computes -/
noncomputable section
namespace Refine.Frazil.Tables.Proof.Gates
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Build hiding Built May
open _root_.MoulinCores.Circuits (Bit)
open frazil.batch (Builder)
set_option maxRecDepth 8000
variable {c d e : Program} {n k : ℕ} {x u : ℕ → Bit}

/-- A wire of k bits that a call has returned. -/
def Live (k : ℕ) (c : Program) (w : ℕ) : Prop := Build.Has c w ∧ IsWire c.plan w .Bit k
theorem Go.live (g : Go c d) {w} (h : Live k c w) : Live k d w := ⟨g.ext.has _ h.1, (isWire_up g.ext h.2).1⟩

/-- One new wire, with no place and no row. -/
theorem node_step (b : Spread.Built c n) {y : Node} {q} (hd : d = (addNode y (Build.need c q)).2) (hr : y.ring = .Bit) (hk : y.count.val = k) :
    Live k d c.plan.nodes.val.length ∧ node d.plan c.plan.nodes.val.length = y := by
  obtain ⟨a1, a2, -⟩ := node_addNode (b.sound.need q) y
  rw [← hd] at a1 a2
  change _ = c.plan.nodes.val.length + 1 at a1
  change node d.plan c.plan.nodes.val.length = y at a2
  refine ⟨⟨⟨by omega, fun s hs _ t => ?_⟩, by omega, by rw [a2, hr], by rw [a2, hk]⟩, a2⟩
  obtain ⟨a, ha, t⟩ := Option.map_eq_some_iff.1 t
  have := (b.sound.steps s (by rw [hd] at hs; exact hs)).2.2.2.2 a ha
  omega

variable (W : Words64) (b : Spread.Built c n)
include W b
theorem sum_step (l : Slice Wire) (one : Bool) (h0 : l.val ≠ []) (hl : ∀ w ∈ l.val, Live k c w.val) (hn : n + (l.val.length + 1) < 2 ^ 31) :
    ∃ w d, Program.sum_of c l one = ok (w, d) ∧ Spread.Built d (n + (l.val.length + 1)) ∧ Go c d ∧ Live k d w.val ∧
      ∀ x u, Clear k d.plan x u → x w.val = (l.val.map (x ·.val)).sum + bit one := by
  have ok' : (Call.sumOf l.val one).Ok c := ⟨h0, fun y hy => (hl y hy).1⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a, -⟩ := (Spread.calls_holds.1 W).2 c
  have v : (Build.vec l.val).val = l.val := vec_val (by omega)
  have z : (sumOf l.val one c).1.val = c.plan.nodes.val.length := b.sound.word_nodes
  have g : Go c (sumOf l.val one c).2 := go_call b (.sumOf l.val one) trivial ok' hn
  obtain ⟨i, o⟩ := node_step (k := k) (d := (sumOf l.val one c).2) b rfl rfl (hl _ (get_mem (List.length_pos_iff.2 h0))).2.2.2
  refine ⟨(sumOf l.val one c).1, (sumOf l.val one c).2, a l one ⟨n, b, ok', hn⟩, b.call (.sumOf l.val one) ok' le_rfl hn, g, by rw [z]; exact i, fun x u h => ?_⟩
  rw [z, h.sums _ _ one i.2 (congrArg (·.op) o), v]
theorem given_step (i : Usize) (hi : i.val = k) (hn : n + (k + 1) < 2 ^ 31) :
    ∃ w d, Program.given c .Bit i 0#usize 0#u32 = ok (w, d) ∧ Spread.Built d (n + (k + 1)) ∧ Go c d ∧ Live k d w.val ∧
      (node d.plan w.val).op = .Given ∧ w.val = c.plan.nodes.val.length := by
  have ok' : (Call.given .Bit i 0#usize 0#u32).Ok c := ok_bit
  have ck : (Call.given .Bit i 0#usize 0#u32).cost c = k + 1 := by simp [Call.cost, hi]
  obtain ⟨-, -, -, -, a, -⟩ := (Spread.calls_holds.1 W).2 c
  have z : (given .Bit i 0#usize 0#u32 c).1.val = c.plan.nodes.val.length := b.sound.word_nodes
  have g : Go c (given .Bit i 0#usize 0#u32 c).2 := go_call b (.given .Bit i 0#usize 0#u32) trivial ok' (ck ▸ hn)
  obtain ⟨j, o⟩ := node_step (k := k) (d := (given .Bit i 0#usize 0#u32 c).2) b rfl rfl hi
  exact ⟨(given .Bit i 0#usize 0#u32 c).1, (given .Bit i 0#usize 0#u32 c).2, a _ _ _ _ ⟨n, b, ok', ck ▸ hn⟩, b.call (.given .Bit i 0#usize 0#u32) ok' (by omega) hn, g,
    by rw [z]; exact j, by rw [z]; exact congrArg (·.op) o, z⟩
omit W b in
theorem form_facts {p : alloc.vec.Vec (Wire × Wire)} {y} (h0 : p.val ≠ [] ∨ y.isSome) (hl : ∀ w ∈ formWires ⟨p, y, none⟩, Live k c w) :
    Named c ⟨p, y, none⟩ ∧ (head c ⟨p, y, none⟩).ring = .Bit ∧ (head c ⟨p, y, none⟩).count.val = k ∧
      ∀ U, (Call.keep ⟨p, y, none⟩ U 0#usize).cost c ≤ (p.val.length + 4) * (k + 8) ∧ (Call.open ⟨p, y, none⟩ U 0#usize).cost c ≤ (p.val.length + 4) * (k + 8) := by
  have ne : formWires ⟨p, y, none⟩ ≠ [] := by
    rcases h0 with h | h
    · obtain ⟨a, l, q⟩ := List.exists_cons_of_ne_nil h; simp [formWires, q]
    · obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h; simp [formWires]
  have h := (hl _ (get_mem (List.length_pos_iff.2 ne))).2.2
  have h1 : (head c ⟨p, y, none⟩).ring = .Bit := h.1
  have h2 : (head c ⟨p, y, none⟩).count.val = k := h.2
  refine ⟨⟨ne, fun w hw => (hl w (by rwa [reads_none rfl] at hw)).1⟩, h1, h2, fun U => ?_⟩
  have : (k + 63) / 64 ≤ k + 1 := by omega
  simp only [Call.cost, h1, h2, room, starWires, Option.toList, List.flatMap_nil, List.map_nil, List.sum_nil, and_self]
  show _ + 0 + 0 + 5 ≤ _
  nlinarith
theorem keep_step (p : alloc.vec.Vec (Wire × Wire)) (y) (U) (h0 : p.val ≠ [] ∨ y.isSome) (hl : ∀ w ∈ formWires ⟨p, y, none⟩, Live k c w)
    (hn : n + (p.val.length + 4) * (k + 8) < 2 ^ 31) :
    ∃ w d, Program.keep c ⟨p, y, none⟩ U 0#usize = ok (w, d) ∧ Spread.Built d (n + (p.val.length + 4) * (k + 8)) ∧ Go c d ∧ Live k d w.val ∧
      ∀ x u, Clear k d.plan x u → x w.val = worth x ⟨p, y, none⟩ := by
  obtain ⟨ok', h1, h2, ck⟩ := form_facts h0 hl
  have ck := (ck U).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, a, -⟩ := (Spread.calls_holds.1 W).2 c
  have ext : Go c (keep ⟨p, y, none⟩ U 0#usize c).2 := go_keep b ok' (by omega)
  have B : Spread.Built (keep ⟨p, y, none⟩ U 0#usize c).2 _ := b.call (.keep ⟨p, y, none⟩ U 0#usize) ok' (Nat.add_le_add_left ck _) hn
  have a := a ⟨p, y, none⟩ U 0#usize ⟨n, b, ok', by omega⟩
  obtain ⟨a1, a2, ⟨g, j, a3⟩, a4, a5, a6, a7, s, i, a8⟩ := keep_facts b.sound ok' U 0#usize (by omega)
  generalize keep ⟨p, y, none⟩ U 0#usize c = z at *
  obtain ⟨z, d⟩ := z
  dsimp only at *
  refine ⟨z, d, a, B, ext, ⟨a1 ▸ a7, by omega, by rw [a1, a5, h1], by rw [a1, a6, h2]⟩, fun x u h => ?_⟩
  · have := h.rows _ (a8 ▸ List.mem_append_right _ (List.mem_singleton_self _)) h1 h2 rfl rfl vec_nil rfl
    simpa using this.symm
theorem open_step (p : alloc.vec.Vec (Wire × Wire)) (y) (U) (h0 : p.val ≠ [] ∨ y.isSome) (hl : ∀ w ∈ formWires ⟨p, y, none⟩, Live k c w)
    (hn : n + (p.val.length + 4) * (k + 8) < 2 ^ 31) :
    ∃ v d, Program.open c ⟨p, y, none⟩ U 0#usize = ok (v, d) ∧ Spread.Built d (n + (p.val.length + 4) * (k + 8)) ∧ Go c d ∧
      ∀ x u, Clear k d.plan x u → u v.val = worth x ⟨p, y, none⟩ := by
  obtain ⟨ok', h1, h2, ck⟩ := form_facts h0 hl
  have ck := (ck U).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, a, -⟩ := (Spread.calls_holds.1 W).2 c
  have ext : Go c («open» ⟨p, y, none⟩ U 0#usize c).2 := go_open b ok' (by omega)
  obtain ⟨a1, a2, a3, s, i, a8⟩ := open_facts b.sound ⟨p, y, none⟩ U 0#usize
  refine ⟨(«open» ⟨p, y, none⟩ U 0#usize c).1, («open» ⟨p, y, none⟩ U 0#usize c).2, a _ _ _ ⟨n, b, ok', by omega⟩, b.call (.open _ U 0#usize) ok' (by omega) hn, ext, fun x u h => ?_⟩
  · have := h.rows _ (a8 ▸ List.mem_append_right _ (List.mem_singleton_self _)) h1 h2 rfl rfl vec_nil rfl
    simpa using this.symm
omit W b

/-! ## The builder -/
section
variable {b b₀ b' : Builder}
theorem holds_up (g : Go b.program b'.program) : Stays (Holds k x u) b b' :=
  fun _ _ h => ⟨g.ext.has _ h.1, (isWire_up g.ext h.2.1).1, fun t => h.2.2 (clear_back g.ext t)⟩
theorem Go.continues (g : Go b.program b'.program) (e : b'.fixed = b.fixed) (e' : b'.all = b.all) : Continues b b' :=
  ⟨e, e', g.ext, fun k x u => ⟨holds_up g, clear_back g.ext, g.on k x u⟩⟩
theorem continues_up (g : Go b.program b'.program) (h : Continues b₀ b) (e : b'.fixed = b.fixed := by rfl) (e' : b'.all = b.all := by rfl) :
    Continues b₀ b' := (Go.trans ⟨h.2.2.1, fun k x u => (h.2.2.2 k x u).2.2⟩ g).continues (e.trans h.1) (e'.trans h.2.1)
theorem continues_refl (b : Builder) : Continues b b := (Go.refl _).continues rfl rfl
/-- A mask and the vector that has opened under it. -/
abbrev Masked (k : ℕ) (x u : ℕ → Bit) (c : Program) (a : Wire × Public) (y : Bit) : Prop :=
  IsWire c.plan a.1.val .Bit k ∧ (node c.plan a.1.val).op = .Given ∧ (Clear k c.plan x u → u a.2.val = y + x a.1.val)
theorem Masked.up (g : Go c d) {a y} (h : Masked k x u c a y) : Masked k x u d a y :=
  ⟨(isWire_up g.ext h.1).1, (isWire_up g.ext h.1).2.trans h.2.1, fun t => h.2.2 (clear_back g.ext t)⟩
theorem gives_up {a l v} (g : Go b.program d) (h : Gives k x u b a l v) : Gives k x u { b with program := d } a l v := by
  unfold Gives at h ⊢
  split
  · rw [if_pos ‹_›] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp fun _ _ t => Masked.up g t⟩
  · rw [if_neg ‹_›] at h; exact h.imp fun _ _ t => holds_up (b' := { b with program := d }) g _ _ t
theorem all_facts {l : List Wire} {v} (h : List.Forall₂ (Holds k x u b) l v) :
    (∀ w ∈ l, Live k b.program w.val) ∧ (Clear k b.program.plan x u → l.map (x ·.val) = v) := by
  induction h with
  | nil => simp
  | cons a _ ih => exact ⟨List.forall_mem_cons.2 ⟨⟨a.1, a.2.1⟩, ih.1⟩, fun t => by rw [List.map_cons, a.2.2 t, ih.2 t]⟩
theorem summed_facts {p : alloc.vec.Vec (Wire × Wire)} {y z} (h : Summed (Holds k x u) b p.val y z) :
    (∀ a ∈ p.val, Live k b.program a.1.val ∧ Live k b.program a.2.val) ∧ (∀ a ∈ y, Live k b.program a.val) ∧
      (Clear k b.program.plan x u → worth x ⟨p, y, none⟩ = z) := by
  obtain ⟨v, t, h1, h2, rfl⟩ := h
  have a : (∀ a ∈ p.val, Live k b.program a.1.val ∧ Live k b.program a.2.val) ∧
      (Clear k b.program.plan x u → (p.val.map fun a => x a.1.val * x a.2.val) = v.map fun a => a.1 * a.2) := by
    generalize p.val = q at h1
    induction h1 with
    | nil => simp
    | cons a _ ih => exact ⟨List.forall_mem_cons.2 ⟨⟨⟨a.1.1, a.1.2.1⟩, a.2.1, a.2.2.1⟩, ih.1⟩, fun t => by
        rw [List.map_cons, List.map_cons, a.1.2.2 t, a.2.2.2 t, ih.2 t]⟩
  refine ⟨a.1, fun w e => ?_, fun s => ?_⟩
  · cases h2 <;> cases e; exact ⟨‹Holds ..›.1, ‹Holds ..›.2.1⟩
  · show (p.val.map _).sum + y.elim 0 _ = _
    rw [a.2 s]
    cases h2
    · exact congrArg _ (‹Holds ..›.2.2 s)
    · rfl
theorem form_live {p : alloc.vec.Vec (Wire × Wire)} {y : Option Wire} (h1 : ∀ a ∈ p.val, Live k c a.1.val ∧ Live k c a.2.val)
    (h2 : ∀ a ∈ y, Live k c a.val) : ∀ w ∈ formWires ⟨p, y, none⟩, Live k c w := fun w hw => by
  simp only [formWires, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨a, ha, rfl | rfl⟩ | ⟨a, ha, rfl⟩
  exacts [(h1 a ha).1, (h1 a ha).2, h2 a ha]
end

variable (W : Words64) {N : ℕ} (hN : n + N * (k + 512) < 2 ^ 31)
include W hN
theorem computes {S : Builder → ℕ → Prop} {Q : Builder → Prop} (hS : ∀ b m, S b m ↔ Room b (n + m * (k + 512)) ∧ Q b)
    (hQ : ∀ b d, Go b.program d → Q b → Q { b with program := d }) :
    Computes Builder.Insts.FrazilTablesGatesWire N S (Holds k x u) := by
  refine ⟨⟨by nlinarith, fun b m m' h e => ?_⟩, fun b m l v one h hm h0 hl hv => ?_, fun b m p y z h hm h0 hz => ?_⟩
  · obtain ⟨⟨⟨r, h1, h2⟩, h3⟩, q⟩ := (hS b m).1 h
    have := Nat.mul_le_mul_right (k + 512) e
    exact (hS b m').2 ⟨⟨⟨r, by omega, h2⟩, by omega⟩, q⟩
  · obtain ⟨⟨⟨r, h1, h2⟩, h3⟩, q⟩ := (hS b m).1 h
    have := Nat.mul_le_mul_right (k + 512) hm
    rw [Nat.add_mul] at this
    obtain ⟨a1, a2⟩ := all_facts hv
    obtain ⟨w, d, e, B, g, i, val⟩ := sum_step W h2 l one h0 a1 (by omega)
    show Builder.Insts.FrazilTablesGatesWire.sum b l one ⦃ _ ⦄
    unfold Builder.Insts.FrazilTablesGatesWire.sum
    rw [e]
    simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨(hS _ _).2 ⟨⟨⟨_, by rw [Nat.add_mul]; omega, B⟩, by show b.opened.val.length ≤ _; rw [Nat.add_mul]; omega⟩, hQ b d g q⟩,
      ⟨i.1, i.2, fun t => by rw [val x u t, a2 (clear_back g.ext t)]⟩, holds_up g⟩
  · obtain ⟨⟨⟨r, h1, h2⟩, h3⟩, q⟩ := (hS b m).1 h
    have := Nat.mul_le_mul_right (k + 512) hm
    rw [Nat.add_mul] at this
    have := Nat.mul_le_mul_left (p.val.length + 4) (show k + 8 ≤ k + 512 by omega)
    obtain ⟨a1, a2, a3⟩ := summed_facts hz
    obtain ⟨w, d, e, B, g, i, val⟩ := keep_step W h2 p y b.all h0 (form_live a1 a2) (by omega)
    show Builder.Insts.FrazilTablesGatesWire.keep b p y ⦃ _ ⦄
    unfold Builder.Insts.FrazilTablesGatesWire.keep
    rw [e]
    simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨(hS _ _).2 ⟨⟨⟨_, by rw [Nat.add_mul m]; omega, B⟩, by show b.opened.val.length ≤ _; rw [Nat.add_mul m]; omega⟩, hQ b d g q⟩,
      ⟨i.1, i.2, fun t => by rw [val x u t, a3 (clear_back g.ext t)]⟩, holds_up g⟩

theorem lasts (b₀ : Builder) : Lasts Builder.Insts.FrazilTablesGatesWire N (fun b m => Room b (n + m * (k + 512)) ∧ Continues b₀ b)
    (Holds k x u) fun b => Gives k x u b b₀.program.plan.nodes.val.length := by
  have C (l v) := computes (x := x) (u := u) W hN (S := fun b m => (Room b (n + m * (k + 512)) ∧ Continues b₀ b) ∧ Gives k x u b b₀.program.plan.nodes.val.length l v)
    (Q := fun b => Continues b₀ b ∧ Gives k x u b b₀.program.plan.nodes.val.length l v) (fun _ _ => and_assoc) fun b d g q => ⟨continues_up g q.1, gives_up g q.2⟩
  refine ⟨C, fun b m p y z l v h gv hm h0 hz => ?_⟩
  show Builder.Insts.FrazilTablesGatesWire.last b p y ⦃ _ ⦄
  by_cases fx : b.fixed = true
  case neg =>
    have nf := fx
    unfold Builder.Insts.FrazilTablesGatesWire.last
    rw [if_neg nf]
    have K := (C l v).keep b m p y z ⟨h, gv⟩ (by omega) (.inl h0) hz
    have fx : ∀ r, Builder.Insts.FrazilTablesGatesWire.keep b p y = ok r → r.2.fixed = b.fixed := fun r e => by
      unfold Builder.Insts.FrazilTablesGatesWire.keep at e
      obtain ⟨a, -, e⟩ := bind_inv e
      cases Result.ok_injective e; rfl
    obtain ⟨r, e, ⟨s, t⟩, i, st⟩ := spec_imp_exists K
    change Builder.Insts.FrazilTablesGatesWire.keep b p y = ok r at e
    have f := fx r e
    rw [e, spec_ok]
    refine ⟨((C l v).room.2 _ _ _ ⟨s, t⟩ (by omega)).1, ?_, st⟩
    unfold Gives at t ⊢
    rw [if_neg (by rw [f]; exact nf)] at t ⊢
    exact List.rel_append t (.cons i .nil)
  case pos =>
    obtain ⟨⟨⟨r, h1, h2⟩, h3⟩, q⟩ := h
    have := Nat.mul_le_mul_right (k + 512) hm
    have := Nat.mul_le_mul_left (p.val.length + 4) (show k + 8 ≤ k + 512 by omega)
    have split : (m + (p.val.length + 6)) * (k + 512) = m * (k + 512) + (p.val.length + 4) * (k + 512) + 2 * (k + 512) := by ring
    obtain ⟨a1, a2, a3⟩ := summed_facts hz
    have p0 : 0 < p.val.length := List.length_pos_iff.2 h0
    have l0 := (a1 p.val[0] (List.getElem_mem p0)).1
    have cnt : Program.count b.program p.val[0].1 = ok (wire b.program p.val[0].1).count :=
      (((Spread.calls_holds.1 W).2 b.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ l0.1.1).2
    obtain ⟨mask, d1, e1, B1, g1, i1, o1, new⟩ := given_step W h2 (wire b.program p.val[0].1).count l0.2.2.2 (by omega)
    obtain ⟨w1, d2, e2, B2, g2, i2, v2⟩ : ∃ w1 d2, (match y with
        | none => ok (d1, mask)
        | some x => do
          let s ← lift (Array.to_slice (Array.make 2#usize [x, mask]))
          let (mask1, p2) ← Program.sum_of d1 s false
          ok (p2, mask1) : Result (Program × Wire)) = ok (d2, w1) ∧ (∃ s ≤ r + (k + 1) + 3, Spread.Built d2 s) ∧ Go d1 d2 ∧ Live k d2 w1.val ∧
        (Clear k d2.plan x u → x w1.val = y.elim 0 (x ·.val) + x mask.val) := by
      cases y with
      | none => exact ⟨mask, d1, rfl, ⟨_, by omega, B1⟩, .refl _, i1, fun _ => by simp⟩
      | some a =>
        have sv : (Array.to_slice (Array.make 2#usize [a, mask])).val = [a, mask] := by simp [Array.make]
        obtain ⟨w, d, e, B, g, i, val⟩ := sum_step W B1 (Array.to_slice (Array.make 2#usize [a, mask])) false (by simp [sv])
          (by rw [sv]; exact List.forall_mem_cons.2 ⟨g1.live (a2 a rfl), by simpa using i1⟩) (by rw [sv]; simp; omega)
        refine ⟨w, d, by simp only [lift, bind_tc_ok, e, uncurry_apply_pair], ⟨_, by rw [sv]; simp, B⟩, g, i, fun t => ?_⟩
        rw [val x u t, sv]; simp [bit]
    obtain ⟨s, hs, B2⟩ := B2
    have g12 := g1.trans g2
    obtain ⟨pub, d3, e3, B3, g3, v3⟩ := open_step W B2 p (some w1) b.all (.inl h0)
      (form_live (fun a ha => ⟨g12.live (a1 a ha).1, g12.live (a1 a ha).2⟩) fun a e => by cases e; exact i2) (by omega)
    have g := g12.trans g3
    obtain ⟨o, e4, v4⟩ := spec_imp_exists (alloc.vec.Vec.push_spec b.opened pub (by scalar_tac))
    have ix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Wire × Wire)) p 0#usize = ok p.val[0] := by
      obtain ⟨a, e, t⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec p 0#usize (by simpa using p0))
      simp only [alloc.vec.Vec.index_slice_index, e, t]; simp
    generalize p.val[0] = w0 at ix cnt e1
    obtain ⟨w0, w0'⟩ := w0
    have run : Builder.Insts.FrazilTablesGatesWire.last b p y = ok (mask, { b with program := d3, opened := o }) := by
      unfold Builder.Insts.FrazilTablesGatesWire.last
      dsimp only at cnt e1
      simp only [fx, if_true, ix, cnt, e1, bind_tc_ok, uncurry_apply_pair]
      cases y <;> dsimp only at e2 ⊢ <;> rw [e2] <;> simp only [e3, e4, bind_tc_ok, uncurry_apply_pair]
    rw [run, spec_ok]
    dsimp only
    unfold Gives at gv ⊢
    rw [if_pos fx] at gv
    rw [if_pos fx]
    obtain ⟨n1, n0, n2, n3⟩ := gv
    refine ⟨⟨⟨⟨_, by omega, B3⟩, by show o.val.length ≤ _; rw [v4]; simp; omega⟩, continues_up g q⟩, ⟨?_, fun w hw => (List.mem_append.1 hw).elim (n0 w) fun e => by rw [List.mem_singleton.1 e, new]; exact q.2.2.1.nodes.1,
      by simp [v4, n2], ?_⟩, holds_up g⟩
    · refine List.nodup_append.2 ⟨n1, List.nodup_singleton _, fun a ha _ hb e => ?_⟩
      obtain rfl := List.mem_singleton.1 hb
      subst e
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem ha
      have := (List.forall₂_iff_get.1 n3).2 i (by simp; omega) (by have := n3.length_eq; simp at this; omega)
      have := this.1.1
      simp [e] at this
      omega
    · show List.Forall₂ _ ((l ++ [mask]).zip o.val) _
      rw [v4, List.zip_append n2]
      refine List.rel_append (n3.imp fun _ _ t => Masked.up g t) (.cons ⟨((g2.trans g3).live i1).2,
        (isWire_up (g2.trans g3).ext i1.2).2.trans o1, fun t => ?_⟩ .nil)
      rw [v3 x u t, ← a3 (clear_back g.ext t)]
      show _ + x w1.val = _
      rw [v2 (clear_back g3.ext t), add_assoc]

omit hN in
theorem clear_finish (h : Spread.Built c n) {P} (hP : P ∈ Spread.finish c) (t : Clear k P x u) : Clear k c.plan x u := by
  unfold Spread.finish at hP
  split at hP
  swap
  · cases hP
  obtain rfl := Option.some.inj hP
  have hn := h.lt
  have y := h.ready
  obtain ⟨i1, k1, -⟩ := linked_of y.inv hn y.unclosed fun ok => ⟨y.outward.2 ok, y.zoned ok⟩
  obtain ⟨V, ev⟩ := Code.cutRounds_steps (Build.settle (Spread.checked (weigh (linked (opening c)))))
  unfold Spread.closed at t
  rw [show Spread.cutRounds _ = _ from ev _] at t
  generalize linked (opening c) = d at *
  have w1 := weighedOf_le i1.1
  have wv : (weigh d).plan.weighed.val = weighedOf d := word_val (by omega)
  obtain ⟨-, g, -⟩ := Spread.checked_spec W ((weigh_inv i1).mono (m := n + 2 ^ 20 + 1) (by omega) (by omega)) (by omega) (by omega)
  have a : Clear k (weigh d).plan x u := clear_back g.ext ⟨t.sums, t.rows⟩
  exact clear_back k1.ext ⟨a.sums, a.rows⟩

end Refine.Frazil.Tables.Proof.Gates

namespace Refine.Frazil.Tables.Proof
open Refine.SeedEngine
theorem builderComputes [frazil.Ext] (W : Words64) : BuilderComputes := fun b₀ _ _ _ _ _ hN =>
  ⟨Gates.computes W hN (fun _ _ => Iff.rfl) fun _ _ g q => Gates.continues_up g q, Gates.lasts W hN b₀⟩
theorem builderKeeps (W : Words64) : BuilderKeeps := by
  rintro b s ⟨⟨r, hr, B⟩, ho⟩
  refine ⟨fun y hy ok hs => ⟨⟨⟨_, le_rfl, B.call y ok (by omega) hs⟩, ho.trans (Nat.le_add_right ..)⟩,
    (Gates.go_call B y hy ok (by omega)).continues rfl rfl, ?_⟩,
    ⟨⟨⟨r, hr, B.inParts⟩, ho⟩, rfl⟩, ⟨⟨⟨r, hr, B⟩, by simp [vector]⟩, fun k x u a => ?_⟩, fun P hP k x u => Gates.clear_finish W B hP⟩
  · rintro a rfl w x u
    have z : w.val = b.program.plan.nodes.val.length := B.sound.word_nodes
    obtain ⟨i, -⟩ := Gates.node_step (d := (Batch.Build.low a b.program).2) B rfl rfl rfl
    exact ⟨z ▸ i.1, z ▸ i.2, fun _ => rfl⟩
  · unfold Gives; split
    · simp [vector]
    · exact .nil
end Refine.Frazil.Tables.Proof
