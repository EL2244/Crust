import Refine.SeedEngineFirm.Proof.Audit.Draft
import Refine.SeedEngineFirm.Proof.Builder
/-! # A finished draft -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word vec snoc)
open Builder (importLine Built May Copied keeps_holds grown_holds firmCalls_holds laterCalls_holds)
open seed_engine.program.audit (Taken)
open seed_engine.firm.audit (Draft)
namespace Audit
variable {d : Draft} {l : List Plan} {n m : ℕ} {c : Program} {Q : Plan} {t : Taken}

theorem built_mono (h : Built c n) (h1 : n ≤ m) (h2 : m < 2 ^ 31) : Built c m := by
  cases h with
  | batch t U _ a b => exact .batch t U m a (b.trans h1) h2
  | run t U _ a => exact .run t U m a h2
  | audit t U _ a => exact .audit t U m a h2
  | call x a b e => exact .call x a b (e.trans h1) h2
  | within x a b e f g => exact .within x a b e (f.trans h1) (g.trans h1) h2
/-- A call keeps the copies. -/
theorem copied_next {x} (h : May c x) (k : Copied Q c t) : Copied Q (x.next c) t := by
  obtain ⟨⟨-, -, -, -, -, back, -⟩, wires, ⟨-, pre⟩, -⟩ := keeps_holds c x h
  refine ⟨fun a m => ?_, fun a m => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := k.wires a m
    obtain ⟨lt, e, has⟩ := wires _ k2.1
    exact ⟨k1, ⟨lt, fun ok => has (k2.2 (Bool.eq_false_iff.2 fun y => by simp [back y] at ok))⟩, by rw [e]; exact k3⟩
  · obtain ⟨k1, k2, k3⟩ := k.publics a m
    have lt := k2.trans_le pre.length_le
    exact ⟨k1, lt, by rw [← k3, ← shown_eq lt, ← shown_eq k2]; exact (pre.getElem k2).symm⟩
/-- What the program c of a draft keeps. -/
structure Keeping (d : Draft) (l : List Plan) (n : ℕ) (c : Program) : Prop where
  built : Built c n
  kind : c.plan.terms = d.terms ∧ c.plan.parties.preparers = d.online ∧ IsAudit c.plan ∧ c.wide = none
  size : c.plan.nodes.val.length ≤ n ∧ c.plan.publics.val.length ≤ n ∧ c.plan.lines.val.length ≤ n
  taken : List.Forall₂ (fun Q t => Q.terms = d.terms ∧ Copied Q c t) l d.taken.val
theorem Keeping.next (h : Keeping d l n c) {x} (may : May c x) (hx : ∀ b, x ≠ .old (.first (.checkRing b))) : let y := x.next c
    (y.plan.terms = d.terms ∧ y.plan.parties.preparers = d.online ∧ IsAudit y.plan ∧ y.wide = none) ∧
      List.Forall₂ (fun Q t => Q.terms = d.terms ∧ Copied Q y t) l d.taken.val := by
  obtain ⟨⟨a1, a2, -, a4, -, -, a5⟩, -⟩ := keeps_holds _ _ may
  obtain ⟨k1, k2, k3, k4⟩ := h.kind
  exact ⟨⟨a1.trans k1, (congrArg _ a2).trans k2, a4.2 k3, (a5 hx).trans k4⟩, h.taken.imp fun _ _ a => ⟨a.1, copied_next may a.2⟩⟩
theorem Keeping.lines (hQ : FirmOk Q ∧ Q.run = true ∧ Q.terms = d.terms) {S : ℕ} (c₀ : Program) (L : List ℕ)
    (hL : ∀ i ∈ L, i < Q.lines.val.length ∧ (line Q i).form.star = none) : ∀ {n c t T}, Keeping d l n c → Copied Q c t →
      let k := (L.map fun i => (Builder.Call.copy Q (word i) ⟨vec [], vec []⟩).cost c₀).sum
      t.wires.val.length ≤ T → t.publics.val.length ≤ T → T + k ≤ S → 3 * S ≤ n → n + k + 3 * S < 2 ^ 31 →
      let s := (L.forM (importLine Q) (c, t)).2; Keeping d l (n + k) s.1 ∧ Copied Q s.1 s.2 := by
  induction L with
  | nil => exact fun h k _ _ _ _ _ => ⟨h, k⟩
  | cons i L ih =>
    intro n c t T h k
    dsimp only
    intro h1 h2 h3 h4 h5
    obtain ⟨⟨i1, i2⟩, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨e, c1, c2, c3⟩ := cost_eq i1 c c₀ t
    have g := adds_line Q i (c, t)
    have := h.size
    simp only [List.map_cons, List.sum_cons, Grows] at g h3 h5 ⊢
    have ok : (Builder.Call.copy Q (word i) t).Ok c := ⟨hQ.1, hQ.2.1, hQ.2.2.trans h.kind.1.symm, h.kind.2.2.1, e.symm ▸ i1, e.symm ▸ i2, k⟩
    have may : May c (.copy Q (word i) t) := ⟨n, h.built, ok, by omega⟩
    have next : (Builder.Call.copy Q (word i) t).next c = (importLine Q i (c, t)).2.1 := by rw [Builder.Call.next, e]
    have new := (keeps_holds c _ may).2.2.2 Q _ t rfl
    obtain ⟨k1, k2⟩ := h.next may nofun
    rw [next] at new k1 k2
    rw [e] at new
    generalize (Builder.Call.copy Q (word i) ⟨vec [], vec []⟩).cost c₀ = z at *
    have := ih hL (n := n + z) (T := T + z) ⟨next ▸ .within _ h.built ok (by omega) (by omega) (by omega) (by omega), k1, by omega, k2⟩ new
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [add_assoc] at this
theorem keeping (h : Drafted d l n) : Keeping d l n d.program ∧ d.refused = false := by
  induction h with
  | new t U position n v a b =>
    have z : ∀ {α : Type}, (vec ([] : List α)).val = [] := Mirror.vec_val (Nat.zero_le _)
    refine ⟨⟨.call (.old (.named 0#usize position)) (.audit t U 0 v (by simp)) trivial (by simpa [Builder.Call.cost, Builder.Call.adds] using a) b,
      ⟨rfl, rfl, ⟨_, rfl, rfl⟩, rfl⟩, ?_, by rw [z]; exact .nil⟩, rfl⟩
    simp [Full.named, Full.settle, Full.later, Build.need, Builder.audit, Builder.onFirm, Builder.among, Build.new, z]
  | @take d l n m P r a _ hP yes h1 h2 ih =>
    unfold taking at yes ⊢
    dsimp only at yes ⊢
    split_ifs at yes ⊢ with c e
    obtain ⟨c1, c2, c3, -, -, c6, -⟩ := c
    have z : ∀ {α : Type}, (vec ([] : List α)).val = [] := Mirror.vec_val (Nat.zero_le _)
    obtain ⟨k, new⟩ := Keeping.lines ⟨hP, c6, c3⟩ d.program (audited P r a) (fun i m => ⟨List.mem_range.1 (List.mem_of_mem_filter m),
      by have := List.mem_takeWhile_imp (e.symm ▸ m :); exact of_decide_eq_true this⟩) (n := n + 3 * copying d.program P r a) (T := 0) (t := ⟨vec [], vec []⟩)
      { ih.1 with built := built_mono ih.1.built (by omega) (by omega), size := by have := ih.1.size; omega } ⟨by simp [z], by simp [z]⟩
      (by simp [z]) (by simp [z]) (zero_add _).le (by rw [← copying]; omega) (by rw [← copying]; omega)
    rw [← copying] at k
    rw [e]
    refine ⟨⟨built_mono k.built (by omega) h2, k.kind, by have := k.size; dsimp only; omega, ?_⟩, c1⟩
    rw [snoc, Mirror.vec_val (by simp; scalar_tac)]
    exact List.rel_append k.taken (.cons ⟨c3, new⟩ .nil)
/-- Copies read as their originals where no wire holds values modulo 2^n. -/
theorem alike (h : Copied Q c t) (e : Q.terms = c.plan.terms) (z : ∀ w < c.plan.nodes.val.length, ∀ k, (node c.plan w).ring ≠ .Z k) :
    Alike Q c.plan t := by
  have dg : deg c.plan = deg Q := by rw [deg, deg, e]
  refine ⟨dg, fun a m => ?_, fun a m => ?_⟩
  · obtain ⟨k1, k2, k3, k4, -⟩ := h.wires a m
    have := z _ k2.1
    refine ⟨k1, ⟨k2.1, k3, by rw [k4]⟩, ?_⟩
    unfold heldBits
    rw [← k3]
    split
    · exact absurd ‹_› (this _)
    · rfl
    · rfl
  · obtain ⟨k1, k2, k3⟩ := h.publics a m
    exact ⟨k1, k2, fun _ _ p => by rw [k3, dg]; exact p.imp_right fun c => ⟨⟨rfl, c.1.2⟩, c.2⟩⟩
theorem grown {P : Plan} (h : P ∈ (Builder.grow c).1) (hw : c.wide = none) (hP : FirmOk P) :
    (Builder.grow c).2.plan = P ∧ ∀ w < P.nodes.val.length, ∀ k, (node P w).ring ≠ .Z k := by
  unfold Builder.grow at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with r
  · cases h
  obtain rfl := Option.some.inj h
  refine ⟨rfl, fun w lt k e => ?_⟩
  have one := RingOk.bits (.inl (e ▸ (hP.nodes w lt).1))
  have m := node_eq lt ▸ List.getElem_mem lt
  have hw : (Full.place (Full.settle c)).wide = none := hw
  generalize Full.place (Full.settle c) = x at *
  have r : ¬ (Builder.widened x).refused = true := fun c => r (by simp [Builder.tested, Build.need, c])
  generalize node _ w = y at e m
  replace m : y ∈ (Builder.widened x).plan.nodes.val := m
  unfold Builder.widened at r m
  dsimp only at r m
  split_ifs at r m with none
  · exact (none _ m k).1 e
  · simp only [Build.need, Bool.or_eq_true, not_or, Bool.not_eq_true', decide_eq_false_iff_not, not_not, hw] at r
    have := (r.2.2.1 _ m k).1 e
    simp at this; omega
theorem alike_bent {P : Plan} {b b'} (hQ : Mirrored Q) (hP : Mirrored P) (h : Alike Q P t) : Alike (bent Q b) (bent P b') t :=
  ⟨by simpa using h.degree, by simpa only [IsWire, Mirror.bent_len, Mirror.bent_ring, Mirror.bent_count, Mirror.bent_held] using h.wires,
    fun a m => by
      obtain ⟨k1, k2, k3⟩ := h.publics a m
      obtain ⟨l1, e1⟩ := Mirror.bent_shownLow (b := b) hQ k1
      obtain ⟨l2, e2⟩ := Mirror.bent_shownLow (b := b') hP k2
      exact ⟨l1, l2, by simpa only [e1, e2, Mirror.bent_deg] using k3⟩⟩

end Audit
open Audit

theorem finished_holds : Finished := by
  refine fun W => ⟨fun P position n v a b => ?_, fun d l n h => ?_⟩
  · rw [(drafts_holds W).1 P position _ _ (Builder.starts_holds W _ _ v).2.2 ((laterCalls_holds W _).2.2.2.2.2.2.2.1 _ _
      ⟨0, .audit _ _ 0 v (by simp), trivial, by simp [Builder.Call.cost, Builder.Call.adds]; omega⟩)]
    exact (spec_ok _).2 ⟨.new _ _ _ _ v a b, rfl, rfl⟩
  obtain ⟨k, open'⟩ := keeping h
  refine ⟨fun P r a hP room => ⟨hP, by have := k.size; simp only [List.forall_mem_cons]; simp; omega⟩, fun ne room => ?_⟩
  have cost : (Builder.Call.tally 0#usize 0#usize).cost d.program = 2 ^ 19 := by simp [Builder.Call.cost, Builder.Call.adds]
  have m1 : May d.program (.tally 0#usize 0#usize) := ⟨n, k.built, trivial, by omega⟩
  have m2 : May (Builder.tally 0#usize 0#usize d.program).2 (.old .grow) :=
    ⟨_, .call (.tally 0#usize 0#usize) k.built trivial (by rw [cost]) (by omega), trivial, room⟩
  refine ⟨?_, fun P hP => ?_⟩
  · have := ((drafts_holds W).2 d).2
    rw [if_neg (by
      rw [open', or_iff_right (by simp)]
      exact fun e => ne (List.forall₂_nil_right_iff.1 (e ▸ k.taken)))] at this
    rw [this (Builder.tally 0#usize 0#usize d.program).1 (Builder.tally 0#usize 0#usize d.program).2 _ _ ((firmCalls_holds W _).2.2.2.2.1 _ _ m1)
      ((laterCalls_holds W _).2.2.2.2.2.2.2.2.2.2.2 m2)]
    cases (Builder.grow (Builder.tally 0#usize 0#usize d.program).2).1 <;> rfl
  · obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := k.next m1 nofun
    obtain ⟨⟨b1, b2, -, b4, -⟩, -⟩ := keeps_holds _ _ m2
    have firm := (grown_holds.1 _ m2 P hP).1
    obtain ⟨rfl, z⟩ := grown hP a4 firm
    exact ⟨firm, b4.2 a3, b1.trans a1, (congrArg _ b2).trans a2, a5.imp fun Q t a => alike (copied_next m2 a.2) (a.1.trans (b1.trans a1).symm) z⟩

end Refine.SeedEngineFirm.Proof
