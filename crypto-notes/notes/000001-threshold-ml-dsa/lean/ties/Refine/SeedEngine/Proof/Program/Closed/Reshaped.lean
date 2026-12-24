import Refine.SeedEngine.Proof.Program.AllPlain
/-! # Forms keep their shape until finish -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' : Program} {n : ℕ}

theorem Shaped.mono (h : Sound c n) (e : Extends c c') {f : Form} {s : Usize} (hn : formWires f ≠ [])
    (hf : ∀ w ∈ formWires f, w < c.plan.nodes.val.length) (a : Shaped { c with slot := s } f) : Shaped { c' with slot := s } f := by
  intro w hw
  have hs := h.small
  have hl := h.lengths.1
  have l0 : (formWires f)[0]! ∈ formWires f := by
    rw [getElem!_pos (formWires f) 0 (List.length_pos_iff.2 hn)]; exact List.getElem_mem _
  obtain ⟨-, b1, b2, -, -, b3, b4, -⟩ := e.node (hf w hw)
  obtain ⟨-, d1, d2, -, -, d3, -⟩ := e.node (hf _ l0)
  obtain ⟨a1, a2, a3, a4, a5⟩ := a w hw
  have v : (word w).val = w := word_val (by have := hf w hw; omega)
  refine ⟨(b1.trans a1).trans d1.symm, (b2.trans a2).trans d2.symm, ?_, (b3.trans a4).trans d3.symm, b4.trans a5⟩
  simp only [Here, wire, v, slotOf] at a3 ⊢
  rw [b1, b3]; exact a3
theorem Shaped.atHead {f : Form} (a : Shaped c f) (h : Sound c n) (hf : ∀ w ∈ formWires f, w < c.plan.nodes.val.length) :
    Shaped { c with slot := (head c f).slot } f := fun w hw => by
  obtain ⟨a1, a2, -, a4, a5⟩ := a w hw
  have hs := h.small
  have hl := h.lengths.1
  have v : (word w).val = w := word_val (by have := hf w hw; omega)
  exact ⟨a1, a2, .inr (by simp only [wire, v]; exact a4), a4, a5⟩

theorem Starred.mono (e : Extends c c') {f : Form} {s : Usize} (hn : formWires f ≠ []) (hf : ∀ w ∈ reads f, w < c.plan.nodes.val.length)
    (a : Starred { c with slot := s } f) : Starred { c' with slot := s } f := by
  obtain ⟨-, d1, d2, -⟩ := e.node (hf _ (mem_reads (get_mem (List.length_pos_iff.2 hn))))
  have r : (head { c' with slot := s } f).ring = (head { c with slot := s } f).ring := d1
  have k : (head { c' with slot := s } f).count = (head { c with slot := s } f).count := d2
  refine ⟨r ▸ a.1, fun x hx => ⟨?_, fun w hw => ?_⟩⟩
  · obtain ⟨p, y, z⟩ := (a.2 x hx).1
    rw [r, k]
    exact ⟨p, e.isWire y, z.imp (fun y => ⟨y.1, y.2.1, e.isWire y.2.2⟩) fun y => ⟨y.1, y.2.1, y.2.2.1, e.isWire y.2.2.2⟩⟩
  · obtain ⟨-, b1, -, -, -, b3, b4, -⟩ := e.node (hf w.val (mem_reads' (by
      simp only [starWires, Option.mem_def.1 hx, Option.toList, List.flatMap_singleton]; exact List.mem_map_of_mem (f := (·.val)) hw)))
    obtain ⟨a3, a5⟩ := (a.2 x hx).2 w hw
    refine ⟨?_, b4.trans a5⟩
    change (node c'.plan w.val).slot = slotOf { c with slot := s } (node c'.plan w.val).ring ∨ (node c'.plan w.val).slot = s
    rw [b1, b3]; exact a3
/-- Wires modulo P and the large prime lie in slot 0. -/
def First (c : Program) : Prop := ∀ x ∈ c.plan.nodes.val, x.ring = .P ∨ x.ring = .Large → x.slot.val = 0
theorem slot_p {r : Ring} (e : r = .P ∨ r = .Large) : (slotOf c r).val = 0 := by rcases e with rfl | rfl <;> simp
theorem First.masked (a : First c) (s y k) : First (masked s y k c).2 := by
  rw [First, masked_nodes]; exact all_snoc (all_snoc a slot_p) slot_p
theorem First.drawnAs (a : First c) (u y r k t s z) : First (drawnAs u y r k t s z c).2 := by rw [First, drawnAs_nodes]; exact all_snoc a slot_p
theorem First.second (a : First c) (w r z) : First (second w r z c).2 := by
  unfold Build.second; split
  exacts [all_snoc a slot_p, a]
theorem First.loop {r : Ring} (hr : ¬ (r = .P ∨ r = .Large)) (a : First c) (k u z j) : First (inSlotsAs c r k u z j).2 :=
  (mapM_inv (fun s => apartAs .Source r k (word s) (if 0 < s then some (word c.plan.regions.val.length) else none) u z) (List.range j)
    (fun _ _ d => First d) c a fun _ _ _ _ _ e => by rw [First, apartAs_nodes]; exact all_snoc e fun q => absurd q hr).1
theorem Built.first (h : Built c n) : First c := by
  induction h with
  | new t p m _ _ _ => simp [First, Build.new]
  | pack _ _ ih => exact ih
  | @call c n m x b hx h1 h2 a =>
    cases x <;> simp only [Call.next]
    case output w =>
      intro y hy
      rcases List.mem_or_eq_of_mem_set (mem_vec hy) with o | rfl
      exacts [a y o, (a _ (get_mem hx.1) :)]
    case paired k =>
      unfold paired; dsimp only
      split
      exacts [all_snoc a nofun, all_snoc (all_snoc a nofun) nofun]
    case input j r k t => exact First.masked (c := need c _) a _ _ _
    case keep f U t => simp only [keep, First, addLine_nodes]; exact First.masked (c := need c _) a _ _ _
    case sourceInAll k => exact a.loop (r := .K) nofun _ _ _ _
    case sourceUp k => exact (a.drawnAs _ _ _ _ _ _ _).second _ _ _
    case sourceDown k => exact (a.drawnAs _ _ _ _ _ _ _).second _ _ _
    case sourceSmall k => exact ((a.loop (r := zRing 17) nofun _ _ _ _).second _ _ _).second _ _ _
    case keepUnder f U t w =>
      simp only [keepUnder, First, addLine_nodes, addStep_nodes, newNode_eq, addNode_nodes, addShown_nodes]
      exact all_snoc (all_snoc a nofun) slot_p
    case «open» f U t => exact a
    all_goals first | exact all_snoc a slot_p | exact a
theorem Starred.atHead {f : Form} (a : Starred c f) (b : Shaped c f) (hn : Named c f) (h : Sound c n) (z : First c) :
    Starred { c with slot := (head c f).slot } f := by
  refine ⟨a.1, fun x hx => ⟨(a.2 x hx).1, fun w hw => ⟨?_, ((a.2 x hx).2 w hw).2⟩⟩⟩
  obtain ⟨p, y, q⟩ := (a.2 x hx).1
  have r : IsWire c.plan w.val (head c f).ring (wire c w).count.val := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [q.elim (fun q => ⟨q.2.2.1, q.2.2.2.1, rfl⟩) fun q => ⟨q.2.2.2.1, q.2.2.2.2.1, rfl⟩, ⟨y.1, y.2.1, rfl⟩]
  rcases q with ⟨⟨k, e⟩, -⟩ | ⟨e, -⟩
  · have o := ((a.2 x hx).2 w hw).1
    have o' := (b _ (head_mem hn)).2.2.1
    have v : (word (formWires f)[0]!).val = _ := word_val (by have := (hn.2 _ (mem_reads (head_mem hn))).1; have := h.lengths.1; have := h.small; omega)
    rw [Here, show (wire c w).ring = _ from r.2.1.trans e, slotOf_z, or_self] at o
    rw [Here, wire, v, show (node c.plan (formWires f)[0]!).ring = _ from e, slotOf_z, or_self] at o'
    exact .inr (o.trans o'.symm)
  · refine .inl ?_
    have e' : (node c.plan w.val).ring = .P ∨ (node c.plan w.val).ring = .Large := r.2.1 ▸ e
    exact UScalar.eq_of_val_eq ((z _ (get_mem r.1) e').trans (slot_p e').symm)

/-- The forms of all lines keep their shape in the slot of their line. -/
theorem Built.reshaped (h : Built c n) (ok : c.refused = false) : ∀ L ∈ c.plan.lines.val,
    Shaped { c with slot := L.slot.getD 0#usize } L.form ∧ Starred { c with slot := L.slot.getD 0#usize } L.form := by
  induction h with
  | new t p m => intro L hL; rw [show (Build.new t p).plan.lines.val = [] from vec_nil] at hL; cases hL
  | pack _ _ ih => exact ih ok
  | @call c n m x h hx h1 h2 ih =>
    have may : May c x := ⟨n, h, hx, by omega⟩
    have e := may.extends
    have hs := h.sound
    have up {L : Line} (a : formWires L.form ≠ []) (b : ∀ w ∈ reads L.form, w < c.plan.nodes.val.length)
        (d : Shaped { c with slot := L.slot.getD 0#usize } L.form ∧ Starred { c with slot := L.slot.getD 0#usize } L.form) :
        Shaped { x.next c with slot := L.slot.getD 0#usize } L.form ∧ Starred { x.next c with slot := L.slot.getD 0#usize } L.form :=
      ⟨d.1.mono hs e a fun w hw => b w (mem_reads hw), d.2.mono e a b⟩
    have old (L) (hL : L ∈ c.plan.lines.val) := up (hs.lines L hL).2.2.2.1 (hs.lines L hL).2.2.2.2.1 (ih (e.refused ok) L hL)
    have new {f kind U t} (hn : Named c f) (y : Sendable c kind f U t) :
        Shaped { c with slot := (head c f).slot } f ∧ Starred { c with slot := (head c f).slot } f :=
      ⟨y.1.atHead hs fun w hw => (hn.2 w (mem_reads hw)).1, y.2.2.2.atHead y.1 hn hs h.first⟩
    have snoc' {L L' : Line} (hL : L ∈ c.plan.lines.val ++ [L']) (hn : Named c L'.form)
        (a : Shaped { c with slot := L'.slot.getD 0#usize } L'.form ∧ Starred { c with slot := L'.slot.getD 0#usize } L'.form) :
        Shaped { x.next c with slot := L.slot.getD 0#usize } L.form ∧ Starred { x.next c with slot := L.slot.getD 0#usize } L.form := by
      rcases List.mem_append.1 hL with hL | hL
      · exact old L hL
      · obtain rfl := List.mem_singleton.1 hL
        exact up hn.1 (fun w hw => (hn.2 w hw).1) a
    intro L hL
    cases x
    case keep f U r => exact snoc' (mem_vec hL) hx (new hx ((keep_effect may).2.2.1 ok).2.1)
    case «open» f U r => exact snoc' (mem_vec hL) hx (new hx ((open_effect may).2.2.1 ok).2.1)
    case claim f => have y := (claim_effect may).1 ok; exact snoc' (mem_vec hL) hx ⟨y.2.1, y.2.2.2.2⟩
    case keepUnder f U r w =>
      simp only [Call.next, (keepUnder_facts hs f U r w).2.2.2.2.1] at hL
      exact snoc' hL hx.1 (new hx.1 ((keepUnder_effect may).2.2.2.2.1 ok).2.1.1)
    case paired k =>
      refine old L ?_
      simp only [Call.next, paired] at hL
      split at hL <;> exact hL
    case sourceInAll k =>
      obtain ⟨N, R, b, e⟩ := inSlots_frame c k c.plan.terms.slots.val
      refine old L ?_
      simp only [Call.next, sourceInAll_eq, e] at hL
      exact hL
    case sourceUp k => obtain ⟨N, R, b, q⟩ := twofold_frame c k (.inl rfl); exact old L (by simp only [Call.next, q] at hL; exact hL)
    case sourceDown k => obtain ⟨N, R, b, q⟩ := twofold_frame c k (.inr (.inl rfl)); exact old L (by simp only [Call.next, q] at hL; exact hL)
    case sourceSmall k => obtain ⟨N, R, b, q⟩ := twofold_frame c k (.inr (.inr rfl)); exact old L (by simp only [Call.next, q] at hL; exact hL)
    all_goals exact old L hL

end Refine.SeedEngine.Batch.Build
