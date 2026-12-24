import Refine.SeedEngine.Laws
/-! # Kept and open places of the builder -/
noncomputable section
namespace Refine.SeedEngine.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Batch Refine.Frazil.Chained
open seed_engine.program hiding Ring Unit

/-- The record is true of each row with no star, dot or part: its form is its wire plus its public vector. -/
def Rows (x u : ℕ → ℕ → Bit) (lines : alloc.vec.Vec Line) : Prop := ∀ L ∈ lines.val, L.form.star = none → L.dot = none → L.parts.val = [] → ∀ l,
  (L.form.products.val.map fun a => x a.1.val l * x a.2.val l).sum + L.form.linear.elim 0 (x ·.val l) =
    L.wire.elim 0 (x ·.val l) + L.public.elim 0 (u ·.val l)
/-- The record is true of the gates and rows of a program. -/
def TrueOf (x u : ℕ → ℕ → Bit) (c : Program) : Prop := Gated x u c.plan ∧ Rows x u c.plan.lines
def ops (v : alloc.vec.Vec Node) : List Op := v.val.map (·.op)
/-- The lists o of operations and n public vectors extend those of c, by drawn and shown wires alone. -/
def Extend (c : Program) (o : List Op) (n : ℕ) : Prop :=
  (∃ t, o = ops c.plan.nodes ++ t ∧ ∀ op ∈ t, (∃ r i, op = .Drawn r i) ∨ op = .Shown) ∧ c.plan.publics.val.length ≤ n
/-- The call has kept the gates and rows of c, and has added one row with this form and with a new wire or public vector. -/
def Lines (c : Program) (f : Form) (w : Option Wire) (p : Option Public) (d : Program) : Prop :=
  Extend c (ops d.plan.nodes) d.plan.publics.val.length ∧ (∀ a ∈ w, c.plan.nodes.val.length ≤ a.val ∧ a.val < d.plan.nodes.val.length) ∧
  (∀ a ∈ p, c.plan.publics.val.length ≤ a.val ∧ a.val < d.plan.publics.val.length) ∧
  ∃ L, d.plan.lines.val = c.plan.lines.val ++ [L] ∧ L.form = f ∧ L.wire = w ∧ L.public = p ∧ L.dot = none ∧ L.parts.val = []
/-- keep and open on a form with no star add their row, if they return. -/
def Places : Prop := ∀ c f panel after, f.star = none →
  (∀ r, Program.keep c f panel after = ok r → Lines c f (some r.1) none r.2) ∧ ∀ r, Program.open c f panel after = ok r → Lines c f none (some r.1) r.2
/-- The wires that a form reads, with no star. -/
def wires (f : Form) : List ℕ := (f.products.val.flatMap fun a => [a.1.val, a.2.val]) ++ f.linear.toList.map (·.val)
/-- Gates and rows name wires and public vectors that are there. -/
def Closed (c : Program) : Prop := let N := c.plan.nodes.val.length; let P := c.plan.publics.val.length
  (∀ op ∈ ops c.plan.nodes, (∀ a ∈ operands op, a < N) ∧ ∀ p ∈ coefficients op, p < P) ∧
  ∀ L ∈ c.plan.lines.val, (∀ a ∈ wires L.form, a < N) ∧ (∀ a ∈ L.wire, a.val < N) ∧ ∀ p ∈ L.public, p.val < P
/-- A record that is true of c goes on to one that is true after a gate, keep or open on names that are there. -/
def Onward : Prop := ∀ c x u, Closed c → TrueOf x u c → let N := c.plan.nodes.val.length; let P := c.plan.publics.val.length
  let On (d : Program) := Closed d ∧ ∃ x' u', TrueOf x' u' d ∧ (∀ w < N, x' w = x w) ∧ ∀ p < P, u' p = u p
  (∀ op r, Adds c op r → (∀ a ∈ operands op, a < N) → (∀ p ∈ coefficients op, p < P) → On r.2) ∧
  ∀ f d, f.star = none → (∀ a ∈ wires f, a < N) → ∀ a, Lines c f (some a) none d ∨ Lines c f none (some a) d → On d

variable {x u : ℕ → ℕ → Bit} {c d : Program}
theorem gated_iff {P : Plan} : Gated x u P ↔ ∀ w, ∀ op ∈ (ops P.nodes)[w]?, ∀ l, ∀ v ∈ gate x u l op, x w l = v := by
  simp [Gated, ops]
theorem Lines.true {f w p} (h : Lines c f w p d) (s : f.star = none) (g : TrueOf x u d) :
    TrueOf x u c ∧ ∀ l, (f.products.val.map fun a => x a.1.val l * x a.2.val l).sum + f.linear.elim 0 (x ·.val l) =
      w.elim 0 (x ·.val l) + p.elim 0 (u ·.val l) := by
  obtain ⟨⟨⟨t, a, -⟩, -⟩, -, -, L, e, rfl, rfl, rfl, b⟩ := h
  refine ⟨⟨gated_iff.2 fun w n hn => gated_iff.1 g.1 w n ?_, fun M m => g.2 M (by simp [e, m])⟩, g.2 L (by simp [e]) s b.1 b.2⟩
  rwa [a, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]
theorem value_congr {y : ℕ → ℕ → Bit} {f : Form} {l} (h : ∀ w ∈ wires f, y w = x w) :
    (f.products.val.map fun a => y a.1.val l * y a.2.val l).sum + f.linear.elim 0 (y ·.val l) =
      (f.products.val.map fun a => x a.1.val l * x a.2.val l).sum + f.linear.elim 0 (x ·.val l) := by
  simp only [wires, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at h
  rw [List.map_congr_left fun a m => by rw [h _ (.inl ⟨a, m, by simp⟩), h a.2.val (.inl ⟨a, m, by simp⟩)]]
  cases q : f.linear with | none => rfl | some w => simp [h _ (.inr ⟨w, q, rfl⟩)]
theorem Adds.true {op r} (h : Adds c op r) (g : TrueOf x u r.2) : TrueOf x u c ∧ ∀ l, ∀ v ∈ gate x u l op, x r.1.val l = v :=
  let ⟨a, b, e⟩ := h.gated g.1; ⟨⟨a, b ▸ g.2⟩, e⟩
/-- A call of a builder that wraps a call of its program. -/
theorem wraps {α β : Type} {m : Result (α × Program)} {f : Program → β} {r} (e : (do let (w, p) ← m; ok (w, f p)) = ok r) :
    ∃ p, m = ok (r.1, p) ∧ r.2 = f p :=
  If.out (P := fun r : α × β => ∃ p, m = ok (r.1, p) ∧ r.2 = f p) (If.bind fun a e => If.done ⟨a.2, e, rfl⟩) e

/-- Gates are kept, and rows are the same. -/
def Grows (c : Program) (nodes : alloc.vec.Vec Node) (publics : alloc.vec.Vec Shown) (lines : alloc.vec.Vec Line) : Prop :=
  Extend c (ops nodes) publics.val.length ∧ lines = c.plan.lines
abbrev G (c d : Program) : Prop := Grows c d.plan.nodes d.plan.publics d.plan.lines
theorem G.refl : G c c := ⟨⟨⟨[], by simp, by simp⟩, le_rfl⟩, rfl⟩
theorem Grows.le {v p l} (g : Grows c v p l) : c.plan.nodes.val.length ≤ v.val.length := by
  obtain ⟨⟨⟨t, a, -⟩, -⟩, -⟩ := g
  simpa [ops] using (congrArg List.length a).ge.trans' (by simp [ops])
theorem G.trans {e} (g : G c d) (h : G d e) : G c e := by
  obtain ⟨⟨⟨t, a, b⟩, p⟩, l⟩ := g
  obtain ⟨⟨⟨t', a', b'⟩, p'⟩, l'⟩ := h
  exact ⟨⟨⟨t ++ t', by rw [a', a, List.append_assoc], fun o m => (List.mem_append.1 m).elim (b o) (b' o)⟩, p.trans p'⟩, l'.trans l⟩
theorem same {m : Result Program} (a : If m fun e => e.plan = d.plan) (g : G c d) : If m (G c) := a.mono fun _ e => by unfold G; rwa [e]
theorem node_g (g : G c d) (ring count ready known) {op} (h : (∃ r i, op = .Drawn r i) ∨ op = .Shown) : If (Program.node d ring count ready known op)
    fun r => G c r.2 ∧ r.1.val = d.plan.nodes.val.length ∧ r.2.plan.nodes.val.length = r.1.val + 1 :=
  (node_if rfl ..).mono fun _ ⟨e, n, v, o, a, b⟩ => ⟨g.trans (by
    unfold G; rw [b]; exact ⟨⟨⟨[op], by simp [ops, a, o], by simpa using h⟩, le_rfl⟩, rfl⟩), e, by simp [b, a, e]⟩
theorem slot_if (v) (w : Usize) : If (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Node) v w)
    fun r => ∀ s, ops (r.2 { r.1 with slot := s }) = ops v := by
  refine If.intro fun r e s => ?_
  have hw : w.val < v.val.length := by
    by_contra h
    simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, List.getElem?_eq_none (not_lt.1 h)] at e
  obtain ⟨a, b⟩ := (If.of (alloc.vec.Vec.index_mut_usize_spec v w hw)).out (by simpa using e)
  rw [b, a]
  refine List.ext_getElem (by simp [ops]) fun i _ _ => ?_
  simp only [ops, List.getElem_map, alloc.vec.Vec.set_val_eq, List.getElem_set]
  split
  · subst i; rfl
  · rfl
theorem push_if {α} (v : alloc.vec.Vec α) (a) : If (alloc.vec.Vec.push v a) fun w => w.val = v.val ++ [a] := If.intro fun w e => by
  unfold alloc.vec.Vec.push at e
  simp only at e
  split at e
  · rw [← ok_eq e]; simp
  · simp at e
theorem needs {α b} {k : Program → Result α} {Q} (g : G c d) (h : ∀ e, G c e → If (k e) Q) : If (Program.need d b >>= k) Q :=
  (same (need_if _) g).next h

theorem shape_g (g : G c d) (f : Form) (s : f.star = none) : If (Program.shape d f) fun r => G c r.2 := by
  unfold Program.shape
  rw [s]
  iterate 3 refine If.skip fun _ => ?_
  split
  · exact If.done g
  iterate 6 first | refine needs ‹_› fun _ _ => ?_ | refine If.skip fun _ => ?_
  refine If.first (If.next (P := fun y => G c y.1) ?_ fun ⟨_, _⟩ h => If.done h)
  refine If.loop _ (fun y => G c y.2.1) _ (fun ⟨_, _, _⟩ h => If.skip fun ⟨o, _⟩ => ?_) _ (by assumption)
  cases o
  · exact If.done h
  · repeat first | refine needs ‹_› fun _ _ => ?_ | refine (same (here_if _) ‹_›).next fun _ _ => ?_ | exact If.done ‹_› | refine If.skip fun _ => ?_
theorem panel_g (g : G c d) (p b) : If (Program.panel d p b) (G c) := by
  unfold Program.panel
  repeat first | exact same (need_if _) ‹_› | refine If.skip fun _ => ?_ | split
theorem step_g (g : G c d) (r k ring n s) : If (Program.step d r k ring n s) fun r => G c r.2 := by
  unfold Program.step
  iterate 3 first | refine needs ‹_› fun _ _ => ?_ | refine If.skip fun _ => ?_
  refine If.next (P := G c) (by unfold sealed.Program.enrol; repeat first | exact If.done ‹_› | refine If.skip fun _ => ?_ | split) fun _ _ => ?_
  repeat first | exact If.done ‹_› | refine If.skip fun _ => ?_
theorem shown_g (g : G c d) (ring n r b) : If (Program.shown d ring n r b) 
    fun r => G c r.2 ∧ r.1.val = d.plan.publics.val.length ∧ r.2.plan.publics.val.length = r.1.val + 1 :=
  (push_if ..).next fun v hv => If.bind fun i hi => If.done <| by
    have h := UScalar.sub_equiv (alloc.vec.Vec.len v) 1#usize
    rw [hi] at h
    obtain ⟨-, h, -⟩ : _ ∧ _ ∧ _ := h
    have : v.val.length = d.plan.publics.val.length + 1 := by simp [hv]
    exact ⟨⟨⟨g.1.1, g.1.2.trans (by simp [hv])⟩, g.2⟩, by simp only at h ⊢; scalar_tac, by simp only at h ⊢; scalar_tac⟩
theorem send_g (g : G c d) (a f) : If (Program.send d a f) fun r => G c r.2 := by
  unfold Program.send
  repeat first | refine needs ‹_› fun _ _ => ?_ | exact If.done ‹_› | refine If.skip fun _ => ?_ | refine If.pair fun _ _ _ => ?_ | dsimp only | split
theorem drawn_g (g : G c d) (s ring n also) : If (Program.drawn_in d s .All ring n also) fun r => G c r.2 := by
  unfold Program.drawn_in
  iterate 2 refine If.skip fun _ => ?_
  refine If.next (P := fun y => G c y.2) ?_ fun ⟨⟨_, _⟩, _⟩ h => If.next (P := G c) ?_ fun _ h => If.done h
  · unfold Program.drawn_as
    dsimp only
    iterate 6 first | refine needs ‹_› fun _ _ => ?_ | refine If.skip fun _ => ?_
    refine If.next (P := fun y => G c y.2) (If.skip fun _ => If.done (by assumption)) fun ⟨_, _⟩ h => If.skip fun _ => If.skip fun _ => ?_
    split
    · iterate 5 refine If.skip fun _ => ?_
      refine If.next (P := fun y => G c y.1) ?_ fun ⟨_, _⟩ h => If.done h
      refine If.loop _ (fun y => G c y.2.1) _ (fun ⟨_, _, _⟩ h => If.skip fun ⟨o, _⟩ => ?_) _ h
      cases o
      · exact If.done h
      · repeat first | (refine (node_g ‹_› _ _ _ _ (.inl ⟨_, _, rfl⟩)).next ?_; rintro ⟨_, _⟩ ⟨_, -⟩) | exact If.done ‹_› | refine If.skip fun _ => ?_ | refine If.pair fun _ _ _ => ?_ | dsimp only
    · iterate 3 refine If.skip fun _ => ?_
      refine If.next (P := fun y => G c y.1) ?_ fun ⟨_, _⟩ h => If.done h
      refine If.loop _ (fun y => G c y.2.1) _ (fun ⟨_, _, _⟩ h => If.skip fun ⟨o, _⟩ => ?_) _ h
      cases o
      · exact If.done h
      · repeat first | (refine (node_g ‹_› _ _ _ _ (.inl ⟨_, _, rfl⟩)).next ?_; rintro ⟨_, _⟩ ⟨_, -⟩) | exact If.done ‹_› | refine If.skip fun _ => ?_ | refine If.pair fun _ _ _ => ?_ | dsimp only
  · refine If.loop _ (G c ·.2) _ (fun ⟨_, _⟩ h => If.skip fun ⟨o, _⟩ => ?_) _ h
    cases o
    · exact If.done h
    · iterate 3 refine If.skip fun _ => ?_
      exact (slot_if ..).next fun ⟨_, _⟩ k => If.done ⟨(k _).symm ▸ h.1, h.2⟩
theorem masked_g (g : G c d) (a known also) : If (Program.masked_in d a .All known also)
    fun r => G c r.2 ∧ ∀ w ∈ r.1.val, c.plan.nodes.val.length ≤ w.val ∧ w.val < (ops r.2.plan.nodes).length := by
  unfold Program.masked_in
  iterate 3 refine If.skip fun _ => ?_
  refine (drawn_g g ..).next fun ⟨_, _⟩ h => If.skip fun _ => If.skip fun ⟨_, _⟩ => ?_
  dsimp only
  refine (shown_g (c := c) (by exact h) ..).next fun ⟨_, _⟩ ⟨h, _⟩ => If.skip fun ⟨_, _⟩ => ?_
  let I v p l (out : alloc.vec.Vec Wire) := Grows c v p l ∧ ∀ w ∈ out.val, c.plan.nodes.val.length ≤ w.val ∧ w.val < (ops v).length
  refine If.next (P := fun ⟨_, _, v, _, p, l, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, out⟩ => I v p l out) ?_
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ h => If.skip fun _ => If.skip fun ⟨_, _⟩ => If.done h
  refine If.loop _ (fun ⟨_, _, _, v, _, p, l, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, out⟩ => I v p l out) _
    (fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ h => If.skip fun ⟨o, _⟩ => ?_) _ ⟨h, by simp⟩
  cases o
  · exact If.done h
  refine (node_g (c := c) (by exact h.1) _ _ _ _ (.inr rfl)).next fun ⟨w, e⟩ ⟨h', e₁, e₂⟩ => (push_if ..).next fun out ho => If.skip fun _ =>
    If.skip fun _ => If.skip fun _ => (slot_if ..).next fun ⟨n, back⟩ k => ?_
  have done s : I (back { n with slot := s }) e.plan.publics e.plan.lines out := by
    refine ⟨⟨(k s).symm ▸ h'.1, h'.2⟩, fun y hy => ?_⟩
    have := h.1.le
    rw [show ops (back _) = _ from k s]
    rcases List.mem_append.1 (ho ▸ hy) with m | m
    · have := h.2 y m; simp only [ops, List.length_map] at *; omega
    · obtain rfl := List.mem_singleton.1 m; simp only [ops, List.length_map] at *; omega
  dsimp only
  split
  · exact If.skip fun ⟨_, _⟩ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.done (done _)
  · exact If.done (done _)

theorem places : Places := fun c f panel after s => by
  refine ⟨fun _ => If.out (P := fun r : Wire × Program => Lines c f (some r.1) none r.2) ?_,
    fun _ => If.out (P := fun r : Public × Program => Lines c f none (some r.1) r.2) ?_⟩
  · refine If.next (P := fun y => ∀ w, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Wire) y.1 0#usize = ok w → Lines c f (some w) none y.2) ?_
      fun ⟨_, _⟩ h => If.bind fun w e => If.done (h w e)
    refine (shape_g G.refl f s).next fun ⟨⟨_, _, _⟩, _⟩ h => If.skip fun _ => (panel_g h ..).next fun _ h => ?_
    iterate 5 refine If.skip fun _ => ?_
    refine needs h fun _ h => If.skip fun _ => If.skip fun _ => (step_g h ..).next fun ⟨_, _⟩ h => (masked_g h ..).next fun ⟨out, _⟩ ⟨h, o⟩ =>
      (send_g G.refl ..).next fun ⟨_, _⟩ h' => If.bind fun w e => If.first ((push_if ..).next fun _ k => If.done fun w' e' => ?_)
    have m : w ∈ out.val := by
      rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at e
      split at e
      · simp at e
      · exact ok_eq e ▸ List.mem_of_getElem? ‹_›
    exact ok_eq (e.symm.trans e') ▸ ⟨(h.trans h').1, fun _ q => Option.some.inj q ▸ ⟨(o w m).1, (by simpa [ops] using (o w m).2 : _ < _).trans_le h'.le⟩,
      nofun, _, (h.trans h').2 ▸ k, rfl, rfl, rfl, rfl, rfl⟩
  · refine If.skip fun _ => If.next (P := fun y => Lines c f none (some y.1.2) y.2) ?_ fun ⟨⟨_, _⟩, _⟩ h => If.done h
    refine (shape_g G.refl f s).next fun ⟨⟨_, _, _⟩, _⟩ h => If.skip fun _ => (panel_g h ..).next fun _ h => If.skip fun _ => If.skip fun _ =>
      (step_g h ..).next fun ⟨_, _⟩ h₀ => (shown_g h₀ ..).next fun ⟨_, e⟩ ⟨h, e₁, e₂⟩ => If.skip fun ⟨_, _⟩ =>
      (send_g (c := e) (by exact G.refl (c := e)) ..).next fun ⟨_, _⟩ h' => If.first ((push_if ..).next fun _ k => If.done ?_)
    exact ⟨(h.trans h').1, nofun, fun _ q => Option.some.inj q ▸ ⟨h₀.1.2.trans e₁.ge, (Nat.lt_of_succ_le e₂.ge).trans_le h'.1.2⟩,
      _, (h.trans h').2 ▸ k, rfl, rfl, rfl, rfl, rfl⟩

/-- Records that agree on the names of c are true of c together. -/
theorem TrueOf.congr {x' u'} (k : Closed c) (g : TrueOf x u c) (hx : ∀ w < c.plan.nodes.val.length, x' w = x w)
    (hu : ∀ p < c.plan.publics.val.length, u' p = u p) : TrueOf x' u' c := by
  refine ⟨gated_iff.2 fun w op m l v hv => ?_, fun L m s d p l => ?_⟩
  · have a := k.1 op (List.mem_of_getElem? m)
    rw [hx w (by simpa [ops] using (List.getElem?_eq_some_iff.1 m).1)]
    exact gated_iff.1 g.1 w op m l v (gate_congr (fun y b => hx y (a.1 y b)) (fun p b => hu p (a.2 p b)) ▸ hv)
  · obtain ⟨a, b, e⟩ := k.2 L m
    rw [value_congr fun w m => hx w (a w m), g.2 L m s d p l]
    congr 1
    · cases q : L.wire with | none => rfl | some w => exact congrFun (hx _ (b w q)).symm l
    · cases q : L.public with | none => rfl | some w => exact congrFun (hu _ (e w q)).symm l

theorem onward : Onward := fun c x u k g => by
  refine ⟨fun op r ⟨e, n, v, o, a, b⟩ h₁ h₂ => ?_, fun f d s hf a h => ?_⟩
  · have len : r.2.plan.nodes.val.length = c.plan.nodes.val.length + 1 := by simp [b, a]
    have eo : ops r.2.plan.nodes = ops c.plan.nodes ++ [op] := by simp [b, ops, a, o]
    let x' := Function.update x r.1.val fun l => (gate x u l op).getD 0
    have hx w (h : w < c.plan.nodes.val.length) : x' w = x w := Function.update_of_ne (by omega) ..
    have g' := g.congr k hx fun _ _ => rfl
    refine ⟨⟨fun y m => ?_, fun L m => ?_⟩, x', u, ⟨gated_iff.2 fun w y m => ?_, by rw [b]; exact g'.2⟩, hx, fun _ _ => rfl⟩
    · rw [len, show r.2.plan.publics = c.plan.publics by rw [b]]
      rcases List.mem_append.1 (eo ▸ m) with m | m
      · exact ⟨fun a q => ((k.1 y m).1 a q).trans (Nat.lt_succ_self _), (k.1 y m).2⟩
      · exact List.mem_singleton.1 m ▸ ⟨fun a q => (h₁ a q).trans (Nat.lt_succ_self _), h₂⟩
    · rw [len, show r.2.plan.publics = c.plan.publics by rw [b]]
      have := k.2 L (by rwa [b] at m)
      exact ⟨fun a q => (this.1 a q).trans (Nat.lt_succ_self _), fun a q => (this.2.1 a q).trans (Nat.lt_succ_self _), this.2.2⟩
    · rw [eo, Option.mem_def, List.getElem?_append] at m
      split at m
      · exact gated_iff.1 g'.1 w y m
      obtain ⟨q, rfl⟩ := List.getElem?_eq_some_iff.1 m
      obtain rfl : w = r.1.val := by
        have : (ops c.plan.nodes).length = r.1.val := by simp [ops, e]
        have : [op].length = 1 := rfl
        omega
      intro l z hz
      rw [List.getElem_singleton, gate_congr (fun a q => hx a (h₁ a q)) fun _ _ => rfl] at hz
      simp [x', Option.mem_def.1 hz]
  · let y l := (f.products.val.map fun a => x a.1.val l * x a.2.val l).sum + f.linear.elim 0 (x ·.val l)
    suffices ∀ w p x' u', Lines c f w p d → (∀ w < c.plan.nodes.val.length, x' w = x w) → (∀ p < c.plan.publics.val.length, u' p = u p) →
        (∀ l, y l = w.elim 0 (x' ·.val l) + p.elim 0 (u' ·.val l)) → Closed d ∧ TrueOf x' u' d by
      rcases h with h | h
      · have hx w (q : w < c.plan.nodes.val.length) : Function.update x a.val y w = x w := Function.update_of_ne (by have := h.2.1 a rfl; omega) ..
        exact (this _ _ _ u h hx (fun _ _ => rfl) (by simp)).imp_right fun t => ⟨_, _, t, hx, fun _ _ => rfl⟩
      · have hu p (q : p < c.plan.publics.val.length) : Function.update u a.val y p = u p := Function.update_of_ne (by have := h.2.2.1 a rfl; omega) ..
        exact (this _ _ x _ h (fun _ _ => rfl) hu (by simp)).imp_right fun t => ⟨_, _, t, fun _ _ => rfl, hu⟩
    rintro w p x' u' ⟨⟨⟨t, eo, new⟩, pub⟩, hw, hp, L, el, rfl, rfl, rfl, -⟩ hx hu row
    have len : c.plan.nodes.val.length ≤ d.plan.nodes.val.length := by simpa [ops] using (congrArg List.length eo).ge.trans' (by simp [ops])
    have g' := g.congr k hx hu
    refine ⟨⟨fun o m => ?_, fun M m => ?_⟩, gated_iff.2 fun w o m => ?_, fun M m => ?_⟩
    · rcases List.mem_append.1 (eo ▸ m) with m | m
      · exact ⟨fun a q => ((k.1 o m).1 a q).trans_le len, fun a q => ((k.1 o m).2 a q).trans_le pub⟩
      · rcases new o m with ⟨_, _, rfl⟩ | rfl <;> simp [operands, coefficients]
    · rcases List.mem_append.1 (el ▸ m) with m | m
      · exact ⟨fun a q => ((k.2 M m).1 a q).trans_le len, fun a q => ((k.2 M m).2.1 a q).trans_le len, fun a q => ((k.2 M m).2.2 a q).trans_le pub⟩
      · exact List.mem_singleton.1 m ▸ ⟨fun a q => (hf a q).trans_le len, fun a q => (hw a q).2, fun a q => (hp a q).2⟩
    · rw [eo, Option.mem_def, List.getElem?_append] at m
      split at m
      · exact gated_iff.1 g'.1 w o m
      · rcases new o (List.mem_of_getElem? m) with ⟨_, _, rfl⟩ | rfl <;> simp [gate]
    · rcases List.mem_append.1 (el ▸ m) with m | m
      · exact g'.2 M m
      · exact List.mem_singleton.1 m ▸ fun _ _ _ l => (value_congr fun w m => hx w (hf w m)).trans (row l)

end Refine.SeedEngine.Laws
