import Refine.StatelessKeygen.Proof.Coord.Frames
/-! # The invariant along a public call, from its first state -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP

abbrev Certs := keygen.seeds.Certificate → Prop
/-- The state c has the shape, its waiting certificates lie in S, and nothing was signed again since o. -/
structure Goes (S : Certs) (B : ℕ) (o c : Coordinator) : Prop where
  shape : Shape B c
  within : Within S c
  once : Once S o c

variable {S : Certs} {B B' : ℕ} {o c c' : Coordinator}
theorem Goes.mono (h : Goes S B o c) (hB : B ≤ B') : Goes S B' o c := ⟨h.shape.mono hB, h.within, h.once⟩
theorem Goes.next (h : Goes S B o c) (g : Shape B' c' ∧ Once S c c') : Goes S B' o c' :=
  ⟨g.1, g.2.1.1 h.within, h.once.trans g.2⟩
theorem Goes.of (h : Goes S B o c) (s : Shape B' c') (r : c'.replies = c.replies := by rfl)
    (x : c'.chosen.certificate = c.chosen.certificate := by rfl) (b : c'.chosen.bound = c.chosen.bound := by rfl)
    (l : c'.chosen.list = c.chosen.list := by rfl) (n : c'.named = c.named := by rfl)
    (i : c'.ids = c.ids := by rfl) (p : (c'.pi, c'.key, c'.stamps) = (c.pi, c.key, c.stamps) := by rfl) : Goes S B' o c' :=
  h.next ⟨s, Once.of_eq r x b l n i p⟩
theorem Goes.start (h : Shape B c) : Goes (ShownTo c) B c c := ⟨h, fun _ x => x, Once.refl _ _⟩

theorem _root_.Refine.StatelessKeygen.Leaves.same (x : c'.chosen = c.chosen := by rfl) (n : c'.named = c.named := by rfl)
    (r : c'.replies = c.replies := by rfl) (s : c'.sent = c.sent := by rfl) (i : c'.ids = c.ids := by rfl)
    (p : c'.pi = c.pi := by rfl) (a : c'.asked = c.asked := by rfl) (k : (c'.key, c'.stamps) = (c.key, c.stamps) := by rfl) : Leaves c c' :=
  ⟨x, n, r, s, i, p, k, .inl a⟩
theorem _root_.Refine.StatelessKeygen.Leaves.clear (a : c'.asked = Array.repeat 4#usize none) (x : c'.chosen = c.chosen := by rfl)
    (n : c'.named = c.named := by rfl) (r : c'.replies = c.replies := by rfl) (s : c'.sent = c.sent := by rfl)
    (i : c'.ids = c.ids := by rfl) (p : c'.pi = c.pi := by rfl) (k : (c'.key, c'.stamps) = (c.key, c.stamps) := by rfl) : Leaves c c' :=
  ⟨x, n, r, s, i, p, k, .inr fun y hy => by rw [a, Array.repeat_val] at hy; exact List.eq_of_mem_replicate hy⟩
theorem _root_.Refine.StatelessKeygen.Leaves.trans (h : Leaves o c) (g : Leaves c c') : Leaves o c' :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.1.trans h.2.2.2.1, g.2.2.2.2.1.trans h.2.2.2.2.1,
    g.2.2.2.2.2.1.trans h.2.2.2.2.2.1, g.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.1,
    g.2.2.2.2.2.2.2.elim (fun e => e ▸ h.2.2.2.2.2.2.2) .inr⟩

theorem all_set {α : Type} {n : Usize} {a : Std.Array α n} {P : α → Prop} (h : ∀ x ∈ a.val, P x) {v : α} (hv : P v) (i : Usize) :
    ∀ x ∈ (a.set i v).val, P x := fun x hx => by
  rw [Array.set_val_eq] at hx
  exact (List.mem_or_eq_of_mem_set hx).elim (h x) (· ▸ hv)
theorem all_repeat {α : Type} {n : Usize} {P : α → Prop} {v : α} (hv : P v) : ∀ x ∈ (Array.repeat n v).val, P x := fun x hx => by
  rw [Array.repeat_val] at hx
  exact List.eq_of_mem_replicate hx ▸ hv
theorem set_same {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (h : i.val < a.val.length) : a.set i a.val[i.val] = a := by
  ext1; simp

/-- Taking the reply of party j out of the state. -/
theorem Goes.taken (h : Goes S B o c) (j : Usize) (hj : j.val < c.replies.val.length) :
    Goes S B o { c with replies := c.replies.set j none } ∧ WithinReply S c.replies.val[j.val] ∧
      ∀ r ∈ c.replies.val[j.val], GoodReply r := by
  have m := List.getElem_mem hj
  refine ⟨h.next ⟨{ h.shape with replies := all_set h.shape.replies (by simp) j }, ⟨fun w x ⟨L, y, z, hx⟩ => w x ⟨L, y, z, ?_⟩,
    .of_eq rfl⟩, id, fun _ hx => .inl hx⟩, fun L x y z e => h.within x ⟨L, y, z, e ▸ m⟩, h.shape.replies _ m⟩
  simp only [Array.set_val_eq] at hx
  exact (List.mem_or_eq_of_mem_set hx).resolve_right nofun

/-- A loop over the four parties on the state, in which a turn raises the bound by at most k. -/
theorem party_loop (k : ℕ) (I : ℕ → Coordinator → Prop)
    (body : Span × Coordinator → Result (ControlFlow (Span × Coordinator) Coordinator)) (n : Usize) (h0 : I B c)
    (hs : ∀ (i : Usize) it it' x D, i.val < n.val → nextOf it = ok (some i, it') → D + k ≤ B + k * n.val → I D x →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ I (D + k) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, c) ⦃ r => I (B + k * n.val) r ⦄ := by
  refine index_loop body (fun i x => I (B + k * i) x) _ 0#usize n c (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' x hi e hx
    refine spec_mono (hs i it it' x _ hi e (by nlinarith) hx) ?_
    rintro _ ⟨x', rfl, hx'⟩
    exact ⟨x', rfl, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact hx'⟩
  · intro it it' x e hx
    exact spec_mono (hd it it' x e) fun _ er => ⟨x, er, hx⟩

variable [Outside]
theorem reach_goes (h : Goes S B o c) (j : Usize) (l : U8) (hj : j.val < 4) : Coordinator.reach c j l ⦃ c' => Goes S B o c' ⦄ :=
  spec_mono (reach_spec c j l hj) fun _ e => by rw [e]; exact h.of { h.shape with }
theorem name_goes (h : Goes S B o c) (j : Usize) (hj : j.val < 4) : Coordinator.name c j ⦃ c' => Goes S B o c' ⦄ :=
  spec_mono (name_spec c j hj) fun _ e =>
    h.next ⟨by rw [e.1]; exact { h.shape with }, .of_named (by rw [e.1]) (by rw [e.1]) (by rw [e.1]) (by rw [e.1]) 
      (.of_set e.2 (by rw [e.1]) (by rw [e.1]))⟩
theorem cap_levels_goes (h : Goes S B o c) (l : U8) : Coordinator.cap_levels c l ⦃ c' => Goes S B o c' ∧ c'.circuit = c.circuit ⦄ :=
  spec_mono (cap_levels_spec c l) fun _ e => by rw [e]; exact ⟨h.of { h.shape with }, rfl⟩

end Refine.StatelessKeygen.Coord
