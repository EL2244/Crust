import Refine.OgiveGame.Proof.Kits.Alike
import Refine.OgiveGame.Proof.Kits.Check
/-! # The circuit of a kit in the text and in the model -/
namespace Refine.Ogive.Play.Kit
open _root_.Ogive (Alias lowMasses)
open _root_.Ogive.Wires _root_.Ogive.Ints.Kit

theorem forall₂_of_map {α β γ : Type} {f : α → γ} {g : β → γ} {R : α → β → Prop} : ∀ {a : List α} {b : List β}, a.map f = b.map g →
    (∀ x, ∀ y ∈ b, f x = g y → R x y) → List.Forall₂ R a b
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, e, h => .cons (h _ _ (by simp) (List.cons.inj e).1) (forall₂_of_map (List.cons.inj e).2 fun x y k => h x y (by simp [k]))
theorem equal_spec {c : Program} {t : Tally} {x : Outputs × Circuit} {N : ℕ} (T : Tallies c t) (h : equal t x N) (o : x.2.Ordered) :
    c.rands = x.2.rands ∧ c.gates.length = x.2.size ∧ (∀ u < x.2.size, c.layer[c.gates[u]!]! = x.2.layer u) ∧ ∀ J (e : Fin 3) (s : Store J) n,
      let same (y : ℕ) (w : Wire) := (c.bits e (s.bit · n = 1) (s.z · n = 1))[y]! ↔ w.piece e s n = 1
      (∀ u < x.2.size, List.Forall₂ (fun y p => same y.1 p.1 ∧ same y.2 p.2) (c.products u) (x.2.gates.getD u [])) ∧
      List.Forall₂ (fun y r => same y (.rand r)) c.masks x.1.r ∧ List.Forall₂ same c.verdicts x.1.b := by
  simp only [equal, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rands, a⟩, b⟩, dots⟩, masks⟩, verdicts⟩, f₁⟩, f₂⟩, f₃⟩, layers⟩ := h
  rw [← T.dots, List.map_map] at dots
  have len : c.gates.length = x.2.size := by simpa using congrArg List.length dots
  have gate (u) (hu : u < x.2.size) : ((c.products u).map fun y => (t.form y.1, t.form y.2), c.layer[c.gates[u]!]!) =
      ((x.2.gates.getD u []).map fun p => (form p.1, form p.2), look N u) := by
    have := congrArg (·[u]?) dots
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem (len ▸ hu), Option.map_some,
      Option.some.injEq, Function.comp, Nat.zero_add] at this
    rw [List.getD_eq_getElem _ _ hu, ← this, Program.products, getElem!_pos c.gates u (len ▸ hu)]
    generalize c.ops[c.gates[u]]! = op
    cases op <;> rfl
  refine ⟨T.sizes.2.2.1.trans rands, len, fun u hu => ?_, fun J e s n => ?_⟩
  · rw [(Prod.mk.inj (gate u hu)).2, Circuit.layer, o.layers_eq (L := look N) fun v hv => beq_iff_eq.1 (all_zipIdx layers [] hv),
      List.getD_eq_getElem _ _ (by simpa using hu)]
    simp
  intro same
  have one (y w) (ok : fits w) (q : t.form y = form w) : same y w := by
    have := T.form a b [] e e.2 (s.bit · n = 1) (s.z · n = 1) y
    rw [List.append_nil, ← bits_eq, q, ← piece_form e s n ok] at this
    exact bit_one.symm.trans (by rw [this])
  refine ⟨fun u hu => forall₂_of_map (Prod.mk.inj (gate u hu)).1 fun y p hp q => ?_, ?_, ?_⟩
  · have := List.all_eq_true.1 (List.all_eq_true.1 f₁ _ (List.getD_eq_getElem _ [] hu ▸ List.getElem_mem hu)) p hp
    rw [Bool.and_eq_true] at this
    exact ⟨one _ _ this.1 (Prod.mk.inj q).1, one _ _ this.2 (Prod.mk.inj q).2⟩
  · exact T.outputs.1 ▸ forall₂_of_map masks fun y r hr q => one _ _ (List.all_eq_true.1 f₂ r hr) q
  · exact T.outputs.2 ▸ forall₂_of_map verdicts fun y w hw q => one _ _ (List.all_eq_true.1 f₃ w hw) q
theorem made_eq (ρ : Row) : made (model ρ) =
    (_root_.Ogive.Wires.Kit ρ.g ρ.bits ρ.a (Alias.of (lowMasses ρ.g)).thr (Alias.of (lowMasses ρ.g)).alias).run ⟨0, []⟩ := by
  unfold made; rfl
attribute [local irreducible] made Make.kit Fast.kit _root_.Ogive.Wires.Kit equal aliasTable Alias.of
theorem kits : Kits := fun ρ h h3 => by
  have : ∀ ρ ∈ rows, ρ.n ≠ 0 → ρ.a = 2 ∧ (ρ.g = 3 ∧ ρ.bits = 6 ∨ ρ.g = 4 ∧ ρ.bits = 7) := by decide +kernel
  obtain ⟨a, k⟩ := this ρ h h3
  have o : (made (model ρ)).2.Ordered := (counts (model ρ) (by
    rcases k with ⟨b, c⟩ | ⟨b, c⟩ <;> simp [Shaped, model, a, b, c])).1
  have T : Tallies ρ.program _ := tallies ρ.g ρ.bits ρ.a
  have key : aliasTable ρ.g = ((Alias.of (lowMasses ρ.g)).thr, (Alias.of (lowMasses ρ.g)).alias) ∧
      ∃ N, equal (Fast.kit ρ.g ρ.bits ρ.a start).2 (made (model ρ)) N := by
    rw [made_eq]
    rcases k with ⟨b, c⟩ | ⟨b, c⟩ <;> rw [a, b, c]
    · rw [Ogive.Ints.Kit.table_three.1, Ogive.Ints.Kit.table_three.2]
      exact ⟨table_three, _, equal_three⟩
    · rw [Ogive.Ints.Kit.table_four.1, Ogive.Ints.Kit.table_four.2]
      exact ⟨table_four, _, equal_four⟩
  obtain ⟨e, N, q⟩ := key
  exact ⟨e, equal_spec T q o⟩
end Refine.Ogive.Play.Kit
