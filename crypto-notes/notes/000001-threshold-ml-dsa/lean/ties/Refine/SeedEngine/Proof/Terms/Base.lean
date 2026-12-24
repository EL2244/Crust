import Refine.SeedEngine.Proof.Terms.Math
import Refine.SeedEngine.Proof.Plan.Vecs
import Refine.SeedEngine.Proof.Plan.Returns
import Refine.SeedEngine.Proof.Fq
/-! # Vectors of the store, and sums of words -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Terms
variable {m n c : ℕ} {ring : Ring} {d : store.Data} {v : Vec}

theorem bits_of (h : IsVec m n .Bit c d v) (t : v.There) : ∃ l x, d = .Words l ∧ v = .k x ∧ Planes m n c l.val x :=
  let ⟨l, a, b, e⟩ := h.bit t; ⟨l, _, a, b, e⟩
theorem residues_of (h : IsVec m n .Residue c d v) (t : v.There) :
    ∃ l, d = .Residues l ∧ v = .q (l.val.map res) ∧ l.val.length = c ∧ Red l.val := h.residue t
theorem k_of (h : IsVec m n .K c d v) (t : v.There) : ∃ l, d = .K l ∧ v = .k (elsK l.val) ∧ l.val.length = c := h.k t
theorem f_of (h : IsVec m n .F c d v) (t : v.There) : ∃ l, d = .F l ∧ v = .f (elsF l.val) ∧ l.val.length = c ∧ RedF l.val := h.f t
theorem none_of (h : IsVec m n ring c d v) (t : ¬ v.There) : d = .None ∧ v = .none := by
  obtain rfl := not_not.1 t; exact ⟨h.none, rfl⟩
theorem there_spec (h : IsVec m n ring c d v) : store.Data.is_some d ⦃ r => (r = true ↔ v.There) ⦄ :=
  spec_mono (is_some_spec d) fun _ e => e.trans h.there
theorem wire_spec {P s x} (h : Stands P s x) (w : Usize) (hw : IsWire P w.val ring c) :
    store.Store.point s w ⦃ d => IsVec (deg P) (deg P) ring c d (x.points w.val) ⦄ := by
  unfold store.Store.point
  have := h.points.1
  have := hw.1
  step as ⟨d, hd⟩
  rw [hd, ← hw.2.1, ← hw.2.2]
  exact h.points.2 _ _

/-- A loop that writes place i of a list at turn i. The state is read through val. -/
theorem write_loop {σ T : Type} [Inhabited T] (val : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (P : ℕ → T → Prop) (b : Usize) (s : σ) (hb : b.val ≤ (val s).length)
    (hs : ∀ (i : Usize) it it' (x : σ), i.val < b.val → nextOf it = ok (some i, it') → (val x).length = (val s).length →
      (val x)[i.val]! = (val s)[i.val]! → body (it, x) ⦃ r => ∃ y v, r = .cont (it', y) ∧ val y = (val x).set i.val v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => (val r).length = (val s).length ∧ (∀ j < b.val, P j (val r)[j]!) ∧
      ∀ j, b.val ≤ j → (val r)[j]! = (val s)[j]! ⦄ := by
  refine index_loop body (fun k x => (val x).length = (val s).length ∧ (∀ j < k, P j (val x)[j]!) ∧ ∀ j, k ≤ j → (val x)[j]! = (val s)[j]!)
    _ _ b s (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨y, v, rfl, hy, hv⟩
    have hl : i.val < (val x).length := by omega
    refine ⟨_, rfl, by simp [hy, h0], fun j hj => ?_, fun j hj => ?_⟩
    · by_cases e : j = i.val
      · subst e; simpa [hy, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · simpa [hy, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)] using h1 j (by omega)
    · have e : i.val ≠ j := by omega
      simpa [hy, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne e] using h2 j (by omega)
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h⟩

theorem xor_into_spec (into x : Slice U64) (h : x.val.length ≤ into.val.length) :
    terms.xor_into into x ⦃ r => r.val.length = into.val.length ∧ ∀ i, bit r.val i = (bit into.val i ^^ bit x.val i) ⦄ := by
  unfold terms.xor_into terms.xor_into_loop
  refine spec_mono (write_loop (·.val) _ (fun j v => v.val = (into.val[j]!).val ^^^ (x.val[j]!).val) _ into (by simpa) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [terms.xor_into_loop.body, e, bind_tc_ok]
    have : i.val < x.val.length := by simpa using hi
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    refine ⟨_, z, rfl, by simp [hs], ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), getElem!_pos x.val _ this, ← ha, ← hb, hz, UScalar.val_xor]
  · rintro it it' s e
    simp [terms.xor_into_loop.body, e]
  · rintro r ⟨l, p, q⟩
    refine ⟨l, fun i => ?_⟩
    by_cases hi : i / 64 < x.val.length
    · rw [bit_eq, bit_eq, bit_eq, p _ (by simpa using hi), Nat.testBit_xor]
    · rw [bit_high (l := x.val) (by omega), bit_eq, bit_eq, q _ (by simpa using hi), Bool.xor_false]

end Terms
end Refine.SeedEngine.Batch.Proof
