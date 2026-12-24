import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Program
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : Program} {m : Prog}

theorem signs_new_spec (h : Is c m) (r : m.Rooted) {w : program.Wires} {a n : ℕ} (hw : wv w = Wv.run a n) (ha : a + n ≤ m.signs) :
    circuit.Signs.new c w ⦃ s => s.a = w ∧ SignsAt s a n ⦄ := by
  unfold circuit.Signs.new
  step with Prog.roots_spec h (isW_run c hw) ⟨rfl, rfl, ha⟩ r.1 as ⟨k, hk⟩
  exact ⟨hw, hk⟩
def IsIn (c : Program) (z : program.Wires × program.By) (y : Wv × By) : Prop := IsW c z.1 y.1 ∧ IsBy z.2 y.2
theorem term_spec (c : Program) {s : circuit.Signs} {a n : ℕ} (hs : SignsAt s a n) (ha : a + 1 < 2 ^ 31) (x : U64) (v : Fp) (hx : Fp1 x v) :
    circuit.Signs.term s x ⦃ z => IsIn c z (signTerm n (v, a)) ⦄ := by
  unfold circuit.Signs.term
  step with kept_spec x v s.inverses hx (hs.2 ▸ ha) as ⟨b, hb⟩
  exact ⟨isW_run c hs.1, hs.2 ▸ hb⟩
theorem sign_room (r : m.Rooted) {a n : ℕ} (ha : a + n ≤ m.signs) (n0 : 0 < n) : a + 1 < 2 ^ 31 := by
  have := r.2.2.2; omega
theorem lanes_signs_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) {n : ℕ} (o : Option Fp) (l : List (Fp × ℕ))
    (inputs : Slice (program.Wires × program.By))
    (hi : List.Forall₂ (IsIn c) inputs.val (o.elim [] (fun x => [(Wv.rep m.one n, By.num x)]) ++ l.map (signTerm n)))
    (ha : ∀ z ∈ l, z.2 + n ≤ m.signs) (e : o = none → l ≠ []) (fit : m.Fits n) (few : l.length < 100) :
    c.lanes inputs ⦃ w c' => ∃ m', Added pts c m c' m' n ∧ wv w = Wv.run m.wires n ∧
      Holds m' w n (fun _ i => o.getD 0 + (l.map fun z => z.1 * m.sign pts (z.2 + i)).sum) ∧ m'.kept = m.kept ⦄ := by
  obtain ⟨e1, a, w, v⟩ := signs_has f r ha e
  refine spec_mono (lanes_spec h inputs (by rw [hi.length_eq]; cases o <;> simp <;> omega) _ hi ((signs_calls f r ha e).resolve_right fun p => p fit.1) fun z hz s x ez d => ?_) ?_
  · rcases List.mem_append.1 hz with hz | hz
    · cases o with
      | none => cases hz
      | some y => obtain rfl := List.mem_singleton.1 hz; cases ez
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      cases ez
      exact (ha y hy).trans (r.2.1 d)
  · rintro ⟨w', c'⟩ ⟨i, j, k⟩
    have e2 := j.1.symm
    exact ⟨_, ⟨i, k, a⟩, e2.trans e1, ⟨by rw [e2, e1]; rfl, e2 ▸ v, e2 ▸ w⟩, by simp [Prog.lanes, Prog.node]⟩
theorem bits_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) {s : circuit.Signs} {a n : ℕ} (hs : SignsAt s a n) (ha : a + n ≤ m.signs)
    (n0 : 0 < n) (fit : m.Fits n) : circuit.Signs.bits s c ⦃ w c' => ∃ m', Added pts c m c' m' n ∧ wv w = Wv.run m.wires n ∧
      Holds m' w n (fun _ i => MoulinMajority.bit (m.sign pts (a + i))) ∧ m'.kept = m.kept ⦄ := by
  unfold circuit.Signs.bits circuit.Signs.len
  step with one_spec h as ⟨w, hw⟩
  step with Wires.len_spec (isW_run c hs.1) as ⟨i, hi⟩
  have hi : i.val = n := hi
  step with Wires.repeat_spec c w i (by have := fit.1; omega) as ⟨one, ho⟩
  step as ⟨x, hx⟩
  step with number_spec x _ hx as ⟨b, hb⟩
  step as ⟨y, hy⟩
  step with term_spec c hs (sign_room r ha n0) y _ hy as ⟨p, hp⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (lanes_signs_spec h f r (some 2⁻¹) [(2⁻¹, a)] _ ?_ (List.forall_mem_singleton.2 ha) (fun e => nomatch e) fit (by simp only [List.length_singleton]; omega)) ?_
  · rw [hw, hi] at ho
    exact .cons ⟨ho, hb⟩ (.cons hp .nil)
  · rintro ⟨w', c'⟩ ⟨m', a1, a2, a3, k3⟩
    exact ⟨m', a1, a2, ⟨a3.plain, a3.has.congr fun _ _ _ => by
      simp only [← bit_eq, Option.getD_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero], a3.ready⟩, k3⟩
end Refine.MoulinMajorityFull.Circ
