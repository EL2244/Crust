import Refine.MoulinMajorityFull.Proof.CircuitBlockSigns
open Moulin MoulinMajority
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

def Upto (c : program.Program) (pre : List (Wv × By)) (n : ℕ) (t : ℕ → Fp × ℕ) (a k : ℕ) (v : alloc.vec.Vec (program.Wires × program.By)) : Prop :=
  List.Forall₂ (IsIn c) v.val (pre ++ ((List.range' a (k - a)).map t).map (signTerm n))
theorem Upto.push {pre n t a k v z} {v' : alloc.vec.Vec (program.Wires × program.By)} (h : Upto c pre n t a k v) (ak : a ≤ k)
    (hz : IsIn c z (signTerm n (t k))) (e : v'.val = v.val ++ [z]) : Upto c pre n t a (k + 1) v' := by
  unfold Upto at *
  rw [e, show k + 1 - a = k - a + 1 by omega, List.range'_concat, List.map_append, List.map_append, ← List.append_assoc,
    one_mul, show a + (k - a) = k by omega]
  exact List.rel_append h (.cons hz .nil)
theorem Upto.short {pre n t a k v} (h : Upto c pre n t a k v) (p : pre.length ≤ 1) (hk : k < 100) : v.val.length < Usize.max := by
  have := h.length_eq
  simp only [List.length_append, List.length_map, List.length_range'] at this
  scalar_tac
theorem holds_congr {w n f g} (h : Holds m w n f) (e : ∀ ys, ∀ i < n, f ys i = g ys i) : Holds m w n g := ⟨h.plain, h.has.congr e, h.ready⟩
def SignsAre (pts : Bool → ℕ → Fp) (m : Prog) (e : ℕ → Fp) : Prop := ∀ n < m.signs, m.sign pts n = e n
theorem SignsAre.adds {e m' n} (h : SignsAre pts m e) (f : m.Fine pts) (r : m.Rooted) (a : Adds pts m m' n) : SignsAre pts m' e :=
  fun k hk => have hk := a.grows.same.2.1 ▸ hk; (r.sign f a.fine a.grows hk).trans (h k hk)
theorem lanes_are_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) {e : ℕ → Fp} (he : SignsAre pts m e) {n : ℕ} (o : Option Fp)
    (l : List (Fp × ℕ)) (inputs : Slice (program.Wires × program.By))
    (hi : List.Forall₂ (IsIn c) inputs.val (o.elim [] (fun x => [(Wv.rep m.one n, By.num x)]) ++ l.map (signTerm n)))
    (ha : ∀ z ∈ l, z.2 + n ≤ m.signs) (ne : o = none → l ≠ []) (fit : m.Fits n) (few : l.length < 100) :
    c.lanes inputs ⦃ w c' => ∃ m', Added pts c m c' m' n ∧ Holds m' w n (fun _ i => o.getD 0 + (l.map fun z => z.1 * e (z.2 + i)).sum) ∧
      m'.kept = m.kept ⦄ := by
  refine spec_mono (lanes_signs_spec h f r o l inputs hi ha ne fit few) ?_
  rintro ⟨x, c'⟩ ⟨m', a1, -, a3, k3⟩
  exact ⟨m', a1, holds_congr a3 fun _ i hi => congrArg _ (congrArg _ (List.map_congr_left fun z hz => by
    rw [he _ (by have := ha z hz; omega)])), k3⟩

theorem weighed_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) {e : ℕ → Fp} (he : SignsAre pts m e)
    (runs : Array program.Wires 22#usize) {a : ℕ}
    (hr : ∀ j < 22, wv runs.val[j]! = Wv.run (a + 11264 * j) 11264) (ha : a + 247808 ≤ m.signs) (fit : m.Fits 11264)
    (ws : Array I64 14#usize) (w : Fin 14 → ℤ) (hw : ∀ i < 14, (ws.val[i]!).val = w (.ofNat 14 i)) :
    circuit.weighed c runs ws ⦃ x c' => ∃ m', Added pts c m c' m' 11264 ∧ Holds m' x 11264 fun _ => blockHalf (after a e) w ⦄ := by
  unfold circuit.weighed circuit.weighed_loop SIGNS
  let t (i : ℕ) : Fp × ℕ := ((w (.ofNat 14 i) : Fp) * 2⁻¹, a + 11264 * i)
  refine spec_bind (span_loop _ (Upto c [] 11264 t 0) (Upto c [] 11264 t 0 14) _ _ _ (by simp) .nil ?_ ?_) fun v hv => ?_
  · intro i it it' v _ hi en hv
    have hi : i.val < 14 := hi
    simp only [circuit.weighed_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    have e1 : x = runs.val[i.val]! := by rw [hx]; simp_lists
    step with signs_new_spec h r (e1 ▸ hr i (by omega)) (by omega) as ⟨s, _, hs⟩
    step as ⟨y, hy⟩
    have e2 : y.val = w (.ofNat 14 i) := by rw [← hw i hi, hy]; simp_lists
    step as ⟨z, hz⟩
    step with term_spec c hs (sign_room (n := 11264) r (by omega) (by omega)) z _ hz as ⟨p, hp⟩
    have := hv.short (by simp) (by omega)
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, hv.push (by omega) (by rw [e2] at hp; exact hp) hv'⟩
  · intro it it' v en hv
    simp only [circuit.weighed_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
  · refine spec_mono (lanes_are_spec h f r he none ((List.range 14).map t) _ (by rw [deref_val]; exact hv) ?_ (fun _ => by simp) fit (by simp)) ?_
    · simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      dsimp only [t]; omega
    · rintro ⟨x, c'⟩ ⟨m', a1, a3, -⟩
      exact ⟨m', a1, holds_congr a3 fun _ i _ => (zero_add _).trans (half_eq ..)⟩
theorem counted_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) {e : ℕ → Fp} (he : SignsAre pts m e)
    (runs : Array program.Wires 22#usize) {a : ℕ}
    (hr : ∀ j < 22, wv runs.val[j]! = Wv.run (a + 11264 * j) 11264) (ha : a + 247808 ≤ m.signs) (fit : m.Fits 11264) :
    circuit.counted c runs ⦃ x c' => ∃ m', Added pts c m c' m' 11264 ∧ Holds m' x 11264 fun _ => blockCount (after a e) ⦄ := by
  unfold circuit.counted circuit.counted_loop SIGNS BITS
  step as ⟨i0, _⟩
  step with one_spec h as ⟨w, hw⟩
  step as ⟨i1, h1⟩
  step as ⟨w1, hw1⟩
  have e1 : w1 = runs.val[21]! := by rw [hw1]; simp only [h1]; simp_lists
  step with Wires.len_spec (isW_run c (e1 ▸ hr 21 (by omega))) as ⟨i2, h2⟩
  have h2 : i2.val = 11264 := h2
  step with Wires.repeat_spec c w i2 (by omega) as ⟨w2, hw2⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = 7 := by rw [h3]; simp [UScalar.hcast_val_eq]
  step as ⟨x, hx⟩
  step with number_spec x _ hx as ⟨b, hb⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity _ i0) (w2, b) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac) as ⟨v0, hv0⟩
  step as ⟨i4, h4⟩
  have h4 : i4.val = 21 := h4
  rw [hw, h2] at hw2
  rw [h3] at hb
  let t (i : ℕ) : Fp × ℕ := (2⁻¹, a + 11264 * i)
  let pre : List (Wv × By) := [(Wv.rep m.one 11264, By.num (((7 : ℤ) : Fp) * 2⁻¹))]
  refine spec_bind (span_loop _ (Upto c pre 11264 t 14) (Upto c pre 11264 t 14 21) _ _ _ (by rw [h4]; decide) ?_ ?_ ?_) fun v hv => ?_
  · unfold Upto; rw [hv0]; exact .cons ⟨hw2, hb⟩ .nil
  · intro i it it' v lo hi en hv
    have lo : 14 ≤ i.val := lo
    simp only [circuit.counted_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    have e1 : x = runs.val[i.val]! := by rw [hx]; simp_lists
    step with signs_new_spec h r (e1 ▸ hr i (by omega)) (by omega) as ⟨s, _, hs⟩
    step as ⟨z, hz⟩
    step with term_spec c hs (sign_room (n := 11264) r (by omega) (by omega)) z _ hz as ⟨p, hp⟩
    have := hv.short le_rfl (by omega)
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, hv.push lo hp hv'⟩
  · intro it it' v en hv
    simp only [circuit.counted_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h4 ▸ hv⟩
  · refine spec_mono (lanes_are_spec h f r he (some (((7 : ℤ) : Fp) * 2⁻¹)) ((List.range' 14 7).map t) _ (by rw [deref_val]; exact hv) ?_
      (fun x => nomatch x) fit (by rw [List.length_map]; decide)) ?_
    · simp only [List.mem_map, List.mem_range'_1]
      rintro _ ⟨i, hi, rfl⟩
      dsimp only [t]; omega
    · rintro ⟨x, c'⟩ ⟨m', a1, a3, -⟩
      exact ⟨m', a1, holds_congr a3 fun _ i _ => by rw [← count_eq, Option.getD_some, Int.cast_ofNat]⟩
end Refine.MoulinMajorityFull.Circ
