import Refine.SeedEngine.Proof.Fields
/-! # Elements of F as sums, and a loop that fills an array -/
noncomputable section
namespace Refine.SeedEngine.Proof.Residue
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset
open Refine.Mldsa (Gives read)

theorem fOf_eq (l : List ℕ) : fOf l = ∑ i ∈ range l.length, ((l[i]! : ℕ) : F) * genF ^ i := by
  rw [fOf, List.mapIdx_eq_ofFn, List.sum_ofFn, sum_range]
  exact sum_congr rfl fun i _ => by simp
theorem nats_get {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  by_cases h : i < l.length <;> simp [nats, h]
theorem elF_eq (a : fq.F) : elF a = ∑ i ∈ range 11, ((a.val[i]!).val : F) * genF ^ i := by
  rw [elF, fOf_eq, nats_length, a.property]; simp only [nats_get]; rfl
theorem red_get {l : List U32} (h : Red l) (i : ℕ) : (l[i]!).val < q := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; decide
theorem red_of {l : List U32} (h : ∀ i < l.length, (l[i]!).val < q) : Red l := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [getElem!_pos l i hi] at this
theorem redF_get {l : List fq.F} (h : RedF l) {i : ℕ} (hi : i < l.length) : Red (l[i]!).val := by
  rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi)
theorem inF_res (x : U32) : inF (res x) = (x.val : F) := map_natCast _ _
theorem inF_nat (x : ℕ) : inF (x : Fq) = (x : F) := map_natCast _ _
theorem inF_add (x y : Fq) : inF (x + y) = inF x + inF y := map_add _ _ _
theorem inF_sub (x y : Fq) : inF (x - y) = inF x - inF y := map_sub _ _ _
theorem inF_mul (x y : Fq) : inF (x * y) = inF x * inF y := map_mul _ _ _
theorem inF_one : inF 1 = 1 := map_one _
theorem cast_mod_q (x : ℕ) : ((x % q : ℕ) : F) = x := by rw [← inF_nat, ZMod.natCast_mod, inF_nat]
theorem isF_of {r : fq.F} {y : F} (c : ℕ → Fq) (h : ∀ i < 11, IsQ r.val[i]! (c i)) (e : ∑ i ∈ range 11, inF (c i) * genF ^ i = y) :
    IsF r y := by
  refine ⟨red_of fun i hi => (h i (by simpa using hi)).1, ?_⟩
  rw [elF_eq, ← e]
  exact sum_congr rfl fun i hi => by rw [← (h i (mem_range.1 hi)).2, inF_res]
theorem degree_val : fq.DEGREE.val = 11 := by unfold fq.DEGREE; rfl
theorem isF_filled {r : fq.F} {y : F} {c : ℕ → Fq} (h : ∀ i < fq.DEGREE.val, IsQ r.val[0 + i]! (c i))
    (e : ∑ i ∈ range 11, inF (c i) * genF ^ i = y) : IsF r y :=
  isF_of c (fun i hi => by have := h i (degree_val ▸ hi); rwa [Nat.zero_add] at this) e
theorem replicate_zero {ty} {z : UScalar ty} (hz : z.val = 0) (n i : ℕ) : ((List.replicate n z)[i]!).val = 0 := by
  by_cases h : i < n <;> simp [h, hz]
theorem zero_val : fq.F.ZERO.val = List.replicate 11 0#u32 := by unfold fq.F.ZERO; exact Array.repeat_val _ _
theorem dot_eq {R : Type} [CommRing R] [Inhabited R] (a b : List R) {n : ℕ} (h : n = min a.length b.length) :
    dot a b = ∑ i ∈ range n, a[i]! * b[i]! := by
  subst h
  induction a generalizing b with
  | nil => simp [dot]
  | cons x a ih =>
    cases b with
    | nil => simp [dot]
    | cons y b =>
      rw [List.length_cons, List.length_cons, Nat.succ_min_succ, sum_range_succ', dot, List.zipWith_cons_cons, List.sum_cons, add_comm]
      simpa [dot] using ih b
/-- Reading a cell of an array or a slice. -/
theorem at_spec {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun _ e => by rw [e, getElem!_pos]
theorem slice_at_spec {T : Type} [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) :
    Slice.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]
theorem set_same {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (v : T) (h : i.val < N.val) :
    (a.set i v).val[i.val]! = v := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
theorem set_other {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (v : T) {j : ℕ} (h : i.val ≠ j) :
    (a.set i v).val[j]! = a.val[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
/-- A loop that writes place o + i of an array at turn i, while it carries other values unchanged. -/
theorem fill_with {σ β T : Type} [Inhabited T] {N : Usize} (body : Span × σ → Result (ControlFlow (Span × σ) β))
    (put : Array T N → σ) (fin : Array T N → β) (P : ℕ → T → Prop) (o : ℕ) (b : Usize) (s : Array T N) (hb : o + b.val ≤ N.val)
    (hs : ∀ (i : Usize) it it' (x : Array T N), i.val < b.val → nextOf it = ok (some i, it') →
      body (it, put x) ⦃ r => ∃ (p : Usize) (v : T), p.val = o + i.val ∧ P i.val v ∧ r = .cont (it', put (x.set p v)) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, put x) ⦃ r => r = .done (fin x) ⦄) :
    loop body (⟨0#usize, b⟩, put s) ⦃ r => ∃ x, r = fin x ∧ (∀ j < b.val, P j x.val[o + j]!) ∧
      ∀ j, j < o ∨ o + b.val ≤ j → x.val[j]! = s.val[j]! ⦄ := by
  refine index_loop body (fun k t => ∃ x, t = put x ∧ (∀ j < k, P j x.val[o + j]!) ∧
    ∀ j, j < o ∨ o + k ≤ j → x.val[j]! = s.val[j]!) _ _ b _ (by simp) ⟨s, rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨x, rfl, h1, h2⟩
    refine spec_mono (hs i it it' x hi e) ?_
    rintro _ ⟨p, v, hp, hv, rfl⟩
    refine ⟨_, rfl, _, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · rw [c, ← hp, set_same _ _ _ (by omega)]; exact hv
      · rw [set_other _ _ _ (by omega)]; exact h1 j (by omega)
    · rw [set_other _ _ _ (by omega)]; exact h2 j (by omega)
  · rintro it it' _ e ⟨x, rfl, h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, x, rfl, h1, h2⟩

end Refine.SeedEngine.Proof.Residue
