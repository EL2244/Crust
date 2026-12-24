import Refine.Ogive.Proof.Circuit.Chains
/-! # Tables of public functions -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

/-- v holds the bits f 0 to f (n - 1), one in a byte. -/
def IsTable (v : List U8) (n : ℕ) (f : ℕ → Bool) : Prop := nats v = upTo n fun i => (f i).toNat
theorem IsTable.push {v : alloc.vec.Vec U8} {n f} (h : IsTable v.val n f) (hn : n < 2 ^ 31) (x : U8) (e : x.val = (f n).toNat) :
    alloc.vec.Vec.push v x ⦃ r => IsTable r.val (n + 1) f ⦄ :=
  spec_mono (word_push v h x e (by simpa [upTo] using hn)) fun r k => by rw [IsTable, k]; simp [upTo, List.range_succ]
theorem column_spec (values : Slice U128) {l : List ℕ} (el : nats values.val = l) (hl : l.length ≤ 16) (b : Usize) (hb : b.val < 128) :
    circuit.column values b ⦃ r => IsTable r.val l.length fun i => l[i]!.testBit b.val ⦄ := by
  have len : (Slice.len values).val = l.length := by rw [← el]; simp
  unfold circuit.column circuit.column_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => IsTable r.val k fun i => l[i]!.testBit b.val) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e hr
    simp only [circuit.column_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (word_slice values el i rfl (by omega)) fun u hu => ?_
    step as ⟨w, hw⟩
    refine spec_bind (hr.push (by omega) _ ?_) fun o ho => (spec_ok _).2 ⟨o, rfl, ho⟩
    rw [UScalar.val_and, UScalar.cast_val_eq, hw, hu, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod, Nat.toNat_testBit,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_mod_of_dvd _ (by decide)
  · intro it it' r e hr
    simp only [circuit.column_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len ▸ hr⟩
theorem span_spec (n a b : Usize) (h : n.val ≤ 16) :
    circuit.span n a b ⦃ r => IsTable r.val n.val fun i => decide (a.val ≤ i ∧ i < b.val) ⦄ := by
  unfold circuit.span circuit.span_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => IsTable r.val k fun i => decide (a.val ≤ i ∧ i < b.val)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e hr
    simp only [circuit.span_loop.body, e, bind_tc_ok, lift]
    show (if a ≤ i then _ else _ : Result _) ⦃ _ ⦄
    split
    · rename_i k
      refine spec_bind (hr.push (by omega) _ ?_) fun o ho => (spec_ok _).2 ⟨o, rfl, ho⟩
      have k : a.val ≤ i.val := k
      by_cases j : i.val < b.val
      · have j' : i < b := j
        simp [j, j', k]; rfl
      · have j' : ¬ i < b := j
        simp [j, j']; rfl
    · rename_i k
      have k : ¬ a.val ≤ i.val := k
      exact spec_bind (hr.push (by omega) _ (by simp [k]; rfl)) fun o ho => (spec_ok _).2 ⟨o, rfl, ho⟩
  · intro it it' r e hr
    simp only [circuit.span_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
end Refine.Ogive.Circ
