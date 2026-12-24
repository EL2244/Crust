import Refine.MoulinBlock.Proof.Engine.OpenSmall
/-! # src/engine/openings.rs in long sessions: eight limbs below 2^25 -/
noncomputable section
namespace Refine.MoulinBlock.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.long.openings

/-- Limb m of coefficient i. Each prime has two. -/
def limbOf (x : ℕ → ℤ) (m i : ℕ) : ℤ :=
  if m % 2 = 0 then Int.bmod (x i) (prime (m / 2)) % 2 ^ 25 else Int.bmod (x i) (prime (m / 2)) / 2 ^ 25
/-- The number modulo prime g that limbs write. -/
def join (g : ℕ) (f : ℕ → ℤ) : ℤ := f (2 * g) + 2 ^ 25 * f (2 * g + 1)
theorem limb_le (x : ℕ → ℤ) (m i : ℕ) : |limbOf x m i| ≤ 2 ^ 25 := by
  have := centred_le (x i) (m / 2)
  unfold limbOf; rw [abs_le] at *; split <;> omega
theorem join_limbs (x : ℕ → ℤ) (g i : ℕ) : join g (limbOf x · i) = Int.bmod (x i) (prime g) := by
  rw [join, limbOf, limbOf, if_pos (by omega), if_neg (by omega), show 2 * g / 2 = g by omega, show (2 * g + 1) / 2 = g by omega]; omega
theorem first_limb {g : Usize} (hg : g.val < 5) : Array.index_usize FIRST_LIMB g ⦃ a => a.val = 2 * g.val ⦄ := by
  refine spec_mono (At.arr _ hg) fun a e => ?_
  rw [e]; unfold FIRST_LIMB
  interval_cases g.val <;> rfl
theorem digits_spec (x : I64) (h : |x.val| ≤ 8407562695312) : digits x ⦃ r => ∀ k < 8, (r.val[k]!).val = dg k x.val ⦄ :=
  digits_same ▸ MoulinUnaided.Engine.Op.digits_spec x h
theorem unlimb_spec {g a st : Usize} (hg : g.val < 4) {l : Slice U64} (room : a.val + st.val * 8 ≤ l.val.length + st.val - 1)
    (small : l.val.length < 2 ^ 30) (pos : 0 < st.val) :
    unlimb g l a st ⦃ r => (r.val : ℤ) = join g (fun m => signed l.val[a.val + st.val * m]!) % prime g ⦄ := by
  unfold unlimb
  refine prime_at hg fun p hp => spec_bind (first_limb (by omega)) fun f hf => ?_
  have le : st.val * f.val ≤ st.val * 6 := Nat.mul_le_mul_left _ (by omega)
  refine spec_bind (mul_is rfl (by omega)) fun b hb => spec_bind (add_is rfl (by omega)) fun c hc => ?_
  refine spec_bind (At.slice l (by omega)) fun w hw => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (add_is (n := g + 1) rfl (by omega)) fun g' hg' => spec_bind (first_limb (by omega)) fun f' hf' => ?_
  refine spec_bind (first_limb (by omega)) fun f'' hf'' => spec_bind (sub_is (n := 2) (by omega)) fun d hd => ?_
  refine spec_bind (Pₘ := fun y => y.val = join g (fun m => signed l.val[a.val + st.val * m]!) ∧ |y.val| < 2 ^ 126)
    (ite_spec (fun _ => ?_) fun q => absurd (UScalar.eq_of_val_eq hd) q) fun y hy => hy.1 ▸ of_wide_spec hp y hy.2
  refine spec_bind (add_is rfl (by omega)) fun c' hc' => spec_bind (At.slice l (by omega)) fun w' hw' => ?_
  rw [show LIMB_BITS = engine.openings.LIMB_BITS by with_unfolding_all rfl]
  refine spec_mono (MoulinUnaided.Engine.Op.two_limbs w w') fun y hy => ⟨?_, hy.2⟩
  rw [hy.1, hw, hw', hc', hc, hb, add_assoc, ← Nat.mul_succ, join, hf]
variable [X : Ext]
theorem reflect_spec {g : Usize} (hg : g.val < 4) {x out : Slice U64} {z : ℕ → ℤ} (h : Words x.val 16384 fun i => z i % prime g)
    (ho : out.val.length = 16384) : reflect g x out ⦃ r => Words r.val 16384 fun a => refl z a % prime g ⦄ :=
  reflect_same ▸ MoulinUnaided.Engine.Op.reflect_spec hg h ho
theorem constants_spec {d : Slice (Array I8 8#usize)} (hd : d.val.length = 16384) {x : Slice I64} {y : ℕ → ℤ} (hx : Ints x.val 16384 y)
    (small : ∀ i < 16384, |y i| ≤ 2 ^ 40) :
    constants d x ⦃ r => ∀ k < 8, (r.val[k]!).val = nega 16384 (fun i => (d.val[i]!.val[k]!).val) y 0 ⦄ :=
  constants_same ▸ MoulinUnaided.Engine.Op.constants_spec hd hx small
theorem thirds_spec {l : Slice I128} {x : ℕ → ℤ} (h : Ints l.val 16384 x) (small : ∀ i < 16384, |x i| ≤ 2 ^ 118) :
    thirds l ⦃ r => Ints r.val (3 * 16384) fun n => third (n / 16384) (x (n % 16384)) ⦄ :=
  thirds_same ▸ MoulinUnaided.Engine.Op.thirds_spec h small
theorem limbs_spec {r : ring.residues.Residues} {x : ℕ → ℤ} (h : Residues r .Q1 16384 x) :
    limbs r ⦃ l => Ints l.val (8 * 16384) fun n => limbOf x (n / 16384) (n % 16384) ⦄ := by
  unfold limbs
  refine spec_bind (mul_is (n := 8 * 16384) (by rw [n_val, limbs_val]) (by decide)) fun n hn => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  unfold limbs_loop0
  refine index_loop _ (fun g (l : alloc.vec.Vec I64) => l.val.length = 8 * 16384 ∧ ∀ n < 16384 * (2 * g),
    (l.val[n]!).val = limbOf x (n / 16384) (n % 16384)) _ _ _ _ (by simp) ⟨by rw [hv.1, List.length_replicate, hn], by simp⟩ ?_ ?_
  · rintro g it it' l hg e ⟨h1, h2⟩
    have hg : g.val < 4 := hg
    simp only [limbs_loop0.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (centred_row_spec h g 0#usize ring.N ⟨Nat.zero_le _, hg⟩ (by rw [n_val]; rfl)) fun c hc => ?_
    rw [n_val] at hc
    simp only [show (0#usize).val = 0 from rfl, zero_add] at hc
    refine spec_bind (first_limb (by omega)) fun f hf => ?_
    refine spec_bind (mul_is (n := 16384 * f) (by rw [n_val]) (by omega)) fun a ha => ?_
    refine spec_bind (add_is (n := g + 1) rfl (by omega)) fun g' hg' => spec_bind (first_limb (by omega)) fun f' hf' => ?_
    refine spec_bind (first_limb (by omega)) fun f'' hf'' => spec_bind (sub_is (n := 2) (by omega)) fun d hd => ?_
    rw [← hf] at h2
    refine ite_spec (fun q => absurd (q ▸ hd) (by decide)) fun _ => ?_
    · have nx : 2 * (g.val + 1) = f.val + 2 := by omega
      have lo (i : ℕ) : limbOf x f i = Int.bmod (x i) (prime g) % 2 ^ 25 ∧ limbOf x (f + 1) i = Int.bmod (x i) (prime g) / 2 ^ 25 := by
        rw [limbOf, limbOf, if_pos (by omega), if_neg (by omega), show f.val / 2 = g by omega, show (f.val + 1) / 2 = g by omega]
        exact ⟨rfl, rfl⟩
      refine spec_bind (Pₘ := fun l => l.val.length = 8 * 16384 ∧ ∀ n < 16384 * (f.val + 2),
        (l.val[n]!).val = limbOf x (n / 16384) (n % 16384)) ?_ fun l' h' => (spec_ok _).2 ⟨_, rfl, nx ▸ h'⟩
      unfold limbs_loop0_loop0
      refine index_loop _ (fun i (l : alloc.vec.Vec I64) => l.val.length = 8 * 16384 ∧ ∀ n < 16384 * (f.val + 2),
        n < 16384 * f.val ∨ n % 16384 < i → (l.val[n]!).val = limbOf x (n / 16384) (n % 16384)) _ _ _ _ (by simp)
        ⟨h1, fun n _ c => h2 n (by simpa using c)⟩ ?_ ?_
      · rintro i it it' l hi e ⟨h1, h2⟩
        rw [n_val] at hi
        simp only [limbs_loop0_loop0.body, e, bind_tc_ok, secret_deref, Std.lift]
        refine spec_bind (At.vec c (hc.1 ▸ hi)) fun u hu => spec_bind (I64.ShiftLeft_spec _ _ (by unfold LIMB_BITS; decide)) fun o ho => ?_
        have : o.val = 2 ^ 25 := by rw [ho.1, I64.size, I64.numBits]; unfold LIMB_BITS; rfl
        refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun m hm => ?_
        refine spec_bind (add_is (n := a + i) rfl (by omega)) fun j hj => spec_bind (At.vec_cell l (by omega)) fun ⟨_, k1⟩ ⟨_, e1⟩ => ?_
        refine spec_bind (At.vec c (hc.1 ▸ hi)) fun u' hu' => spec_bind (I64.ShiftRight_spec _ _ (by unfold LIMB_BITS; decide)) fun w hw => ?_
        refine spec_bind (add_is (n := a + 16384) (by rw [n_val]) (by omega)) fun b hb => ?_
        refine spec_bind (add_is (n := a + 16384 + i) (by rw [hb]) (by omega)) fun j' hj' => ?_
        refine spec_bind (At.vec_cell _ (by rw [e1]; simp; omega)) fun ⟨_, k2⟩ ⟨_, e2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, fun n lt q => ?_⟩
        · rw [e2, e1]; simpa using h1
        rw [e2, e1, set_get _ _ _ (by simp; omega), set_get _ _ _ (by omega)]
        split_ifs with q1 q2
        · rw [show n / 16384 = f + 1 by omega, show n % 16384 = i by omega, (lo i).2, hw.1, hu', hc.2 i hi, Int.shiftRight_eq_div_pow]
          unfold LIMB_BITS; rfl
        · rw [show n / 16384 = f by omega, show n % 16384 = i by omega, (lo i).1, low25 _ _ (by rw [hm, this]; rfl), hu, hc.2 i hi]
        · exact h2 n lt (by omega)
      · rintro it it' l e ⟨h1, h2⟩
        simp only [limbs_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h1, fun n lt => h2 n lt (by rw [n_val]; omega)⟩
  · rintro it it' l e ⟨h1, h2⟩
    simp only [limbs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
end Refine.MoulinBlock.Engine.Op
