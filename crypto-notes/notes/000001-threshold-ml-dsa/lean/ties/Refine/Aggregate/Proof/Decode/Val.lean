import Refine.Aggregate.Proof.Load.Form
import Rust.AggregateVerify.Funs.TableDecode
open Aggregate.Iop.Fidelity Aggregate.Iop.Fields Refine.Aggregate.Field Refine.Aggregate.Packed Refine.Aggregate.Packed.Dec aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify Aggregate.Iop Aggregate.Iop.Fidelity

abbrev lim (e : field.E 4#usize) : Tie.Limbs := Chk.limbsOf e

theorem wd_nat (x : ℕ) : Fidelity.wd x.toUInt64 = word x := by
  rw [Fidelity.wd, ← word_mod x]; rfl

theorem emb_lim (e : field.E 4#usize) : emb (Tie.valQ (lim e)) = toE4 e := emb_of4 _ _ _ _

theorem limbs_lim (e : field.E 4#usize) : Dec.limbsOf (Tie.valQ (lim e)) = lim e := by
  have h (x : U64) : x.val.toUInt64.toNat = x.val := Nat.mod_eq_of_lt x.hBounds
  simp only [Dec.limbsOf, Tie.valQ, Q.of4, lim, Chk.limbsOf, h]

theorem lim_of_emb {e : field.E 4#usize} {p : Q} (h : toE4 e = emb p) : lim e = Dec.limbsOf p := by
  rw [← limbs_lim, emb_injective ((emb_lim e).trans h)]

theorem lim_val {e : field.E 4#usize} {a b c d : U64} (h : e.val = [a, b, c, d]) :
    lim e = (a.val, b.val, c.val, d.val) := by simp [lim, Chk.limbsOf, h]

theorem kmul_nat (a b : U64) : field.kmul a b ⦃ r => r.val = kmulN a.val b.val ⦄ :=
  spec_mono (kmul_spec a b) fun r h => by
    refine word_injOn r.hBounds (UInt64.toNat_lt _) ?_
    have := wd_kmul a.val.toUInt64 b.val.toUInt64
    rw [wd_nat, wd_nat] at this
    exact h.trans this.symm

theorem mul_lim (a b : field.E 4#usize) :
    field.E.Insts.CoreOpsArithMulEE.mul a b ⦃ e => lim e = mulL (lim a) (lim b) ⦄ :=
  spec_mono (E_mul_spec a b) fun e h => lim_of_emb (by rw [emb_mul, emb_lim, emb_lim, h])

theorem mul_k_lim (a : field.E 4#usize) (k : U64) : field.E.mul_k a k ⦃ e => lim e = mulK (lim a) k.val ⦄ :=
  spec_mono (E_mul_k_spec a k) fun e h => lim_of_emb (by rw [emb_k, emb_lim, wd_nat, h]; rfl)

theorem one_lim : field.E.ONE 4#usize ⦃ e => lim e = (1, 0, 0, 0) ⦄ :=
  spec_mono E_ONE_spec fun e h => lim_of_emb (p := 1) (by rw [emb_one, h])

theorem lim_set (e z : field.E 4#usize) (hz : z.val = [0#u64, 0#u64, 0#u64, 0#u64]) (i : ℕ) (h : i < 4) (x : U64)
    (he : e.val = z.val.set i x) : lim e = atLimb i x.val := by
  rw [hz] at he
  interval_cases i <;> simp [lim_val he, atLimb]

theorem basis_lim (i : Usize) (h : i.val < 4) : field.E.basis 4#usize i ⦃ e => lim e = atLimb i.val 1 ⦄ := by
  unfold field.E.basis
  step as ⟨r, _, hr⟩
  step as ⟨e, he⟩
  exact lim_set _ r hr _ h 1#u64 (by simp [he])

theorem bit_word (k : ℕ) (h : k < 64) : 1 <<< k % U64.size = 2 ^ k := by
  rw [Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by omega) h)

@[step] theorem frob_inv_spec (x : U64) (a : U32) (h : a.val ≤ 64) : frob_inv x a ⦃ r => r.val = frobInv x.val a.val ⦄ := by
  unfold frob_inv frob_inv_loop
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨n, hn⟩
  have hn : n.val = (64 - a.val) % 64 := by simp [hn, hj, hi]
  refine iter_loop (fun y : U64 => y.val) (fun _ y => kmulN y y) (fun _ _ => True) (by simp) trivial ?_ ?_
  · intro i it it' s _ _ e _
    unfold frob_inv_loop.body
    simp only [e, bind_tc_ok]
    step with kmul_nat
    assumption
  · intro it s e _ h
    unfold frob_inv_loop.body
    simpa [e, frobInv, hn] using h

def pairs (l : List (U64 × U64)) : _root_.Array (ℕ × ℕ) := (l.map fun x => (x.1.val, x.2.val)).toArray

@[step] theorem eliminate_spec (pv : Array (U64 × U64) 64#usize) (x p : U64) : table.decode.eliminate pv x p ⦃ a b =>
    (a.val, b.val) = Dec.eliminate (pairs pv.val) x.val p.val ⦄ := by
  unfold table.decode.eliminate eliminate_loop Dec.eliminate
  refine iter_loop (fun y : U64 × U64 => (y.1.val, y.2.val)) _ (fun _ _ => True) (by simp) trivial ?_
    fun it s e _ h => by unfold eliminate_loop.body; simp only [e, bind_tc_ok, spec_ok]; exact ⟨_, rfl, h⟩
  rintro k it it' ⟨x, p⟩ _ hk e _
  unfold eliminate_loop.body
  simp only [e, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have h2 : i2.val = x.val / 2 ^ (63 - k.val) % 2 := by simp [h2, h1, hi, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  split
  · have : x.val / 2 ^ (63 - k.val) % 2 = 1 := by scalar_tac
    step as ⟨i3, h3⟩
    obtain ⟨⟨bv, bp⟩, eb, hb⟩ := spec_imp_exists (Array.index_usize_spec pv i3 (by simp; omega))
    simp only [eb, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v1, hv⟩
    step as ⟨p1, hp⟩
    have hl : 63 - k.val < pv.val.length := by simp; omega
    simp only [h3] at hb
    simp [this, pairs, List.getElem?_eq_getElem hl, ← hb, hv, hp]
  · have : ¬ x.val / 2 ^ (63 - k.val) % 2 = 1 := by scalar_tac
    simp [this]

@[step] theorem top_bit_spec (x : U64) : top_bit x ⦃ k => k.val ≤ 63 ∧ k.val = topBit x.val 63 ⦄ := by
  unfold top_bit top_bit_loop
  refine loop.spec_decr_nat (fun k => k.val) (fun k => k.val ≤ 63 ∧ topBit x.val k.val = topBit x.val 63) _ _ _ ?_
    (by simp)
  intro k ⟨h1, h2⟩
  unfold top_bit_loop.body
  split
  · obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by scalar_tac⟩
    step as ⟨i, hi⟩
    rw [Nat.shiftRight_eq_div_pow] at hi
    rw [hj, topBit, ← hj, ← hi] at h2
    split
    · step as ⟨k1, hk1⟩
      rw [if_pos (by scalar_tac)] at h2
      exact ⟨by omega, by rw [← h2]; congr 1; omega, by omega⟩
    · rw [if_neg (by scalar_tac)] at h2
      simp only [spec_ok]; exact ⟨h1, h2⟩
  · have : k.val = 0 := by scalar_tac
    rw [this, topBit] at h2
    simp [this, ← h2]

@[step] theorem cantor_spec : cantor_basis ⦃ b => nats b.val = cantor ⦄ := by
  unfold cantor_basis
  have h0 : cantor_basis_loop0 ⟨1#usize, 64#usize⟩ (Array.repeat 64#usize (0#u64, 0#u64)) ⦃ p => pairs p.val = pivots ⦄ := by
    unfold cantor_basis_loop0
    refine iter_loop (fun y : Array (U64 × U64) 64#usize => pairs y.val) pivotStep (fun _ _ => True) (by simp) trivial ?_ ?_
    · intro j it it' s _ hj e _
      unfold cantor_basis_loop0.body
      simp only [e, bind_tc_ok]
      step as ⟨x, hx⟩
      rw [bit_word _ (by scalar_tac)] at hx
      step with kmul_nat as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      step as ⟨a, b, hab⟩
      step as ⟨t, t1, t2⟩
      step as ⟨q, hq⟩
      have h1 : i1.val = kmulN (2 ^ j.val) (2 ^ j.val) ^^^ 2 ^ j.val := by simp [h1, hi, hx]
      rw [h1, hx] at hab
      simp only [pivotStep, ← hab, ← t2]
      simp [pairs, hq, List.map_set]
    · intro it s e _ h
      unfold cantor_basis_loop0.body
      simp only [e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h.trans (by rw [pivots]; congr 1)⟩
  step with h0 as ⟨pv, hpv⟩
  unfold cantor_basis_loop1
  refine iter_loop (fun y : Array U64 64#usize => nats y.val) (Dec.cantorStep pivots) (fun _ _ => True) (by simp) trivial ?_ ?_
  · intro j it it' s h1 hj e _
    unfold cantor_basis_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨a, b, hab⟩
    step as ⟨q, hq⟩
    have hl : j.val - 1 < s.val.length := by scalar_tac
    simp only [hi1] at hi2
    rw [hpv, hi2] at hab
    simp only [Dec.cantorStep, nats_getD _ _ hl]
    rw [← hab, hq, Array.set_val_eq, nats_set]
  · intro it s e _ h
    unfold cantor_basis_loop1.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.trans (by rw [cantor]; congr 1)⟩

end Refine.Aggregate.Load.Dec
