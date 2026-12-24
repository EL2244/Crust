import Sylvanite.Gen.Reduce.Draw
import Sylvanite.Proof.Impl.ProtoDraw
import Sylvanite.Proof.Math.Cost.Samp
/-! code/reduce, draw.rs: uniform values and CBD(2) matrices from given words. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix

namespace Sylvanite.Impl.Reduce
open Params Spec.Sample Cost
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

/-- The words of `c` from `o` on, then zeros. -/
def tape (c : List U64) (o : ℕ) : ℕ → Word := fun n => (wordsV c).getD (o + n) 0

theorem tape_shift (c o n) : (fun i => tape c o (i + n)) = tape c (o + n) := by
  funext i; simp only [tape]; congr 1; ring

theorem words_tape {c : List U64} {o n : ℕ} (h : o + n ≤ c.length) :
    (List.ofFn fun i : Fin n => tape c o i) = wordsV (c.slice o (o + n)) := by
  refine List.ext_getElem (by simp [wordsV, List.slice]; omega) fun i h1 h2 => ?_
  simp only [List.length_ofFn] at h1
  simp [tape, wordsV, List.slice, List.getElem?_eq_getElem (show o + i < c.length by omega)]

/-- Value `e` of `modS`, and ring element `e` of `unifS`. -/
def modAt (q : ℕ) (s : ℕ → Word) (e : ℕ) : ZMod q := (wide (List.ofFn fun i : Fin 5 => s (e * 5 + i)) : ℕ)
noncomputable def eltAt (P : Params) (s : ℕ → Word) (e : ℕ) : P.Rq :=
  Neg.ofCoeff fun u => modAt P.q s (e * P.N + u)

theorem run_modS (q n s) : (modS q n).run s = (fun e : Fin n => modAt q s e, fun i => s (i + n * 5)) := by
  rw [modS, Sampler.run_bind, Sampler.run_words, Sampler.run_pure]
  congr 1; funext e
  have := e.2
  unfold modAt
  congr 2
  exact List.ext_getElem (by simp; omega) fun i h1 h2 => by
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

theorem run_unifS (n s e) (h : e < n) : ((unifS P n).run s).1 e = eltAt P s e := by
  rw [unifS, Sampler.run_bind, run_modS, Sampler.run_pure]
  simp only [dif_pos h, eltAt, fin_prod_val']

theorem eltAt_shift (c o a e) : eltAt P (tape c (o + 5 * a * P.N)) e = eltAt P (tape c o) (a + e) := by
  unfold eltAt modAt tape
  congr 1; funext u; congr 3; funext i; congr 1; ring

theorem wide_spec (q : U64) (c : Slice U64) (o : Usize) (hq : 0 < q.val) (h : o.val + 5 ≤ c.length) :
    draw.wide q c o ⦃ r => r.val < q.val ∧ (r.val : ZMod q.val) = modAt q.val (tape c.val o.val) 0 ⦄ := by
  unfold draw.wide
  have L : draw.wide_loop q c o 0#u128 draw.WIDE ⦃ r => r.val < q.val ∧
      (r.val : ZMod q.val) = (wide ((wordsV (c.val.slice o.val (o.val + 5))).drop 0) : ℕ) ⦄ := by
    unfold draw.wide_loop
    have hl : (wordsV (c.val.slice o.val (o.val + 5))).length = 5 := by
      simp [wordsV, List.slice]; scalar_tac
    apply loop.spec_decr_nat (fun p : U128 × Usize => p.2.val)
      (fun p => p.2.val ≤ 5 ∧ p.1.val < q.val ∧
        (p.1.val : ZMod q.val) = (wide ((wordsV (c.val.slice o.val (o.val + 5))).drop p.2.val) : ℕ))
    · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold draw.wide_loop.body
      split
      · step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        have hr : i2.val = r.val * 2 ^ 64 := by
          rw [e2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; scalar_tac
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        simp only [lift, bind_tc_ok]
        have c1 : (UScalar.cast .U128 i4).val = i4.val := by simp
        have c2 : (UScalar.cast .U128 q).val = q.val := by simp
        step as ⟨i6, e6⟩
        step as ⟨r1, e7⟩
        rw [c2] at e7
        refine ⟨by omega, e7 ▸ Nat.mod_lt _ hq, ?_, by omega⟩
        rw [List.drop_eq_getElem_cons (by omega), show i1.val + 1 = i.val by omega, wide,
          List.foldr_cons, ← wide, e7, ZMod.natCast_mod, e6, hr, c1, e4]
        push_cast
        rw [h3]
        simp [wordsV, List.slice, e3]; ring
      · have : i.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨h2, this ▸ h3⟩
    · have : draw.WIDE.val = 5 := by simp [draw.WIDE]
      exact ⟨this.le, hq, by rw [this, List.drop_of_length_le hl.le]; rfl⟩
  step with L as ⟨r, h1, h2⟩
  have : (UScalar.cast .U64 r).val = r.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac
  rw [this]
  refine ⟨h1, h2.trans ?_⟩
  rw [List.drop_zero, ← words_tape h, modAt]; simp

theorem uniform_spec (q : U64) (n : Usize) (c : Slice U64) (o : Usize) (hq : 0 < q.val)
    (h : o.val + n.val * 5 ≤ c.length) :
    draw.uniform q n c o ⦃ r => r.val.length = n.val ∧ Bd q.val r.val ∧
      ∀ e < n.val, vw q.val r.val e = modAt q.val (tape c.val o.val) e ⦄ := by
  unfold draw.uniform draw.uniform_loop
  have hw : draw.WIDE.val = 5 := by simp [draw.WIDE]
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ Blocks q.val 1 p.2.val p.1.val
      fun e _ => modAt q.val (tape c.val o.val) e)
  · rintro ⟨x, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold draw.uniform_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with wide_spec q c i2 hq (by rw [hw] at e1; omega) as ⟨y, y1, y2⟩
      have := h2.len
      step as ⟨x1, e3⟩
      step as ⟨i4, e4⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [e3, e4]
      refine h2.append rfl (Bd_iff'.2 (by simpa using y1)) fun u hu => ?_
      obtain rfl : u = 0 := by omega
      refine Eq.trans y2 ?_
      unfold modAt tape
      congr 3; funext j; congr 1; rw [e2, e1, hw]; ring
    · have : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at h2
      exact ⟨by simpa using h2.len, h2.red, fun e he => by simpa using h2.eq e he 0 one_pos⟩
  · exact ⟨by simp, Blocks.nil _ _ _⟩

theorem uniform_ring_spec (h : Ctx.WF cx C) (count : Usize) (c : Slice U64) (o : Usize) {k : ℕ}
    (hk : count.val = k) (hc : o.val + 5 * k * P.N ≤ c.length) :
    draw.uniform_ring cx count c o ⦃ r =>
      Vals h.rg r.val fun i : Fin k => eltAt P (tape c.val o.val) i ⦄ := by
  unfold draw.uniform_ring
  have hd := h.num.deg
  have : 5 * (count.val * cx.s.deg.val) = 5 * k * P.N := by rw [hk, hd]; ring
  step as ⟨n, hn⟩
  step with uniform_spec cx.s.q n c o (h.num.q ▸ h.rg.prime.pos) (by omega) as ⟨v, v1, v2, v3⟩
  rw [h.num.q] at v2 v3
  rw [hk, hd] at hn
  refine ntt_of_spec h.rg _ ?_
  rw [deref_val]
  refine ⟨v1.trans hn, v2, fun i => ?_⟩
  unfold cf eltAt blk
  congr 1; funext u
  exact v3 _ (hn ▸ idx_lt i u)

theorem small_words_spec (h : Ctx.WF cx C) (count : Usize) {k : ℕ} (hk : count.val = k)
    (hb : k ≤ 512) : draw.small_words cx count ⦃ r => r.val = (k * P.N + 15) / 16 ∧ r.val ≤ 2 ^ 15 ⦄ := by
  unfold draw.small_words
  have hd := h.num.deg
  have : count.val * cx.s.deg.val ≤ 512 * 1024 := Nat.mul_le_mul (by omega) (hd ▸ h.num.small.1)
  step as ⟨n, hn⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [← hk, ← hd]; omega

theorem run_cbdS (r : ℕ) {κ : Type} {c : ℕ} (ix : κ ≃ Fin c) (l o) :
    ((cbdS P r ix).run (tape l o)).2 = tape l (o + (r * c * P.N + 15) / 16) := by
  rw [cbdS, Sampler.run_bind, Sampler.run_words, Sampler.run_pure]; exact tape_shift ..

theorem small_spec (h : Ctx.WF cx C) (count : Usize) (w : Slice U64) (o : Usize) {r c : ℕ} {κ : Type}
    (ix : κ ≃ Fin c) (hc : count.val = r * c) (hb : r * c ≤ 512)
    (hw : o.val + (r * c * P.N + 15) / 16 ≤ w.length) :
    draw.small cx count w o ⦃ x => MatVals h.rg x.val fun i j =>
      P.red (((cbdS P r ix).run (tape w.val o.val)).1 i (ix.symm j)) ⦄ := by
  unfold draw.small
  have hd := h.num.deg
  have : count.val * cx.s.deg.val ≤ 512 * 1024 := Nat.mul_le_mul (by omega) (hd ▸ h.num.small.1)
  step as ⟨n, hn⟩
  step as ⟨a, ha, ha'⟩
  step with small_words_spec h count hc hb as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2⟩
  step as ⟨s0, hs0, hl0⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have al : a.slice.length = n.val := ha'
  rw [hc, hd] at hn
  have := Sample.cbd2_spec s0 a.slice (by simp only [Slice.length] at *; omega)
  step with this as ⟨s, hs1, hs2⟩
  rw [al, hs0, hi2, hi1, show List.map _ _ = wordsV _ from rfl, ← words_tape hw, hn] at hs2
  have sl : s.val.length = r * c * P.N := hs1.trans (al.trans hn)
  have I : ICoefs2 P.N (alloc.vec.Vec.deref ⟨s⟩).val fun (i : Fin r) (j : Fin c) =>
      ((cbdS P r ix).run (tape w.val o.val)).1 i (ix.symm j) := by
    rw [deref_val]
    refine ⟨sl, fun i j => ?_⟩
    simp only [cbdS, Sampler.run_bind, Sampler.run_words, Sampler.run_pure, Consts.elt,
      Matrix.of_apply, Equiv.apply_symm_apply]
    congr 1; funext u
    rw [← hs2]
    have : (i * c + j) * P.N + u < s.val.length := by
      rw [sl]; exact idx_lt (⟨_, idx_lt i j⟩ : Fin (r * c)) u
    show gi s.val _ = _
    simp [gi, this]
  apply WP.spec_mono (to_ntt_spec h.rg _ (icoefs2_iff.1 I))
  intro o ho
  exact matVals_iff.2 ho

end Sylvanite.Impl.Reduce
