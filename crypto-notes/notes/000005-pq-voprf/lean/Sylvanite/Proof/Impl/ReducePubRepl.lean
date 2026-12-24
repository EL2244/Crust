import Sylvanite.Proof.Impl.ReducePubSet
import Sylvanite.Proof.Impl.ProtoDraw
import Sylvanite.Proof.Math.Cost.SampRepl
/-! publish.rs: the blocks that expand to a given matrix. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Reduce
open Cost Hash Sampler
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

/-- Words `n, …, M - 1` of a stream. -/
def rest (s : ℕ → Word) (M n : ℕ) : List Word := (List.range' n (M - n)).map s

theorem rest_cons (s : ℕ → Word) {M n : ℕ} (h : n < M) : rest s M n = s n :: rest s M (n + 1) := by
  rw [rest, show M - n = M - (n + 1) + 1 by omega, List.range'_succ]; rfl

theorem complete_spec (x : xof.Stream) (out : alloc.vec.Vec U64) (s : ℕ → Word) (M : ℕ)
    (hx : Xof.streamSpec.inv x) (hv : Xof.streamSpec.view x = fun n => s (n + out.val.length))
    (hM : M % 17 = 0) (ho : out.val.length ≤ M) (hb : out.val.length ≤ 2 ^ 18) :
    publish.complete x out ⦃ _ o => o.val.length % 17 = 0 ∧ o.val.length ≤ M ∧
      o.val.length ≤ 2 ^ 18 + 16 ∧
      wordsV o.val ++ rest s M o.val.length = wordsV out.val ++ rest s M out.val.length ⦄ := by
  unfold publish.complete publish.complete_loop
  apply loop.spec_decr_nat (fun (p : xof.Stream × alloc.vec.Vec U64) => 2 ^ 18 + 17 - p.2.val.length)
    (fun p => Xof.streamSpec.inv p.1 ∧ Xof.streamSpec.view p.1 = (fun n => s (n + p.2.val.length)) ∧
      p.2.val.length ≤ (out.val.length + 16) / 17 * 17 ∧
      wordsV p.2.val ++ rest s M p.2.val.length = wordsV out.val ++ rest s M out.val.length)
  · rintro ⟨y, o⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold publish.complete_loop.body
    step as ⟨r, hr⟩
    replace hr : r.val = o.val.length % 17 := by simpa using hr
    split
    · rename_i hc
      have hc : r.val ≠ 0 := by scalar_tac
      step with Xof.streamSpec.word y h1 as ⟨w, y1, hy1, hw, hv1⟩
      step as ⟨o1, ho1⟩
      have l : o1.val.length = o.val.length + 1 := by simp [ho1]
      refine ⟨hy1, ?_, by omega, ?_, by omega⟩
      · rw [hv1, h2, l]; funext n; exact congrArg s (by omega)
      · rw [← h4, rest_cons s (n := o.val.length) (M := M) (by omega), l, ho1]
        simp [wordsV, hw, h2]
    · rename_i hc
      have hc : r.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, by omega, by omega, h4⟩
  · exact ⟨hx, hv, by dsimp only; omega, rfl⟩

theorem replace_spec (h : Ctx.WF cx C) (rho) (e : Usize) (a : Slice U64) (ha : a.val.length = P.N)
    (hq : Bd P.q a.val) :
    publish.replace cx rho e a ⦃ o => o.val.length % 17 = 0 ∧ o.val.length ≤ C.B * 17 ∧
      o.val.length ≤ 2 ^ 18 + 16 ∧
      let s := stream hashFn (tg C.id 0x10 0) (digestV rho) (BitVec.ofNat 64 e.val)
      repl P.q C.qb (a.val.map (·.val)) cap (rest s (C.B * 17) 0) =
        wordsV o.val ++ rest s (C.B * 17) o.val.length ⦄ := by
  obtain ⟨q1, q2, q3⟩ := h.qb
  have hb : cx.rg.zq.bits.val < 64 := by rw [h.bits]; omega
  have hN := h.num.small.1
  have hB := h.num.blocks.1
  unfold publish.replace
  step as ⟨i, hi, _⟩
  have := Challenge.one_le_shift _ hb
  step as ⟨m, hm⟩
  step with tag_spec h as ⟨tw, ht⟩
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx, hv⟩
  have e2 : U64.bv (UScalar.cast .U64 e) = BitVec.ofNat 64 e.val := by
    have e1 : (UScalar.cast .U64 e).val = e.val := by simp
    rw [← e1]; exact (BitVec.ofNat_toNat ..).symm.trans rfl ▸ (BitVec.setWidth_eq _).symm
  rw [ht, e2, show tags.X_A.val = 0x10 by simp [tags.X_A]] at hv
  generalize stream hashFn (tg C.id 0x10 0) (digestV rho) (BitVec.ofNat 64 e.val) = s at hv ⊢
  have hM : C.B * 17 % 17 = 0 ∧ 2 ^ 18 ≤ C.B * 17 := by omega
  generalize C.B * 17 = M at hM ⊢
  clear hB
  have lp : publish.replace_loop cx.s.q a m x (alloc.vec.Vec.new U64) 0#usize 0#usize ⦃ y o =>
      Xof.streamSpec.inv y ∧ Xof.streamSpec.view y = (fun n => s (n + o.val.length)) ∧
      o.val.length ≤ 2 ^ 18 ∧
      repl P.q C.qb (a.val.map (·.val)) cap (rest s M 0) = wordsV o.val ++ rest s M o.val.length ⦄ := by
    unfold publish.replace_loop
    apply loop.spec_decr_nat
      (fun (p : xof.Stream × alloc.vec.Vec U64 × Usize × Usize) => 2 ^ 18 + 1 - p.2.1.val.length)
      (fun p => Xof.streamSpec.inv p.1 ∧
        Xof.streamSpec.view p.1 = (fun n => s (n + p.2.1.val.length)) ∧ p.2.2.1.val ≤ P.N ∧
        p.2.2.2.val ≤ 256 ∧ (p.2.2.1.val = P.N → p.2.2.2.val = 0) ∧
        p.2.1.val.length ≤ p.2.2.1.val * 256 + p.2.2.2.val ∧
        repl P.q C.qb (a.val.map (·.val)) cap (rest s M 0) = wordsV p.2.1.val ++
          repl P.q C.qb ((a.val.drop p.2.2.1.val).map (·.val)) (256 - p.2.2.2.val)
            (rest s M p.2.1.val.length))
    · rintro ⟨y, o, j, t⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
      dsimp only at h1 h2 h3 h4 h5 h6 h7 ⊢
      unfold publish.replace_loop.body
      have tv := Challenge.tries_val
      simp only [bind_tc_ok]
      split
      · rename_i hj
        have hj : j.val < P.N := by scalar_tac
        split
        · rename_i ht
          have ht : t.val < 256 := by scalar_tac
          step with Xof.streamSpec.word y h1 as ⟨w, y1, hy1, hw, hv1⟩
          step as ⟨v, hv2, _⟩
          have hl := Challenge.mask_spec _ hb i m w v hi hm hv2
          rw [h.bits] at hl
          have ws : w.bv = s o.val.length := by simp [hw, h2]
          have hd : a.val.drop j.val = a.val[j.val] :: a.val.drop (j.val + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hd, rest_cons s (n := o.val.length) (by omega), show 256 - t.val = 255 - t.val + 1 by omega,
            List.map_cons, repl, ← ws, ← hl] at h7
          have vw : v.val ≤ w.val := hl.trans_le (Nat.mod_le w.bv.toNat _)
          have nv : ∀ o1 : alloc.vec.Vec U64, o1.val.length = o.val.length + 1 →
              Xof.streamSpec.view y1 = fun n => s (n + o1.val.length) := fun o1 l => by
            rw [hv1, h2, l]; funext n; exact congrArg s (by omega)
          split
          · rename_i hc
            have hc : v.val < P.q := by have := h.num.q; scalar_tac
            have aq : a.val[j.val].val < P.q := Bd_iff.1 hq _ (List.mem_map_of_mem (List.getElem_mem _))
            step as ⟨d, hd1⟩
            step as ⟨u, hu⟩
            have sl : (setLow C.qb a.val[j.val].val w.bv).toNat =
                w.bv.toNat - low C.qb w.bv + a.val[j.val].val := by
              rw [toNat_setLow (bits := C.qb) (by omega) (aq.trans_le q3), low]
              have := Nat.div_add_mod w.bv.toNat (2 ^ C.qb); omega
            have lt := (setLow C.qb a.val[j.val].val w.bv).isLt
            have wn : w.bv.toNat = w.val := rfl
            rw [sl, ← hl, wn] at lt
            have : d.val + u.val ≤ U64.max := by rw [hd1, hu]; scalar_tac
            step as ⟨z, hz⟩
            step as ⟨o1, ho1⟩
            step as ⟨j1, hj1⟩
            have l : o1.val.length = o.val.length + 1 := by simp [ho1]
            refine ⟨hy1, nv o1 l, by omega, by simp, by simp, by simp; omega, ?_, by omega⟩
            have : z.bv = setLow C.qb a.val[j.val].val w.bv :=
              BitVec.eq_of_toNat_eq (by rw [sl, ← hl, wn, ← hd1]; exact hz.trans (by rw [hu]; rfl))
            rw [h7, if_pos hc, l, hj1, ho1, ← this]
            simp [wordsV, cap]
          · rename_i hc
            have hc : ¬ v.val < P.q := by have := h.num.q; scalar_tac
            step as ⟨o1, ho1⟩
            step as ⟨t1, ht1⟩
            have l : o1.val.length = o.val.length + 1 := by simp [ho1]
            refine ⟨hy1, nv o1 l, h3, by omega, by omega, by omega, ?_, by omega⟩
            rw [h7, if_neg hc, l, ht1, ho1, hd, show 256 - (t.val + 1) = 255 - t.val by omega]
            simp [wordsV]
        · rename_i ht
          have ht : t.val = 256 := by scalar_tac
          rw [ht, Nat.sub_self, repl_zero] at h7
          exact (WP.spec_ok _).2 ⟨h1, h2, by omega, h7⟩
      · rename_i hj
        have hj : j.val = P.N := by scalar_tac
        rw [List.drop_of_length_le (by omega), List.map_nil, repl_nil] at h7
        exact (WP.spec_ok _).2 ⟨h1, h2, by omega, h7⟩
    · exact ⟨hx, by simpa using hv, by simp, by simp, by simp, by simp, by simp [wordsV, cap]⟩
  step with lp as ⟨y, o, h1, h2, h3, h4⟩
  step with complete_spec y o s M h1 h2 hM.1 (by omega) h3 as ⟨_, o1, k1, k2, k3, k4⟩
  exact ⟨k1, k2, k3, h4.trans k4.symm⟩

end Sylvanite.Impl.Reduce
