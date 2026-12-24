import Sylvanite.TCB.Traces.Decl
import Meta.Decl
import Meta.Instrument
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Impl.NizkDecsBase
/-! The uniform samplers declassify which words they reject. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.LeakCode
open Leak hiding Word
open Sampler Impl Impl.Challenge

theorem triesL_run {α} (f : Word → Option α) (t : ℕ) (s : ℕ → Word) :
    (((triesL f t).run s).1.2, ((triesL f t).run s).2) = (tries f t).run s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [triesL, tries, run, run]
    cases f (s 0) with
    | some a => rfl
    | none => dsimp only; rw [run_bind', ← ih]; rfl

theorem triesL_step {α} (f : Word → Option α) (t : ℕ) (ht : t < 256) (s : ℕ → Word) :
    ((triesL f (256 - t)).run s).1.1 = match f (s 0) with
      | some _ => [[1]]
      | none => [0] :: ((triesL f (256 - (t + 1))).run fun n => s (n + 1)).1.1 := by
  rw [show 256 - t = 256 - (t + 1) + 1 by omega, triesL, run]
  cases f (s 0) with
  | some a => rfl
  | none => dsimp only; rw [run_bind']; rfl

theorem manyL_succ {α} (p : Sampler (Words × Option α)) (n : ℕ) (s : ℕ → Word) :
    ((manyL p (n + 1)).run s).1.1 = (p.run s).1.1 ++
      if (p.run s).1.2.isSome then ((manyL p n).run (p.run s).2).1.1 else [] := by
  rw [manyL, run_bind']
  rcases (p.run s).1 with ⟨l, _ | a⟩
  · simp [run]
  · dsimp only; rw [run_bind']; rfl

variable {X : Type} {inst : xof.Xof X} (S : XofSpec inst)

theorem uniform_dec (x : X) (q : U64) (bits : U32) (hb : bits.val < 64) (hx : S.inv x) :
    Of.sylvanite_core.transcript.uniform.dec inst x q bits ⦃ d =>
      d = ((uniformL q.val bits.val).run (S.view x)).1.1 ⦄ := by
  unfold Of.sylvanite_core.transcript.uniform.dec
  step as ⟨i, hi, _⟩
  have := one_le_shift bits hb
  step as ⟨m, hm⟩
  unfold Of.sylvanite_core.transcript.uniform_loop.dec
  apply Dec.loop_spec (fun (p : X × Option U64 × Usize) => 256 - p.2.2.val)
    (fun p => S.inv p.1 ∧ p.2.2.val ≤ 256)
    (fun p => ((triesL (fun w => if low bits.val w < q.val then some (low bits.val w) else none)
      (256 - p.2.2.val)).run (S.view p.1)).1.1)
  · rintro ⟨y, r, t⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold Of.sylvanite_core.transcript.uniform_loop.body.dec transcript.uniform_loop.body
    have ht := tries_val
    split
    · obtain ⟨⟨w, y1⟩, e, hy1, hw, hv⟩ := WP.spec_imp_exists (S.word y h1)
      have hlt : t.val < 256 := by scalar_tac
      have hl := mask_spec bits hb i m w (w &&& m) hi hm rfl
      simp only [e, bind_tc_ok, uncurry_apply_pair, lift, sylvanite_ct.public_bool, WP.spec_ok]
      rw [triesL_step _ _ hlt, ← hw, ← hl, ← hv]
      split
      · rename_i hq
        have hq' : (w &&& m).val < q.val := of_decide_eq_true hq
        simp only [WP.spec_ok]
        rw [if_pos hq', hq, ht]
        exact ⟨⟨hy1, le_rfl⟩, by omega, rfl⟩
      · rename_i hq
        have hq' : ¬ (w &&& m).val < q.val := fun h => hq (decide_eq_true h)
        step as ⟨t1, ht1⟩
        rw [if_neg hq', Bool.eq_false_iff.2 hq, ht1]
        exact ⟨hy1, by omega, by omega, rfl⟩
    · have : t.val = 256 := by scalar_tac
      simp only [WP.spec_ok, this]; rfl
  · exact ⟨hx, by simp⟩

theorem uniform_fill_dec (x : X) (q : U64) (bits : U32) (out : Slice U64) (hb : bits.val < 64)
    (hx : S.inv x) :
    Of.sylvanite_core.transcript.uniform_fill.dec inst x q bits out ⦃ d =>
      d = rejects q.val bits.val out.length (S.view x) ⦄ := by
  unfold Of.sylvanite_core.transcript.uniform_fill.dec Of.sylvanite_core.transcript.uniform_fill_loop.dec
  apply Dec.loop_spec (fun (p : X × Slice U64 × Bool × Usize) => out.length - p.2.2.2.val)
    (fun p => S.inv p.1 ∧ p.2.1.length = out.length ∧ p.2.2.2.val ≤ out.length)
    (fun p => rejects q.val bits.val (out.length - p.2.2.2.val) (S.view p.1))
  · rintro ⟨y, o, b, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold Of.sylvanite_core.transcript.uniform_fill_loop.body.dec transcript.uniform_fill_loop.body
    dsimp only
    split
    · have hlt : i.val < out.length := by scalar_tac
      apply WP.spec_mono (uniform_dec S y q bits hb h1)
      rintro _ rfl
      have hu := uniform_spec S y q bits hb h1
      step with hu as ⟨r, y1, hy1, hr⟩
      rw [uniform, ← triesL_run, Prod.mk.injEq] at hr
      have key : rejects q.val bits.val (out.length - i.val) (S.view y) =
          ((uniformL q.val bits.val).run (S.view y)).1.1 ++
            if r.isSome then rejects q.val bits.val (out.length - (i.val + 1)) (S.view y1) else [] := by
        rw [show out.length - i.val = out.length - (i.val + 1) + 1 by omega, rejects, manyL_succ, uniformL, hr.1, hr.2,
          Option.isSome_map]; rfl
      rw [key]
      cases r with
      | none =>
        simp only [WP.spec_ok]
        refine ⟨hy1, h2, by simp [h2], by simp [h2]; omega, ?_⟩
        simp [h2, rejects, manyL]
      | some v =>
        dsimp only
        step as ⟨s, hs⟩
        step as ⟨i1, hi1⟩
        subst hs
        refine ⟨hy1, by simpa using h2, by omega, by omega, ?_⟩
        rw [hi1]; rfl
    · have : i.val = out.length := by scalar_tac
      simp only [WP.spec_ok, this, Nat.sub_self]; rfl
  · exact ⟨hx, rfl, by simp⟩

open Nizk Hash in
theorem uniform_vec_dec {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪] {q : ℕ} {z : zq.Zq} (h : Zq.WF z q) (t : U64) (s : Array U64 num(digestWords)#usize) (n : Usize) :
    Of.sylvanite_core.nizk_decs.uniform_vec.dec z t s n ⦃ d =>
      d = rejects q z.bits.val n.val (stream hashFn t.bv (digestV s) 0) ⦄ := by
  unfold Of.sylvanite_core.nizk_decs.uniform_vec.dec
  have hb := h.bits
  step as ⟨x, hx, hv⟩
  step with zeros_spec as ⟨o, ho, ho0⟩
  step with deref_mut_spec as ⟨sl, back, h1, h2⟩
  apply WP.spec_mono (uniform_fill_dec Xof.streamSpec x _ _ sl (by omega) hx)
  rintro _ rfl
  have hl : sl.length = n.val := by simp only [Slice.length, h1]; exact ho
  rw [hl, hv, h.q_eq]; rfl

end Sylvanite.LeakCode
