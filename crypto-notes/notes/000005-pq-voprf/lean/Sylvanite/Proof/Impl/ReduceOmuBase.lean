import Sylvanite.Proof.Impl.ReduceOmuMain
import Sylvanite.Proof.Impl.ReduceOmuTime
import Sylvanite.Proof.Leak.Bound.Oracle
/-! From bounds on single calls to the hypotheses of `machines_solve` and `machines_run`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
set_option linter.unusedSectionVars false

namespace Sylvanite.Impl
open Params Cost Nizk Consts Seeding Final Leak Leak.Bound

/-- What a forger may do: `t` ticks, `qH`, `qE`, `qV` calls and `l` bytes. -/
structure Limits {S : Suite} (o : S.H.Out → Bytes) (A : Forger S) (t qH qE qV l : ℕ) : Prop where
  ticks : ∀ pk, Ticks (A pk) t
  hash : ∀ pk, Model.Hashes (A pk) qH
  eval : ∀ pk, Model.Calls (A pk) WOQ.wE qE
  check : ∀ pk, Model.Calls (A pk) WOQ.wV qV
  writes : ∀ pk, (omuCodec o).Writes (omuOut o) (A pk) l
  few : qE < 2 ^ 64

theorem Limits.bounded {S : Suite} {o} {A : Forger S} {t qH qE qV l} (h : Limits o A t qH qE qV l) :
    (eraseW (settled A)).Bounded qH qE qV := fun pk =>
  ⟨(erase_hashes ((h.hash pk).map _)).mono_weight (by rintro (_ | _) <;> exact le_rfl),
    (erase_calls ((h.eval pk).map _)).mono_weight (by rintro (_ | _) <;> exact le_rfl),
    (erase_calls ((h.check pk).map _)).mono_weight (by rintro (_ | _) <;> exact le_rfl)⟩

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  (F : Links wf h f) {nc : Usize} (cs : Array U64 nc) (bits : U32)

include F in
theorem try_ok (O) (w : Slice U64) (l : w.length = num(digestWords)) :
    ∃ r, @publish.try_key (Hasher.oracle O) cx w = .ok r :=
  letI := Hashing.oracle O
  (WP.spec_imp_exists (Reduce.try_key_spec (F.env O)
    ⟨0, by rw [show (F.env O).S.P.keyTries = 256 from wf.num.tries.2]; decide⟩ rfl w l)).imp fun _ => And.left

include F in
theorem tryOk_of {p : _ → Bool → Prop} {k : Bound.Cost}
    (hb : ∀ O w, @B Wt.steps _ (@publish.try_key (Hasher.oracle O) cx w)
      (@Of.sylvanite_reduce.publish.try_key.tr (Hasher.oracle O) oracleTr cx w) (p O) k)
    (hk : k.s ≤ 2 ^ 40 ∧ k.h ≤ 2 ^ 33 ∧ k.b ≤ 2 ^ 39 ∧ k.a < 2 ^ 31) : TryOk cx (2 ^ 40) (2 ^ 33) (2 ^ 39) := by
  refine ⟨fun w l O => ?_, fun w l O => ?_, le_rfl⟩ <;> obtain ⟨r, e⟩ := try_ok F O w l
  · rw [tryCode, code_val e]; rfl
  · have := ((hb O w).within e).2
    exact ⟨this.steps.trans hk.1, this.calls.trans hk.2.1, this.bytes.trans hk.2.2.1,
      fun x hx => (this.each x hx).trans_lt hk.2.2.2⟩

theorem frontOk_of {cf x n g} (hK : KeyOk wf cf x n g) {p q} {k k' : Bound.Cost}
    (h1 : @B Wt.steps _ (omu.key_words cf cx) (Of.sylvanite_reduce.omu.key_words.tr cf cx) p k)
    (h2 : ∀ xv w : Slice U64, xv.val.length ≤ 1048576 → w.val.length ≤ 8388608 →
      @B Wt.steps _ (omu.key cf cx xv w) (Of.sylvanite_reduce.omu.key.tr cf cx xv w) q k')
    (hk : k.s ≤ 2 ^ 33 ∧ k.h = 0 ∧ k'.s ≤ 2 ^ 33 ∧ k'.h = 0) (hx : x.length ≤ 2 ^ 20) (hn : n ≤ 2 ^ 23) :
    FrontOk cx cf x n (2 ^ 33) := by
  refine ⟨?_, fun xv w e l => ?_⟩
  · obtain ⟨i, e, -⟩ := WP.spec_imp_exists hK.words
    have := (h1.within e).2
    exact ⟨this.steps.trans hk.1, List.eq_nil_of_length_eq_zero (by have := this.calls; omega)⟩
  · obtain ⟨i, e', -⟩ := WP.spec_imp_exists (hK.key xv w e l)
    have := ((h2 xv w (by simpa [e] using hx) (by have : w.val.length = n := l; omega)).within e').2
    exact ⟨this.steps.trans hk.2.2.1, List.eq_nil_of_length_eq_zero (by have := this.calls; omega)⟩

variable (P) in
/-- The steps after the attempts, with `n` words of coins for the key proof. -/
def backCost (B : Budget) (n t qH qE qV l : ℕ) : ℕ :=
  B.start 1 697 2642 n + (B.calls 1 697 2642 1 (P.nMain + P.nChk) t qH qE qV l +
    B.out 1 697 2642 1 P.nMain qE (l / num(digestBytes + 2)) l)

theorem backs_of {cf X RX dec enc B} {A : Forger (C.full c kc)} {t qH qE qV l}
    (hA : Limits (S := C.full c kc) encD A t qH qE qV l) (ok : ConfOk (kc := kc) cf)
    (hX : Fields (X := X) (RX := RX) cf dec enc P) (hB : ∀ k₀ k₁ M mat, F.Within cf k₀ k₁ M mat B) :
    Backs wf F cf dec enc A (backCost P B (partsOf C c kc cf).sizes.sum t qH qE qV l)
      ((2 * P.nMain + P.nChk) * qE + qV + 1) :=
  have k := fun {w u α β a} (hw : Weight w u α β a) {Φ} => back_cost hw hX ok hB hA.few hA.ticks hA.hash hA.eval
    hA.check hA.writes (Φ := Φ)
  ⟨k weight_time le_rfl, k weight_fit (B.free ..), k weight_plain (B.free ..),
    k weight_calls ((B.count ..).trans (le_of_eq (by ring))), fun _ _ _ _ => (hB ..).pubFine,
    fun k k₀ k₁ => (hB k₀ k₁ 0 ⟨0, 0, 0⟩).fine k⟩

/-- The bounds on single calls, for all kinds and columns. -/
structure CodeOk (B : Budget) : Prop where
  q : P.q ≤ 2 ^ 64
  coins : colBW P ≤ 2 ^ 23 ∧ colUVW P ≤ 2 ^ 23 ∧ uniKeyW P ≤ 2 ^ 23
  conf : ∀ k col, ConfOk (kc := kc) (confOf cs bits k col)
  attempt : TryOk cx (2 ^ 40) (2 ^ 33) (2 ^ 39)
  front : ∀ {cf x n g}, KeyOk wf cf x n g → x.length ≤ 2 ^ 20 → n ≤ 2 ^ 23 → FrontOk cx cf x n (2 ^ 33)
  within : ∀ k col k₀ k₁ M mat, F.Within (confOf cs bits k col) k₀ k₁ M mat B

variable {F cs bits} {B : Budget} (hC : CodeOk F cs bits B) {A : Forger (C.full c kc)} {t qH qE qV l : ℕ}
  (hA : Limits (S := C.full c kc) encD A t qH qE qV l)

variable (C c kc cs) in
/-- The words of coins for the key proof. -/
noncomputable abbrev pubCoins : ℕ := (partsOf C c kc (confOf cs 0#u32 0 0)).sizes.sum

theorem pubCoins_eq (k col) : (partsOf C c kc (confOf cs bits k col)).sizes.sum = pubCoins C c kc cs := by
  simp only [pubCoins, partsOf, Consts.parts, show (confOf cs bits k col).cs = (confOf cs 0#u32 0 0).cs from rfl]

include hC hA in
theorem CodeOk.sized : OmuSized F A cs bits (2 ^ 33) (2 ^ 40) (2 ^ 33) (2 ^ 39)
    (backCost P B (pubCoins C c kc cs) t qH qE qV l) ((2 * P.nMain + P.nChk) * qE + qV + 1) :=
  ⟨hC.q, hC.coins, hC.conf, hC.attempt, hC.front,
    fun k hk i => by
      rw [← pubCoins_eq (bits := bits) k i]
      exact backs_of F hA (hC.conf k i)
        (fun h => absurd h (by rw [confOf_kind _ _ _ (by omega)]; omega)) (hC.within k i),
    by
      rw [← pubCoins_eq (bits := bits) 2 0]
      exact backs_of F hA (hC.conf 2 0) (fun _ x => ⟨x, congrArg some (dec_encF wf x), fun r => ⟨r, rfl⟩⟩)
        (hC.within 2 0)⟩

/-- A bound on the steps that is linear in the forger's limits. -/
theorem cost_le {n c₀ c₁ cH cE cV}
    (h₀ : frontCost (2 ^ 20) (2 ^ 23) (2 ^ 33) (2 ^ 40) (2 ^ 33) (2 ^ 39) + B.start 1 697 2642 n +
      2 * (B.κ 1 697 2642 .light + 137) + B.κ 1 697 2642 .test + (B.κ 1 697 2642 .test + B.σ 1 697 2642 1 0) ≤ c₀)
    (h₁ : 2 * B.lin 1 697 + ((B.κ 1 697 2642 .light + 137) / num(digestBytes + 2) + 1) ≤ c₁) (hH : B.κ 1 697 2642 .light + 137 ≤ cH)
    (hE : B.κ 1 697 2642 .light + B.κ 1 697 2642 .request + B.κ 1 697 2642 .reply +
      (P.nMain + P.nChk) * B.σ 1 697 2642 1 1 + (137 + 2 ^ 17) +
      P.nMain * (B.κ 1 697 2642 .test + B.σ 1 697 2642 1 0) ≤ cE)
    (hV : B.κ 1 697 2642 .light + B.κ 1 697 2642 .test + B.σ 1 697 2642 1 0 + 137 ≤ cV) :
    frontCost (2 ^ 20) (2 ^ 23) (2 ^ 33) (2 ^ 40) (2 ^ 33) (2 ^ 39) + backCost P B n t qH qE qV l ≤
      t + c₀ + c₁ * l + cH * qH + cE * qE + cV * qV := by
  have e1 := Nat.mul_le_mul_right l h₁
  have e2 := Nat.mul_le_mul_right qH hH
  have e3 := Nat.mul_le_mul_right qE hE
  have e4 := Nat.mul_le_mul_right qV hV
  have e5 : (B.κ 1 697 2642 .light + 137) * (l / num(digestBytes + 2)) ≤ ((B.κ 1 697 2642 .light + 137) / num(digestBytes + 2) + 1) * l :=
    calc _ ≤ ((B.κ 1 697 2642 .light + 137) / num(digestBytes + 2) + 1) * num(digestBytes + 2) * (l / num(digestBytes + 2)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  simp only [backCost, Budget.calls, Budget.out, one_mul]
  generalize frontCost _ _ _ _ _ _ = a at *
  generalize B.start _ _ _ _ = a' at *
  generalize B.κ 1 697 2642 .light = k1 at *
  generalize B.κ 1 697 2642 .test = k2 at *
  generalize B.κ 1 697 2642 .request = k3 at *
  generalize B.κ 1 697 2642 .reply = k4 at *
  generalize B.σ 1 697 2642 1 0 = s0 at *
  generalize B.σ 1 697 2642 1 1 = s1 at *
  generalize B.lin 1 697 = li at *
  generalize (k1 + 137) / num(digestBytes + 2) + 1 = d at *
  nlinarith

end Sylvanite.Impl
