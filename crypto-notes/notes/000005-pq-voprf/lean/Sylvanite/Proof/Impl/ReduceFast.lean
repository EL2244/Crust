import Sylvanite.Proof.Impl.ReduceOmuBase
import Sylvanite.Proof.Impl.ReduceOmuWithin
import Sylvanite.Spec.Cost.Sharp
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Spec.ParSteps
/-! The time of the machines when a test is priced by the lengths of its tag and input. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix Function

namespace Sylvanite.Cost
open Final

/-- On every path the machines against Module-LWE and the PRF return within `t` steps. -/
def Machines.Fast {Z : Suite} {Leak : Type} (M : Machines Z Leak) (F : Forger Z) (t : ℕ) : Prop :=
  (∀ i A y, (M.onB F i A y).Runs t) ∧ (∀ j A y, (M.onUV F j A y).Runs t) ∧ (M.onPrf F).Runs t

/-- A bound in steps from the rates `r`, linear in the tests, bytes, hash calls and `l`, plus spare calls and overhead. -/
def Rates.slow (r : Rates) (n : Count) (x : Extra) (l m : ℕ) : ℕ :=
  (2 ^ 33 + 8 * r.test) * x.tests + 8 * r.byte * x.bytes + 2 ^ 18 * n.hash + 2 ^ 14 * l +
    2 ^ 31 * x.spare + overhead n m

end Sylvanite.Cost

namespace Sylvanite.Impl
open Params Hash Cost Nizk Consts Seeding _root_.Sylvanite.Comp

/-- Steps for each call and for each of its bytes. -/
structure FastRates where
  (hH hB eE eB cV cB : ℕ)

def wFast (r : FastRates) {S : Suite} : (timed.E ⊕ Bytes) ⊕ WOQ S → ℕ
  | .inl (.inl n) => (show ℕ from n)
  | .inl (.inr b) => r.hH + r.hB * b.length
  | .inr (.eval i q) => r.eE + r.eB * size [i, q]
  | .inr (.check i x _) => r.cV + r.cB * size [i, x]

/-- Steps, hash calls and hashed bytes, the first and the last linear in a length. -/
structure Line where
  (s s' h b b' : ℕ)

def Line.budget (x : Line) (z : ℕ) : Budget := ⟨fun _ => x.s + x.s' * z, fun _ => x.h, fun _ => x.b + x.b' * z, 0⟩

/-- The two steps of a test on strings of at most `z` bytes. -/
structure Lines (cx : params_ctx.Ctx) (cf : omu.Conf) (x y : Line) : Prop where
  test : ∀ sv (m : RMsg) w z, z < 2 ^ 31 → (∀ v ∈ m.val, v.val.length ≤ z) →
    ((omuProgram cf cx).code (.Ready sv) 3#u8 m w).Total →
    ((omuProgram cf cx).code (.Ready sv) 3#u8 m w).Fits (x.s + x.s' * z) x.h (x.b + x.b' * z)
  judge : ∀ sv (info input : alloc.vec.Vec U8) out last o (m : RMsg) w z, info.val.length ≤ z →
    input.val.length ≤ z → info.val.length < 65535 → input.val.length < 65535 → (∀ v ∈ m.val, v.val.length ≤ num(fpBytes)) →
    ((omuProgram cf cx).code (.Judging sv info input out last) o m w).Total →
    ((omuProgram cf cx).code (.Judging sv info input out last) o m w).Fits (y.s + y.s' * z) y.h (y.b + y.b' * z)
  few : x.h ≤ Env.fuel ∧ y.h ≤ Env.fuel

theorem judging_len {O cf cx sv} {m : RMsg} {w r a b d z} (hm : ofMsg m = [a, b, d]) (ha : a.length ≤ z)
    (hb : b.length ≤ z) (e : @omu.step (Hasher.oracle O) cf cx (.Ready sv) 3#u8 m w = .ok r) {sv' i x d l}
    (h : r.1 = .Judging sv' i x d l) : i.val.length ≤ z ∧ x.val.length ≤ z := by
  letI := Hasher.oracle O
  have ev : ∀ {α} {c : Result α} {p v}, WP.spec c p → c = .ok v → p v := fun s e => (WP.spec_ok _).1 (e ▸ s)
  have jd : ∀ {s b l r}, omu.judged s b l = .ok r → ∀ {sv' i x d l}, r.1 ≠ .Judging sv' i x d l := fun e => by
    obtain ⟨_, a, -⟩ := ev (judged_spec _ _ _) e
    intro _ _ _ _ _ c; rw [c] at a; cases a
  unfold omu.step omu.ready at e
  simp only [alloc.vec.Vec.index_slice_index] at e
  rw [if_neg (by decide), if_neg (by decide), if_pos trivial] at e
  obtain ⟨v, e0, e⟩ := Leak.bind_eq_ok e
  rw [clone_u8, bind_tc_ok] at e
  obtain ⟨v1, e1, e⟩ := Leak.bind_eq_ok e
  obtain ⟨v2, -, e⟩ := Leak.bind_eq_ok e
  unfold omu.test at e
  obtain ⟨_ | o, -, e⟩ := Leak.bind_eq_ok e
  · exact absurd h (jd e)
  obtain ⟨_ | p, -, e⟩ := Leak.bind_eq_ok e
  · exact absurd h (jd e)
  obtain ⟨a, -, e⟩ := Leak.bind_eq_ok e
  obtain ⟨u, eu, e⟩ := Leak.bind_eq_ok e
  obtain ⟨a1, -, e⟩ := Leak.bind_eq_ok e
  obtain rfl := Result.ok_injective e
  cases h
  have h0 := ev (msg_at m 0#usize hm (by simp)) e0
  have h1 := ev (msg_at m 1#usize hm (by simp)) e1
  have h2 := ev (to_vec_gen core.clone.CloneU8 (fun _ => rfl) _) eu
  refine ⟨?_, ?_⟩
  · rw [← length_bytesV, ← deref_val, h0]; exact ha
  · rw [h2, ← length_bytesV, h1]; exact hb

theorem caps (z : ℕ) : (z ≤ 128 ∧ True) ∨ (z ≤ 256 ∧ 128 < z) ∨ (z ≤ 512 ∧ 256 < z) ∨ (z ≤ 1024 ∧ 512 < z) ∨
    (z ≤ 2048 ∧ 1024 < z) ∨ (z ≤ 4096 ∧ 2048 < z) ∨ (z ≤ 8192 ∧ 4096 < z) ∨ (z ≤ 16384 ∧ 8192 < z) ∨
    (z ≤ 32768 ∧ 16384 < z) ∨ (z ≤ 65536 ∧ 32768 < z) ∨ 65536 < z := by simp only [and_true]; omega

open Leak Leak.Bound in
theorem fits_of {cx cf s o} {m : RMsg} {w} {k : Bound.Cost} {N h b}
    (hb : ∀ O, @B Wt.steps _ (@omu.step (Hasher.oracle O) cf cx s o m w)
      (@Of.sylvanite_reduce.omu.step.tr (Hasher.oracle O) oracleTr cf cx s o m w) (fun _ => True) k)
    (ht : ((omuProgram cf cx).code s o m w).Total) (e : k.s ≤ N ∧ k.h ≤ h ∧ k.b ≤ b ∧ k.b < 2 ^ 31) :
    ((omuProgram cf cx).code s o m w).Fits N h b := fun O => by
  obtain ⟨a, ea⟩ := ok_of_isSome (ht O)
  obtain ⟨-, w1, w2, w3, -⟩ := (hb O).within ea
  exact ⟨w1.trans e.1, w2.trans e.2.1, w3.trans e.2.2.1, fun x hx => ((List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := List.length) hx)).trans w3).trans_lt e.2.2.2⟩

def plainLine : Line := ⟨num(stepsTest + 1280), 50, 1, num(bytesTest + 256), 4⟩
def taggedLine : Line := ⟨num(stepsTestT + 9600), 150, 66, num(bytesTest + bytesTags + 67 * 128), 134⟩
def judgeLine : Line := ⟨num(stepsJudge + 256), 4, 1, num(bytesJudge + 256), 4⟩
def plainRates : FastRates := ⟨70000, 826, 2 ^ 37, 826, num(rateTest), 6400⟩
def taggedRates : FastRates := ⟨70000, 826, 2 ^ 37, 826, num(rateTestT), 98000⟩

theorem fast_mono {Z Lk} {M : Machines Z Lk} {A t t'} (h : M.Fast A t) (e : t ≤ t') : M.Fast A t' :=
  ⟨fun i a y => (h.1 i a y).mono e fun _ x => x, fun i a y => (h.2.1 i a y).mono e fun _ x => x,
    h.2.2.mono e fun _ x => x⟩

theorem fast_le {a s n T qE np lo : ℕ} (h : a + s + 2 * (omuBudget.κ 1 697 2642 .light + 137) +
      omuBudget.κ 1 697 2642 .test + (omuBudget.κ 1 697 2642 .test + omuBudget.σ 1 697 2642 1 0) ≤ 2 ^ 58)
    (hn : n ≤ 32) : a + (s + (T + omuBudget.out 1 697 2642 1 n qE np lo)) ≤
      2 ^ 58 + T + 2 ^ 17 * np + 2 ^ 10 * lo + 2 ^ 38 * qE := by
  have := Nat.mul_le_mul_left qE hn
  have e1 : omuBudget.κ 1 697 2642 .light = 68178 := by decide +kernel
  have e2 : omuBudget.κ 1 697 2642 .test = 6384068864 := by decide +kernel
  have e3 : omuBudget.σ 1 697 2642 1 0 = num(182979982 + 827 * fpBytes) := by decide +kernel
  have e4 : omuBudget.lin 1 697 = 826 := by decide +kernel
  rw [Budget.out, e4]
  rw [e1, e2, e3] at h ⊢
  generalize qE * n = y at *
  omega

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  {F : Links wf h f} {cf : omu.Conf} {k₀ : P.F} {k₁ : Fin P.e → P.F} {M : P.MatA} {mat : P.PubMat} {B : Budget}
  {X : Type} {RX : X → Type} {dec : List Bytes → Option X} {enc : ∀ x, RX x → List Bytes}
  (hB : F.Within cf k₀ k₁ M mat B) (hX : Fields cf dec enc P) {x y : Line} (hL : Lines cx cf x y)

/-- The price of a line, and of one more byte. -/
def Line.base (x : Line) : ℕ := x.s + 697 * x.b + 2642 * x.h
def Line.slope (x : Line) : ℕ := x.s' + 697 * x.b'

theorem Line.κ_eq (x : Line) (z k) : (x.budget z).κ 1 697 2642 k = x.base + x.slope * z := by
  simp only [Budget.κ, budget, base, slope]; ring

theorem all_le {m : RMsg} {ms z} (e : ofMsg m = ms) (h : ∀ b ∈ ms, b.length ≤ z) : ∀ v ∈ m.val, v.val.length ≤ z :=
  fun v hv => length_bytesV v.val ▸ h _ (e ▸ List.mem_map_of_mem hv)

include hX hL in
theorem check_fast {k n l sv info input d} (g : F.Good k k₀ k₁ n l sv) (sh : Cost.Short [info, input, encD d]) :
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) Env.fuel (.Ready sv) false
      (3#u8, [info, input, encD d]) []).Bound (wU opCost)
      (x.base + y.base + num(digestBytes) * (x.slope + y.slope) + num(698 * (digestBytes + fpBytes + 2) + 350) + (x.slope + y.slope + 698) * size [info, input])
      fun o => ∃ sv m, o = some (.Ready sv, m) ∧ F.Good k k₀ k₁ n l sv := by
  have hw := weight_time (X := X)
  have l48 := length_encD d
  set z := max (max info.length input.length) num(digestBytes) with hz
  have z1 : z < 2 ^ 31 := by
    have := sh.2 info (by simp); have := sh.2 input (by simp); omega
  have z2 : z ≤ size [info, input] + num(digestBytes) := by simp [size]; omega
  have z3 : ∀ b ∈ [info, input, encD d], b.length ≤ z := by simp; omega
  have sz : size [info, input, encD d] = size [info, input] + num(digestBytes + 1) := by simp [size, l48]; omega
  have i : F.Inv k k₀ k₁ n l 0 2 (.Ready sv) 3#u8 [info, input, encD d] := .check g
  have two : ∀ {ph : omu.Phase} (j) (a : P.F), (∀ sv, ph ≠ .Ready sv) →
      (∀ sv i x d l, ph = .Judging sv i x d l → i.val.length ≤ z ∧ x.val.length ≤ z) → ∀ {r}, r < 2 →
      F.Inv k k₀ k₁ n l 0 r ph 0#u8 [encF a] →
      ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) (j + 1) ph false (0#u8, [encF a]) []).Bound
        (wU opCost) (y.base + y.slope * z + 698 * num(fpBytes + 1) + 137)
        fun o => ∃ sv m, o = some (.Ready sv, m) ∧ F.Good k k₀ k₁ n l sv := by
    intro ph j a h1 h2 r hr i'
    have st := fun O m e v => i'.step (cf := cf) O m e v
    generalize 0#u8 = o at i' st ⊢
    generalize ea : [encF a] = ms at i' st ⊢
    cases i' with
    | judging g' b =>
      have := h2 _ _ _ _ _ rfl
      refine (go_cost hw (B := y.budget z) (r := 0) (ws := []) (n := 137) (short_encF _) (by simp) (fun _ => hL.few.2)
        (fun m v e _ => (hL.judge _ _ _ _ _ _ m v z this.1 this.2 b.1 b.2 (all_le e (by simp))
          (code_total fun O => st O m e v)).mono (Nat.le_add_right ..) le_rfl (Nat.le_add_right ..))
        (fun O m v e _ => st O m e v) ?_).mono (by rw [Line.κ_eq]; simp [Budget.lin, Line.budget, size])
        fun _ h => h
      rintro ⟨ph, ac⟩ (⟨sv, m, rfl, rfl, g, hm⟩ | ⟨_, r', hr', -, hph, i''⟩)
      · exact return_cost hw _ _ _ (by omega) ⟨_, _, rfl, g⟩
      · have := i'' 0
        generalize [encF (0 : P.F)] = ms, 0#u8 = o at this
        have r0 : 0 < r' := by cases this <;> omega
        omega
    | _ => first | exact absurd rfl (h1 _) | omega
  rw [show Env.fuel = (2 ^ 64 - 2) + 1 + 1 from rfl]
  generalize 2 ^ 64 - 2 = j
  refine (go_cost hw (B := x.budget z) (r := 0) (ws := []) (n := num(fpBytes + 2) + (y.base + y.slope * z + 698 * num(fpBytes + 1) + 137))
    (p := fun r => F.Next cf k k₀ k₁ n l 0 2 r.1 r.2 ∧
      ∀ sv i x d l, r.1 = .Judging sv i x d l → i.val.length ≤ z ∧ x.val.length ≤ z) sh (by simp)
    (fun _ => hL.few.1) (fun m v e _ => (hL.test sv m v z z1 (all_le e z3)
      (code_total fun O => i.step (cf := cf) O m e v)).mono (Nat.le_add_right ..) le_rfl (Nat.le_add_right ..))
    (fun O m v e _ => ?_) ?_).mono ?_ fun _ h => h
  · obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (i.step (cf := cf) O m e v)
    rw [er, WP.spec_ok]
    exact ⟨hr, fun _ _ _ _ _ => judging_len e (by omega) (by omega) er⟩
  · rintro ⟨ph, ac⟩ ⟨⟨sv, m, rfl, rfl, g, hm⟩ | ⟨a, r', hr, ⟨m, hm⟩, hph, i'⟩, hj⟩
    · exact return_cost hw _ _ _ (by omega) ⟨_, _, rfl, g⟩
    have go := fun a => two j a hph hj hr (i' a)
    have s76 : ∀ y : P.F, size [encF y] = num(fpBytes + 1) := fun y => by simp [size]
    split_ifs at hm with kd
    · obtain ⟨rfl, e⟩ := hm
      obtain ⟨x', e1, e2⟩ := hX kd a
      simp only [Env.next, e, s76]
      refine Bound.bind (n := num(fpBytes + 1)) ((Bound.ask _).mono le_rfl fun _ h => h) (fun _ _ =>
        Bound.bind (n := 1) (m := y.base + y.slope * z + 698 * num(fpBytes + 1) + 137)
          (P := fun o => ∃ y : P.F, o = some [encF y]) ?_ ?_ le_rfl) (by omega)
      · simp only [tableEnv, e1, Option.elim]
        exact ((Bound.ask _).mono (hw.call _) fun _ h => h).map _ fun r _ => (e2 r).imp fun _ h => congrArg some h
      · rintro _ ⟨y, rfl⟩; exact go y
    · obtain ⟨rfl, e⟩ := hm
      simp only [Env.next, e]
      exact (go _).mono (by omega) fun _ h => h
  · rw [Line.κ_eq, sz]
    have := Nat.mul_le_mul_left x.slope z2
    have := Nat.mul_le_mul_left y.slope z2
    simp only [Budget.lin, Line.budget, List.length_nil, mul_add, add_mul] at *
    omega

variable (B x y) in
/-- The rates cover the budget of the other calls and the two lines. -/
structure FastRates.Cover (r : FastRates) (slots : ℕ) : Prop where
  hH : B.κ 1 697 2642 .light + 137 + B.lin 1 697 ≤ r.hH
  hB : B.lin 1 697 ≤ r.hB
  eE : B.κ 1 697 2642 .light + B.κ 1 697 2642 .request + B.κ 1 697 2642 .reply + slots * B.σ 1 697 2642 1 1 +
    (137 + 2 ^ 17) ≤ r.eE
  eB : B.lin 1 697 ≤ r.eB
  cV : x.base + y.base + num(digestBytes) * (x.slope + y.slope) + num(698 * (digestBytes + fpBytes + 2) + 350) ≤ r.cV ∧ B.κ 1 697 2642 .light + B.lin 1 697 * num(digestBytes + 1) ≤ r.cV
  cB : x.slope + y.slope + 698 ≤ r.cB ∧ B.lin 1 697 ≤ r.cB

variable {r : FastRates} (hr : r.Cover B x y (P.nMain + P.nChk))
include hB hX hL hr

theorem answer_fast {qE} (hq : qE < 2 ^ 64) (q m s) (i : F.Idle k₀ k₁ qE (wServe q + m) s) :
    ((tableEnv (omuProgram cf cx) dec enc).serve (omuProgram cf cx) (omuCodec (S := C.full c kc) encD) q s).Bound
      (wU opCost) (wFast r q) fun o => F.Idle k₀ k₁ qE m o.2 := by
  have old := answer_cost weight_time hB hX hq q m s i
  rcases q with (j | b) | ⟨info, req⟩ | ⟨info, input, out⟩
  · exact old.mono (one_mul _).le fun _ h => h
  · refine old.mono ?_ fun _ h => h
    have := hr.hH; have := Nat.mul_le_mul_right b.length hr.hB
    simp only [Budget.call, wFast, size, List.map, List.sum_cons, List.sum_nil, mul_add] at *; omega
  · refine old.mono ?_ fun _ h => h
    have := hr.eE; have := Nat.mul_le_mul_right (size [info, req]) hr.eB
    change _ + _ + _ + (P.nMain + P.nChk) * _ + _ + _ ≤ _
    simp only [wFast]; omega
  · have le : wServe (S := C.full c kc) (.inr (.check info input out)) + m ≤ qE := by
      rcases i with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> omega
    have l : info.length < 2 ^ 31 ∧ input.length < 2 ^ 31 := by
      by_contra c; simp only [wServe, if_neg c] at le; omega
    have sh : Cost.Short [info, input, encD out] := ⟨by simp, by simpa [length_encD out] using l⟩
    have sz : size [info, input, encD out] = size [info, input] + num(digestBytes + 1) := by simp [size, length_encD out]; omega
    simp only [wServe, if_pos l, zero_add] at i le
    rcases i with ⟨rfl, -⟩ | ⟨k, sv, n, rfl, hn, g⟩
    · refine ((dead_cost weight_time hB _ sh).mono ?_ fun _ h => h).map _ ?_
      · have := hr.cV.2; have := Nat.mul_le_mul_right (size [info, input]) hr.cB.2
        simp only [wFast, sz, mul_add]; omega
      · rintro _ rfl; exact .inl ⟨rfl, le⟩
    · refine ((check_fast hX hL g sh).mono (add_le_add hr.cV.1 (Nat.mul_le_mul_right _ hr.cB.1))
        fun _ h => h).map _ ?_
      rintro _ ⟨sv, _, rfl, g⟩; exact .inr ⟨k, sv, n, rfl, hn, g⟩

variable {A : Forger (C.full c kc)} {T qE np lo : ℕ} (hq : qE < 2 ^ 64)
  (hT : ∀ b, (A b).Bound (wFast r) T (OutOk (S := C.full c kc) encD np lo)) (hE : ∀ b, (A b).Cost wServe qE)
include hq hT hE

theorem cont_fast {s a} (i : F.Idle k₀ k₁ qE qE (some s)) :
    (cont cx cf dec enc (S := C.full c kc) encD A (s, a)).Bound (wU opCost)
      (T + B.out 1 697 2642 1 P.nMain qE np lo) (·.isSome) := by
  have hw := weight_time (X := X)
  refine Bound.map (P := (·.isSome)) (Bound.bind (Bound.sim (v := wServe) (F.Idle k₀ k₁ qE)
    (fun q s m => answer_fast hB hX hL hr hq q m s) ?_ (hT _) (hE _) i) ?_ le_rfl) _ fun _ h => by simpa using h
  · rintro m m' s e (⟨h1, h2⟩ | ⟨k, sv, n, h1, h2, h3⟩)
    exacts [.inl ⟨h1, by omega⟩, .inr ⟨k, sv, n, h1, by omega, h3⟩]
  rintro ⟨_, s⟩ ⟨⟨⟨info, l⟩, rfl, h1, h2, h3⟩, ⟨rfl, -⟩ | ⟨k, sv, n, rfl, hn, g⟩⟩
  · refine (feed_dead hw hB _ ?_).mono ?_ fun _ h => h
    · simp only [omuOut, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
      exact ⟨⟨by simp, by simpa using h1.1⟩, fun io m => ⟨by simp, by simpa [length_encD io.2] using h1.2 io m⟩,
        ⟨by simp, by simp⟩, by simp⟩
    · have : (omuOut (S := C.full c kc) encD (info, l)).length ≤ np + 2 := by simpa [omuOut] using h2
      have := Nat.mul_le_mul_left (B.κ 1 697 2642 .light) this
      have := Nat.mul_le_mul_left (B.lin 1 697) h3
      simp only [Budget.out, add_mul]; omega
  · refine feed_bound (p := fun s => ∃ sv, s = .Ready sv ∧ F.Good k k₀ k₁ n (n * P.nMain + 1) sv)
      ((serve_go_cost hw hB hX _ _ (.tag g (by omega)) ⟨by simp, by simpa using h1.1⟩ (by decide)).mono le_rfl ?_)
      (by rintro _ ⟨sv, rfl, g⟩; exact feed_pairs_cost hw hB hX l h1.2 _ sv g) ?_
    · rintro _ ⟨_, _, rfl, g⟩; exact ⟨_, _, rfl, _, rfl, g⟩
    · have e : size [info] + (l.map fun io => size [io.1, encD io.2]).sum ≤ lo := by
        simpa [omuOut, Function.comp_def, show size [] = 0 from rfl] using h3
      have k : ∀ {κ κ' L s s' z y n' : ℕ}, s + s' ≤ lo → z ≤ np → n' ≤ qE * P.nMain →
          κ' + L * s + (1 - 1) * B.σ 1 697 2642 1 0 + 0 + 1 * (137 + 0 * 2 ^ 17) +
            ((κ + 1 * 137) * (z + 1) + L * s' + (n' + 1) * y) ≤
          (κ + 1 * 137) * (np + 2) + κ' + L * lo + (qE * P.nMain + 1) * y := by
        intro κ κ' L s s' z y n' e1 e2 e3
        have := Nat.mul_le_mul_left L e1
        have := Nat.mul_le_mul_left (κ + 1 * 137) (show z + 1 + 1 ≤ np + 2 by omega)
        have := Nat.mul_le_mul_right y (show n' + 1 ≤ qE * P.nMain + 1 by omega)
        simp only [mul_add L, mul_add (κ + 1 * 137) (z + 1) 1] at *
        omega
      exact k e h2 (Nat.mul_le_mul_right _ (by omega))

end Sylvanite.Impl

namespace Sylvanite.Impl
open Params Hash Cost Nizk Consts Seeding _root_.Sylvanite.Comp
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  {F : Links wf h f} {nc : Usize} {cs : Array U64 nc} {bits : U32} {B : Budget} {x y : Line} {r : FastRates}

/-- **Time**, for an adversary whose calls weigh `T` at the rates `r`. -/
theorem machines_fast (hC : CodeOk F cs bits B) (hL : ∀ cf, Lines cx cf x y) (hr : r.Cover B x y (P.nMain + P.nChk))
    {Lk} {M : Machines (C.full c kc) Lk} (hM : Named cx M cs bits) {A : Forger (C.full c kc)} {t qH qE qV l T np lo}
    (hA : Limits (S := C.full c kc) encD A t qH qE qV l)
    (hT : ∀ b, (A b).Bound (wFast r) T (OutOk (S := C.full c kc) encD np lo)) :
    M.Fast A (frontCost (2 ^ 20) (2 ^ 23) (2 ^ 33) (2 ^ 40) (2 ^ 33) (2 ^ 39) +
      (B.start 1 697 2642 (pubCoins C c kc cs) + (T + B.out 1 697 2642 1 P.nMain qE np lo))) := by
  have hS := hC.sized hA
  have hE := fun pk => (tame_bound hA.writes hA.eval pk).cost
  have k : ∀ {kd col X RX dec enc}, Fields (X := X) (RX := RX) (confOf cs bits kd col) dec enc P →
      Back wf (confOf cs bits kd col) dec enc A (wU opCost)
        (B.start 1 697 2642 (pubCoins C c kc cs) + (T + B.out 1 697 2642 1 P.nMain qE np lo)) := fun hX =>
    ⟨fun _ _ _ _ _ hst _ hn => (start_cost weight_time (hC.within _ _ _ _ _ _) (hC.conf _ _) hst hn).bind (by
        rintro _ ⟨s, a, rfl, i⟩; exact cont_fast (hC.within _ _ _ _ 0 ⟨0, 0, 0⟩) hX (hL _) hr hA.few hT hE (i _))
        (by rw [pubCoins_eq]),
      (cont_fast (hC.within _ _ 0 0 0 ⟨0, 0, 0⟩) hX (hL _) hr hA.few hT hE (.inl ⟨rfl, le_rfl⟩)).mono
        (Nat.le_add_left ..) fun _ h => h⟩
  have := machines_run hM { hS with
    backM := fun kd hk i => { hS.backM kd hk i with
      time := k fun h => absurd h (by rw [confOf_kind _ _ _ (by omega)]; omega) }
    backP := { hS.backP with time := k fun _ x => ⟨x, congrArg some (dec_encF wf x), fun r => ⟨r, rfl⟩⟩ } }
  exact ⟨this.1, this.2.1, this.2.2.1⟩

end Sylvanite.Impl
