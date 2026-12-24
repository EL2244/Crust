import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.All
import MoulinHelped.Adaptive.OnBytes.Proof.ByteCount
/-! # Calls of Decaps, the answers to queries, and the region where the bounds are void -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Function Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box plain_one)
open Quantum (Same Tree Regs caps_after)
open Quantum.Textbook (pr)
open MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Byte MoulinMajority.Byte Common.Hop
set_option exponentiation.threshold 700
variable {G : Setup} {α S Z : Type} {RS : S → Type} {k : Kit G} {U : Upper G α}
namespace Calls
theorem senders_opens (h : Party G) (l : List (Spot k)) : Law.Calls opens (l.mapM fun e =>
    (if e.1.1.1 = h then .ask (.sender e) fun m => .ret (List.ofFn m) else pure [] : ToBox k RS Bytes)) 0 := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    rw [List.mapM_cons]
    have u (b : Bytes) : Law.Calls opens ((l.mapM fun e => (if e.1.1.1 = h then .ask (.sender e) fun m => .ret (List.ofFn m) else pure [] :
      ToBox k RS Bytes)) >>= fun c => pure (b :: c)) 0 := Law.calls_map.2 ih
    split_ifs
    · exact ⟨le_rfl, fun m => u _⟩
    · exact u _
theorem answer_opens (x : RingCall G ⊕ Side U) (b : Book k) :
    Law.Calls opens (Book.answer (RS := Side.Reply U) x b) (counted x).toNat := by
  rcases x with (_ | _ | _ | _ | h) | y
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => Law.calls_map.2 (senders_opens h _)⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem caps_opens {T : Regs} (t : Tree T (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool) {q d n : ℕ}
    (ht : t.Caps counted (Law.Plain queried · 1) q d n) (b : Book k) :
    (t.serve (Book.answer (RS := Side.Reply U)) (fun a _ => pure a) b).Caps opens (fun _ => True) q d n := by
  induction t generalizing q d n b with
  | ret a => trivial
  | draw p f ih => exact fun c hc => ih c (ht c hc) b
  | ask x f ih =>
    exact caps_after.2 (Law.spends_of_calls (answer_opens x b) ht.1 fun r m l =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op f ih => exact ⟨ht.1, fun o => ih o (ht.2 o) b⟩
  | layer l f t ih => exact ⟨fun x => trivial, ht.2.1, ht.2.2.1, ih ht.2.2.2 b⟩
theorem side_pointwise (sh : Lifting.Shape U) : Law.Pointwise Sum.isRight (fun _ => true) 2 (Side.answer U) := fun y t o => by
  rcases y with z | ⟨s, x, ox⟩
  · cases o
  · refine ⟨Lifting.routine U (.inr (s, ⟨x, ox⟩)), ?_, by rw [Lifting.answer_eq]⟩
    by_cases e : ∃ key y, x = .fn (.prf key (label "pair") y)
    · obtain ⟨key, y, rfl⟩ := e
      rw [Lifting.routine_other ox (f := .ask (.inl (.ask key y)) .ret) (sh.pair ..)]; trivial
    · obtain ⟨f, pl, q⟩ := sh.other x s ox fun key y q => e ⟨key, y, q⟩
      rw [Lifting.routine_other ox q]; exact Lifting.plain_idle pl
def askRing : RingCall G → Bool | .ask .. => true | _ => false
theorem safe_real (k : Kit G) : (safe k true).Profile Sec.isOra askRing (max · 1) := by
  intro x s hx
  cases x with
  | ask f =>
    refine ⟨s.ask f, rfl, fun n => ?_⟩
    cases f with
    | hash y => exact ⟨le_max_right _ _, fun _ => trivial⟩
    | prf key w y =>
      simp only [Safe.ask]; split
      exacts [⟨rfl, le_max_left _ _, fun _ => trivial⟩, ⟨le_max_right _ _, fun _ => trivial⟩]
    | g w y =>
      simp only [Safe.ask]; split
      exacts [⟨le_max_right _ _, fun _ => trivial⟩, ⟨le_max_right _ _, fun _ => trivial⟩]
  | _ => exact absurd hx (by simp [Sec.isOra])
theorem ring_real (k : Kit G) : (ring k false).Profile askRing (fun _ => false) fun _ => 1 := by
  intro x s hx
  cases x with
  | ask key y => exact ⟨.ask (.inr (s.point false key y)) .ret, rfl, fun n => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => exact absurd hx (by simp [askRing])
theorem spread_floor (K : Kem) (c s : ℝ) (hS : Spread K c s) : (1 : ℝ) / 2 ^ 256 ≤ c := by
  refine le_trans ?_ ((hS 0).1 (K.enc (K.gen 0).1 0).1)
  unfold pr
  rw [PMF.toOuterMeasure_map_apply]
  have one : (unif MoulinMajority.Coins).toOuterMeasure {(0 : MoulinMajority.Coins)} = ENNReal.ofReal (1 / 2 ^ 256) := by
    rw [PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity), show (2 : ℝ) ^ 256 = ((256 ^ 32 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
  have top : (unif MoulinMajority.Coins).toOuterMeasure (K.enc (K.gen 0).1 ⁻¹' {a | a.1 = (K.enc (K.gen 0).1 0).1}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    refine (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq ?_
    exact (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)
  have := ENNReal.toReal_mono top (a := (unif MoulinMajority.Coins).toOuterMeasure {(0 : MoulinMajority.Coins)})
    (MeasureTheory.measure_mono (by rintro _ rfl; rfl))
  rwa [one, ENNReal.toReal_ofReal (by positivity)] at this

theorem reach_nonneg (s : ℝ) (J d : ℕ) (B W : ℝ) (hs : 0 < s) : 0 ≤ Box.reach s J d B W := by
  unfold Box.reach Quantum.Weak.sigma
  have h1 : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.2 hs.le
  have h2 : 1 ≤ Real.exp (J * s) := Real.one_le_exp (by positivity)
  have h3 : 0 ≤ √(d : ℝ) + Real.exp (J * s) - 1 := by have := Real.sqrt_nonneg (d : ℝ); linarith
  positivity

theorem root_floor (w : Walk) (k : Kit G) (c s : ℝ) (q d n : ℕ) (hs : 0 < w.s) (hS : Spread k.K c s)
    (big : 2 ^ 256 ≤ 12 * d * (√(q + n) + √q) ^ 2 * places k) : 1 ≤ w.root k c q d n := by
  have hc := spread_floor _ _ _ hS
  have hm : 0 ≤ places k := by unfold places; positivity
  have c0 : 0 ≤ c := le_trans (by positivity) hc
  have r := reach_nonneg w.s w.J d (w.B + equalKeys k) (q * w.rate k q d n) hs
  have e : unused k c q n = (√(q + n) + √q) ^ 2 * (3 * places k * c) := by
    unfold unused
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg q), ← add_mul, mul_pow, Real.sq_sqrt (by positivity)]
  have one : 1 ≤ c * 2 ^ 256 := (div_le_iff₀ (by positivity)).1 hc
  have : (1 / 2 : ℝ) ≤ √(d * unused k c q n) := Real.le_sqrt_of_sq_le (by
    have := mul_le_mul_of_nonneg_left big c0
    rw [e]
    generalize (2 : ℝ) ^ 256 = P at *
    generalize (√((q : ℝ) + n) + √q) ^ 2 = S at *
    nlinarith)
  unfold Walk.root
  linarith
theorem both_le (q n : ℝ) (q0 : 0 ≤ q) (n0 : 0 ≤ n) : 4 * q + n ≤ (√(q + n) + √q) ^ 2 := by
  have a : √q ≤ √(q + n) := Real.sqrt_le_sqrt (by linarith)
  have b := mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg q)
  nlinarith [Real.sq_sqrt q0, Real.sq_sqrt (add_nonneg q0 n0)]

end Calls
open Calls
theorem solverCalls : SolverCalls := fun G k α last A q d h M ok caps =>
  let l := lifted_of upperShape G k α last A q d h M ok caps; let u := upperShape G k α last ok
  ⟨⟨l.1.1, fun pub => caps_opens _ (l.1.2 pub.1) _⟩, side_pointwise ⟨u.1, u.2.1⟩⟩
theorem oraclesPassed : OraclesPassed := fun _ k _ last => by
  have h1 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (safe_real k)).2.2 _ _ _ _ _ _ _ (ring_real k)
  exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (above_profile k last)).2.2 _ _ _ _ _ _ _ h1
theorem void_holds : Void := fun _ k w c s q d n hs hS => ⟨spread_floor _ _ _ hS, root_floor w k c s q d n hs hS, fun big => by
  refine root_floor w k c s q d n hs hS ?_
  have hm : 0 ≤ places k := by unfold places; positivity
  have a : 12 * d * (4 * q + n) * places k ≤ 12 * d * (√(q + n) + √q) ^ 2 * places k := by
    gcongr; exact both_le _ _ (by positivity) (by positivity)
  have b : 0 ≤ 48 * d * q * places k := by positivity
  have e : 0 ≤ 12 * d * n * places k := by positivity
  generalize (2 : ℝ) ^ 256 = P at *
  rcases big with h | h <;> nlinarith⟩
end MoulinHelped.Adaptive.OnBytes.Superposed
