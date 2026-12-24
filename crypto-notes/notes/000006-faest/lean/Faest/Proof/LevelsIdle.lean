import Faest.Proof.LevelsBase
/-! The theorem `ConcreteHypotheses` of `Faest/Spec/Levels.lean`: a forger that asks nothing and fails the grinding check. -/
namespace Faest.Levels
open Prog hiding pure bind
open Ctx
variable {S S' : Sig} {α : Type}

theorem all_any {β} {P : β → Prop} (p : Prog S α) {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  (all_of_forall (P := fun _ => True) (fun _ => trivial) p).bind fun a _ => h a

theorem all_lift {P : α → Prop} {p : Prog S α} (h : All P p) (g : (q : S.Q) → Prog S' (S.R q)) : All P (p.lift g) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact all_any _ fun a => ih a (h a)

theorem prob_zero {p : Prog Sig.empty Bool} (h : All (· = false) p) : p.prob ≤ 0 := by
  rw [prob_eq]; exact expect_le_on h fun b hb => by rw [ind_false (by simp [hb])]; exact Rat.le_refl

theorem all_run {σ} {p : Prog S Bool} (h : All (· = false) p) (g : Handler S S' σ) (s) :
    All (· = false) ((p.simulate g s).bind fun r => .pure r.1) := (h.simulate g s).bind fun _ h => h

theorem rom_zero {m} {p : Prog (RO m) Bool} (h : All (· = false) p) : probROM p ≤ 0 := prob_zero (all_run h _ _)

theorem prob_nn (p : Prog Sig.empty Bool) : 0 ≤ p.prob := by
  rw [prob_eq]; exact expect_nonneg _ fun _ => ind_nonneg _

theorem gap {a b η v : Rat} (ha : a ≤ 0) (hb : 0 ≤ b) (hη : 0 ≤ η) (hv : 0 ≤ v) : max 0 (a - (1 + η) * b) ≤ v := by
  have := Rat.mul_nonneg hη hb; grind

variable {C : Ctx}

/-- The values are not negative. -/
structure Above (V : Values) : Prop where
  ow : ∀ p, 0 ≤ V.ow p
  mu : ∀ p, 0 ≤ V.mu p
  prp : ∀ p, 0 ≤ V.prp p
  inj : ∀ p, 0 ≤ V.inj p
  tree : ∀ p n, 0 ≤ V.tree p n
  spr : ∀ p n, 0 ≤ V.spr p n

theorem hiding_idle {V m t B} (hV : Above V) (h : All (· = false) B) : C.HidingLe V m t B := fun n _ => by
  cases m
  · exact fun _ _ => gap (rom_zero (all_lift h _)) (prob_nn _) (by decide +kernel) (hV.tree ..)
  · exact fun _ _ _ => gap (rom_zero (all_lift (all_lift h _) _)) (prob_nn _) (by decide +kernel) (hV.mu _)
  · exact fun _ _ _ _ => gap (prob_zero (all_any _ fun _ => all_lift (all_run (all_lift h _) _ _) _)) (prob_nn _)
      (by decide +kernel) (hV.prp _)

theorem ow_idle {V t n tested I} (p : PK C.P → Prog C.O (List C.Key)) {d} (hV : Above V)
    (hd : ∀ pk, C.validKey pk d = false) (h1 : ∀ pk, C.validKey pk (.allOnes _) = false) (h : ∀ pk, All (· = [d]) (p pk))
    (e : I = fun pk => ((p pk).simulate lazyRO []).bind fun r => .pure ((r.1.find? (C.validKey pk)).getD (.allOnes _))) :
    C.OwLe (S := S) V (C.work t n) tested I := fun k _ => by
  subst e
  refine Rat.le_trans ?_ (hV.ow _)
  simp only [advOW, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure]
  refine expect_le _ fun kp => expect_le_on ((h kp.2).simulate _ _) fun r hr => ?_
  simp [hr, hd, h1, ind]

theorem inj_idle {B} (h : All (·.2.2 = []) B) : C.advInj B ≤ 0 :=
  rom_zero (h.bind fun r hr => all_any _ fun _ => by simp [hr])

theorem spr_idle {B : Prog C.SprSig _} (h : B.AtMost C.isSprNew 0) : C.advSPR B ≤ 0 := by
  have (B : Prog C.SprSig (SprCall C × (Nat × Nat) × C.Key)) (h : B.AtMost C.isSprNew 0) :
      All (·.2 = []) (B.simulate C.sprOracles []) := by
    induction B with
    | pure a => rfl
    | unif n k ih => exact fun i => ih i (h i)
    | query q k ih =>
      cases q with
      | ro q => simp only [simulate_query, sprOracles, bind_assoc', pure_bind']; exact all_any _ fun a => ih a (h a)
      | new mu δ => exact absurd h.1 (by decide)
  exact rom_zero ((this B h).bind fun r hr => all_any _ fun _ => by simp [hr])

theorem above_ideal : Above C.ideal := by
  have N := Rat.le_of_lt (two C.P.lam)
  have c : (0 : Rat) ≤ 2.0001 := by decide +kernel
  refine ⟨fun p => ?_, fun p => rat_div_nn ?_ N, fun p => rat_div_nn nn N, fun p => ?_, fun p n => rat_div_nn ?_ N,
    fun p n => rat_div_nn ?_ N⟩
  · by_cases g : C.P.em = true → 2 * (p : Rat) < 3 / 4 * 2 ^ C.P.lam
    · refine Rat.le_trans ?_ (ow_le (Nat.zero_le p) g)
      simp only [ideal]
      split
      · simp [Rat.div_def]
      · split
        · simp [Rat.div_def, Rat.min_def]
        · decide
    · rw [Classical.not_imp] at g
      simp only [ideal, g.1, g.2, Bool.not_true, Bool.false_eq_true, ite_false]; decide
  · exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg c nn) (by decide +kernel)) (by decide)
  · exact Rat.mul_nonneg (by decide +kernel) (Rat.add_nonneg (rat_div_nn (Rat.mul_nonneg (Rat.mul_nonneg nn nn) nn)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) N) N)) (rat_div_nn nn N))
  · exact Rat.mul_nonneg (by decide +kernel) (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg c nn) (Rat.mul_nonneg nn nn)) (by decide))
  · exact Rat.add_nonneg (by decide) (rat_div_nn nn (by decide +kernel))

def spoilt (P : Params) : Signature P :=
  ⟨.replicate _ 0, .replicate _ 0, .replicate _ 0, .allOnes _, .replicate _ 0, .replicate _ 0, .replicate _ 0, .allOnes _, 0, 0⟩

/-- The spoilt signature fails the grinding check, and neither the start of its `d` nor the all-one key is valid. -/
def Spoilt (C : Ctx) : Prop :=
  C.grindOk (spoilt C.P).ch3 = false ∧ (∀ pk, C.validKey pk ((spoilt C.P).d.setWidth _) = false) ∧
    ∀ pk, C.validKey pk (.allOnes _) = false

theorem spoilt_of (s : ParamSet) (h : C.P = s.params) : Spoilt C := by
  obtain ⟨P, T, E, owf, ext, cons, b⟩ := C
  subst h
  refine ⟨?_, fun pk => ?_, fun pk => ?_⟩
  · show ((BitVec.allOnes s.params.lam).extractLsb' s.params.nD s.params.w == 0) = false
    clear T E owf ext cons; cases s <;> decide +kernel
  · have : (((BitVec.allOnes s.params.ell).setWidth s.params.lam).getLsbD 0 &&
        ((BitVec.allOnes s.params.ell).setWidth s.params.lam).getLsbD 1) = true := by
      clear pk T E owf ext cons; cases s <;> decide +kernel
    simp only [validKey, spoilt, this]; rfl
  · have : ((BitVec.allOnes s.params.lam).getLsbD 0 && (BitVec.allOnes s.params.lam).getLsbD 1) = true := by
      clear pk T E owf ext cons; cases s <;> decide +kernel
    simp only [validKey, this]; rfl

/-- Only hashes that give no candidate key were asked. -/
def Quiet (st : St C) : Prop :=
  st.prog = [] ∧ st.recs = [] ∧ st.bad = false ∧ ∀ q ∈ st.log, q.tag ≠ .H3 ∧ q.tag ≠ .H5

theorem run_hash (ro : Query → Prog S C.Ans) {t} (h3 : t ≠ .H3) (h5 : t ≠ .H5) (x n) {st} (h : Quiet st) :
    All (fun r => Quiet r.2) (C.run ro (C.hash t x n) st) := by
  simp only [Ctx.run, Ctx.hash, simulate_bind, simulate_pure]
  rw [simulate_ask (S := C.O)]
  simp only [logged, h.1, List.lookup, bind_assoc', pure_bind']
  exact all_any _ fun a => ⟨rfl, h.2.1, h.2.2.1, fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨h3, h5⟩
    · exact h.2.2.2 q hq⟩

theorem run_bind (ro : Query → Prog S C.Ans) {β} (p : Prog C.O α) (f : α → Prog C.O β) (st) :
    C.run ro (p.bind f) st = (C.run ro p st).bind fun r => C.run ro (f r.1) r.2 := simulate_bind ..

theorem run_verify (h : Spoilt C) (ro : Query → Prog S C.Ans) (pk msg) :
    All (fun r => r.1 = false ∧ Quiet r.2) (C.run ro (C.verify pk msg (spoilt C.P)) {}) := by
  simp only [verify, h.1, bind_eq, pure_eq, Bool.not_false, ite_true, run_bind]
  have q0 : Quiet ({} : St C) := ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
  refine (run_hash ro (t := .H20) (by decide) (by decide) _ _ q0).bind fun r hr => ?_
  refine (run_hash ro (t := .H4) (by decide) (by decide) _ _ hr).bind fun r hr => ?_
  exact ⟨rfl, hr⟩

theorem no_candidates {log : List Query} (h : ∀ q ∈ log, q.tag ≠ .H3 ∧ q.tag ≠ .H5) (ms) :
    C.candidates log ms = [] ∧ C.candidatesCapped log ms = [] := by
  have one (q) (hq : q ∈ log) (ms) : C.candidates [q] ms = [] := by
    have := h q hq
    simp only [candidates, List.flatMap_singleton]
    split <;> simp_all
  refine ⟨?_, List.flatMap_eq_nil_iff.2 fun q hq => one q hq _⟩
  exact List.flatMap_eq_nil_iff.2 fun q hq => by simpa only [candidates, List.flatMap_singleton] using one q hq ms

def idle (C : Ctx) : C.Forger := fun _ => .pure ([], spoilt C.P)

theorem simRun_idle (h : Spoilt C) (ro : Query → Prog S C.Ans) (pk body) :
    All (fun r => r.1 = ([], spoilt C.P, false) ∧ Quiet r.2) (C.simRun ro pk body (idle C)) :=
  (run_verify h ro pk []).bind fun r hr => ⟨by rw [← hr.1], hr.2⟩

theorem sufRun_idle (h : Spoilt C) (pk) :
    All (fun r => r.1 = ([], spoilt C.P, false) ∧ Quiet r.2.1) (C.sufRun (idle C) pk) :=
  (run_verify h _ pk []).bind fun r hr => all_any _ fun _ => ⟨by rw [← hr.1]; rfl, hr.2⟩

theorem generic_idle {V} (h : Spoilt C) (hV : Above V) (m strong t qs) :
    C.Generic V m strong (idle C) t qs := by
  have b : C.Bounded (idle C) (fun _ => 0) 0 := fun _ => ⟨fun _ => trivial, trivial⟩
  have spr : ∀ j ≤ 2 ^ 64, (C.sprAdv (idle C)).AtMost C.isSprNew j → C.advSPR (C.sprAdv (idle C)) ≤ V.spr (C.work t j) j :=
    fun _ _ _ => Rat.le_trans (spr_idle (sprAdv_new b)) (hV.spr ..)
  cases strong
  · refine ⟨hiding_idle hV ?_, ow_idle (C.testedCapped (idle C)) hV h.2.1 h.2.2 (fun pk => ?_) rfl, fun _ => Rat.le_trans (inj_idle ?_) (hV.inj _), nofun⟩
    · exact all_any _ fun kp => (simRun_idle h ..).bind fun r hr => by simp [hr.1, hr.2.2.2.1, (no_candidates hr.2.2.2.2 _).1]
    · exact (simRun_idle h ..).bind fun r hr => all_any _ fun _ => by simp [hr.1, (no_candidates hr.2.2.2.2 _).2]
    · exact all_any _ fun kp => (simRun_idle h ..).bind fun r hr => all_any _ fun _ => by simp [hr.1]
  · refine ⟨hiding_idle hV ?_, ?_, fun _ => Rat.le_trans (inj_idle ?_) (hV.inj _), fun _ => spr⟩
    · unfold sufTreeAdv
      rw [show C.guard (idle C) = idle C from rfl]
      exact all_any _ fun kp => (simRun_idle h ..).bind fun r hr => by simp [hr.1, hr.2.2.2.1, (no_candidates hr.2.2.2.2 _).1]
    · refine ow_idle (fun pk => (C.sufTestedCapped (idle C) pk).lift C.sprAnswer) hV h.2.1 h.2.2 (fun pk => ?_)
        (by unfold sufInverterCapped; rfl)
      exact all_lift ((sufRun_idle h pk).bind fun r hr => by simp [hr.1, (no_candidates hr.2.2.2.2 _).2]) _
    · exact all_any _ fun kp => (all_lift (sufRun_idle h kp.2) _).bind fun r hr => by simp [hr.1]

end Levels
open Levels

theorem concreteHypotheses : ConcreteHypotheses := by
  intro s T b C
  refine ⟨fun _ => .pure ([], (spoilt C.P).toBits), fun _ => ⟨fun _ => trivial, trivial⟩, fun m strong det t qs => ?_⟩
  have e : C.adapt det (fun _ => .pure ([], (spoilt C.P).toBits)) = idle C :=
    funext fun _ => congrArg (fun σ => Prog.pure (([] : Bits), σ)) (Signature.read_toBits _)
  rw [e]
  exact generic_idle (spoilt_of s rfl) above_ideal ..

end Faest
