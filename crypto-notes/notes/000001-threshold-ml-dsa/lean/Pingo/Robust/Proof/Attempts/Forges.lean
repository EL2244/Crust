import Pingo.Robust.Proof.Attempts.Close
import JointTest.Proof.Ends
import JointTest.Proof.Forges
/-! # Forgery reduces to key-only forgery, and the forger's calls -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
section
variable {T : Test} (a : Turn T) (N : Test.Counts)
theorem beside_eqT (κ o key A k) : beside (F := signer a κ o N key) A k = beside (F := bare a o N) A k := by
  have : simHost (signer a κ o N key) k.pub = simHost (bare a o N) k.pub := by funext x s; cases x <;> rfl
  rw [JointTest.Proof.beside, this]; rfl
theorem light_bareT (κ : T.Known) (o) : Light (bare a o N) (64 * (N.L + 1) + 1) :=
  ⟨fun _ x _ => by cases x <;> trivial, (light N κ o (.pure 0)).sim⟩
theorem hostAll_eqT (κ o key key' k) (ε ε' : ℝ) :
    hostAll (signer a κ o N key) ⟨N.a, 64, ε⟩ k = hostAll (signer a κ o N key') ⟨N.a, 64, ε'⟩ k := by
  have : ∀ pk, answerAll (S := T.Latent × Pair) ⟨N.a, 64, ε⟩ pk = answerAll ⟨N.a, 64, ε'⟩ pk := fun pk => by
    funext x s; cases x <;> rfl
  funext x s; cases x
  · rfl
  · rw [hostAll, this]; rfl
end
theorem forges : Forges := by
  intro T a good n N deal pass R A q m meets hL hR calls
  have hk : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have p0 : 0 < (deal.toOuterMeasure {d | pass d}).toReal := ENNReal.toReal_nonneg.lt_of_ne fun z => by simp [← z] at hR
  have R0 : 0 < R := (mul_pos_iff_of_pos_left p0).1 (hR ▸ one_pos)
  have ratio : RatioLe (.ofReal R) (given deal pass) deal := by
    refine (ratioLe_given deal pass).mono (le_of_eq ?_)
    rw [eq_inv_of_mul_eq_one_right hR, ENNReal.ofReal_inv_of_pos p0, ENNReal.ofReal_toReal (event_ne_top _ _)]
  have sends (o) : Sends Sum.isLeft (fun _ : Unit => A o) m := fun _ => by
    convert (calls o).2 using 1; funext x; cases x <;> rfl
  rw [bound]
  set e : ℝ := (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513
  set x := keyOnly (deal.map fun d => (T.seen d.1, d.2)) (forger a N A) with hx
  have e0 : 0 < e := by positivity
  have x0 : 0 ≤ x := ENNReal.toReal_nonneg
  obtain ⟨-, -, c, D, hc, hD, line, touch⟩ := tangent (stages_ok N meets.toMeets hL) (y := R * (x + e)) (by positivity)
  let u := Common.unif (Rho × Mat)
  let F (d : T.Known × Pair) (key : PMF Key) := signer a d.1 (T.seen d.1) N key
  let G (b : Rho × Mat) (d : T.Known × Pair) := law (gameAll (F d (.pure (b, d.2))) (caps n N) (A (T.seen d.1))) (fun _ => none) True
  let S (b : Rho × Mat) (d : T.Known × Pair) := law (beside (F := bare a (T.seen d.1) N) (A (T.seen d.1)) (b, d.2)) (fun _ => none) True
  let X (b : Rho × Mat) (d : T.Known × Pair) := law (forger a N A (T.seen d.1) (b, image b.2 d.2) >>= fun r =>
    accepts call 55 (.of b (image b.2 d.2)) r.1 r.2) (fun _ => none) True
  have f0 : 0 ≤ freshTerm n N q m := by unfold freshTerm; positivity
  have e1 : forgery a N (given deal pass) A = (mean u fun b => mean (given deal pass) (G b)).toReal := by
    refine congrArg ENNReal.toReal (mean_congr u fun b _ => mean_congr _ fun d _ => ?_)
    refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe (PMF.pure_bind (b, d.2) _)) True).symm
    show law (Prog.serve _ _ _ >>= _) _ True = law (Prog.serve _ _ _ >>= _) _ True
    rw [hostAll_eqT a N _ _ _ (.pure (b, d.2)) _ 0 (n.k / 2 ^ 6000)]
    simp only [F, true_and]
    rfl
  have e2 : x = (mean u fun b => mean deal (X b)).toReal :=
    congrArg ENNReal.toReal (mean_congr u fun b _ => mean_map deal (fun d => (T.seen d.1, d.2)) _)
  have one (b d) (h : good d.1 (b, d.2)) : G b d ≤ .ofReal c * S b d + .ofReal (D + freshTerm n N q m) := by
    have := one_key (F := F d (.pure (b, d.2))) (A (T.seen d.1)) rfl h (fresh N meets.toMeets _ _ _) (close N meets hL _ _)
      (div_nonneg hk (pow_nonneg zero_le_two _)) (light N _ _ _) (calls _).1 (sends _) hc hD line
    rw [beside_eqT] at this
    rw [← ENNReal.ofReal_toReal (a := G b d) (law_top _), ← ENNReal.ofReal_toReal (a := S b d) (law_top _), ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (mul_nonneg hc ENNReal.toReal_nonneg) (add_nonneg hD f0)]
    refine ENNReal.ofReal_le_ofReal (this.trans (add_le_add_right (add_le_add_right ?_ _) _))
    simp only [caps, freshTerm, ← mul_div_assoc]
    have : ((((64 + 2) * (64 * (N.L + 1) + 1) + 7) * (m + 2) : ℕ) : ℝ) ≤ (2 ^ 13 * (N.L + 2) * (m + 2) : ℕ) :=
      Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.cast_mul (2 ^ 13 * _), Nat.cast_mul (2 ^ 13), Nat.cast_pow, Nat.cast_add N.L, Nat.cast_add m, Nat.cast_ofNat] at this
    gcongr
  have two (d) : mean u (S · d) ≤ mean u (X · d) + .ofReal e := by
    refine beside_le (F := bare a (T.seen d.1) N) (A (T.seen d.1)) d.2 (light_bareT a N d.1 _) (calls _).1 (sends _) ?_
    have : ((q + (m * (4 * (64 * (N.L + 1) + 1)) + 3) + 1 : ℕ) : ℝ) ≤ (q + 2 ^ 8 * (N.L + 2) * m + 4 : ℕ) :=
      Nat.cast_le.2 (by nlinarith)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (this.trans (le_of_eq ?_)) 2) (by positivity)
    push_cast; ring
  have := average u (G := G) (X := X) hc (add_nonneg hD f0) R0.le e0.le (fun _ _ => PMF.coe_le_one ..) (fun _ _ => PMF.coe_le_one ..)
    ratio one two
  rw [← e1, ← e2] at this
  simp only [stages, chain, Real.rpow_one, add_zero] at touch
  rw [mul_assoc _ R, JointTest.spoilt]
  linarith

/-! ## The forger's calls -/
variable {T : Test} (a : Turn T) (N : Test.Counts) (o : T.Open) (k : Public)
/-- The plans of the started attempts. -/
def plans (s : ℕ → Option (T.Plan × Set T.Member)) : ℕ → Option T.Plan := fun b => (s b).map (·.1)
theorem plans_update (s : ℕ → Option (T.Plan × Set T.Member)) (b : ℕ) (z) : plans (update s b (some z)) = update (plans s) b (some z.1) :=
  funext fun c => by by_cases e : c = b <;> simp [plans, e]
def spentT (L : ℕ) : Act T → ℕ | .inl x => spent L x | .inr _ => 0
theorem calls_fakeT (L : ℕ) (x : Act T) (z : T.Plan) : (fake a o L k x z).Calls (fun _ => true) (spentT L x) := by
  rcases x with x | x
  swap; · exact fun _ => trivial
  cases x with
  | last i tw msg shift =>
    refine Prog.Calls.bind_le (a := 64 * L) (b := 0) ?_ (fun kept => ?_) le_rfl
    · cases z.ahead.bind (·.pick) with
      | none => trivial
      | some p => exact ((calls_roundT o k z.toSeen i shift p).firstSome L).mono (by rw [mul_comm])
    · cases kept with
      | none => exact fun _ => trivial
      | some r => trivial
  | start A => exact calls_fake o k L (.start A) z
  | toss e => exact calls_fake o k L (.toss e) z
  | draw i tw => exact calls_fake o k L (.draw i tw) z
  | score i c => exact calls_fake o k L (.score i c) z
  | release π => exact calls_fake o k L (.release π) z
theorem leaves_fakeT (L : ℕ) (x : Act T) (z : T.Plan) {out} (h : Allows a z.toSeen out x) :
    Leaves (fun r => spentT L x + 2 * r.1.2.length + owed L (some r.2) ≤ owed L (some z)) (fake a o L k x z) := by
  rcases x with x | x
  swap; · exact fun _ => by simp [Leaves, spentT, Prog.bind]
  cases x with
  | last i tw msg shift =>
    refine JointTest.Proof.leaves_bind _ fun _ => JointTest.Proof.leaves_bind _ fun r => ?_
    show 64 * L + 2 * 1 + owed L (some _) ≤ _
    simp [owed, h.1.2.2.2, h.1.2.2.1]
  | release π => show 0 + 2 * 0 + owed L (some _) ≤ _; simp [owed]
  | start => exact h.elim
  | toss e => exact leaves_fake o k L (.toss e) z h
  | draw i tw => exact leaves_fake o k L (.draw i tw) z h.1
  | score i c => exact leaves_fake o k L (.score i c) z h
theorem spends_simulatorT (x : Call T) (s : Slots T T.Plan) (hs : JointTest.Proof.Capped N (plans s.1)) (n : ℕ) :
    Law.Spends (fun _ => true) (simulator a o N k x s) (debt N (plans s.1) + n)
      fun r m => JointTest.Proof.Capped N (plans r.2.1) ∧ 2 * r.1.2.length + debt N (plans r.2.1) + n ≤ m := by
  rcases x with u | ⟨b, x⟩
  · exact ⟨hs, by simp⟩
  · rw [simulator]
    rcases e : s.1 b with _ | z
    · rw [route_none e]
      have e' : plans s.1 b = none := by simp [plans, e]
      cases starts x with
      | none =>
        have u : update s.1 b none = s.1 := by rw [← e, update_eq_self]
        simp only [Option.map_none, u, ite_self]; exact ⟨hs, by simp⟩
      | some A =>
        refine ⟨?_, ?_⟩ <;> dsimp only [Option.map_some] <;> split_ifs with c
        · rw [plans_update]; exact capped_update N hs c _
        · exact hs
        · have := debt_update N (s := plans s.1) c (some { team := A })
          simp only [e', owed, if_true] at this
          simp only [List.length_nil, plans_update]; omega
        · simp
    · rw [route_some e]
      have e' : plans s.1 b = some z.1 := by simp [plans, e]
      split_ifs with c
      · have ha : b < N.a := not_le.1 fun l => by rw [hs b l] at e'; cases e'
        have le : spentT N.L x ≤ owed N.L (some z.1) ∧ owed N.L (some z.1) ≤ debt N (plans s.1) := by
          refine ⟨?_, e' ▸ single_le_sum (f := fun b => owed N.L (plans s.1 b)) (fun _ _ => Nat.zero_le _) (mem_range.2 ha)⟩
          have := c.1
          rcases x with x | x
          · cases x <;> simp_all [spentT, spent, owed, Allows, Seen.Allows]
          · exact Nat.zero_le _
        refine spends_bind (spends_mono (spends_of (calls_fakeT a o k N.L x z.1) (leaves_fakeT a o k N.L x z.1 c.1)
          (debt N (plans s.1) + n - spentT N.L x)) (by omega) fun r m m' l y => ⟨?_, ?_⟩)
        · show JointTest.Proof.Capped N (plans (update s.1 b (some (r.2, mark z.2 x))))
          rw [plans_update]; exact capped_update N hs ha _
        have := debt_update N (s := plans s.1) ha (some r.2)
        rw [e'] at this
        have := y.1; have := y.2
        show 2 * r.1.2.length + debt N (plans (update s.1 b (some (r.2, _)))) + n ≤ m'
        rw [plans_update]
        show 2 * r.1.2.length + debt N (update (plans s.1) b (some r.2)) + n ≤ m'
        omega
      · exact ⟨hs, by simp⟩
theorem calls_runT {α : Type} (A : Prog (Bytes ⊕ Call T) (Two (fun _ => Out) (Answer T)) α) {q : ℕ} (h : Law.Calls Sum.isLeft A q) (s)
    (hs : JointTest.Proof.Capped N (plans s.1.1)) :
    Law.Calls (fun _ => true) (A.serve (simHost (bare a o N) k) s) (q + debt N (plans s.1.1)) := by
  induction A generalizing q s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb) s hs
  | ask x f ih =>
    have fin {p : P (Two (fun _ => Out) (Answer T) x × (bare a o N).Sim × List Bytes × Table)} {n}
        (hp : Law.Spends (fun _ => true) p n fun r m => Law.Calls (fun _ => true) ((f r.1).serve (simHost (bare a o N) k) r.2) m) :
        Law.Calls (fun _ => true) (p.bind fun r => (f r.1).serve (simHost (bare a o N) k) r.2) n := by
      induction p generalizing n with
      | ret a => exact hp
      | draw l g ih => exact fun b hb => ih b (hp b hb)
      | ask y g ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    refine fin ?_
    rcases x with x | x
    · have l : 1 ≤ q := h.1
      refine spends_bind (spends_mono (spends_of (calls_read s.2.2 x) (leaves_true _) (q - 1 + debt N (plans s.1.1))) (by omega)
        fun r m m' e y => Law.calls_mono (ih r (h.2 r) s hs) (y.1.trans e))
    · refine spends_bind (spends_via (Q := Unit) (R := fun _ => Unit) (spends_mono (spends_simulatorT a N o k x s.1 hs q) (by omega)
        fun r m m' e y => spends_bind (spends_mono (spends_of (calls_record k.pk r.1.2 s.2) (leaves_true _) (q + debt N (plans r.2.1)))
          (by have := y.2; omega) fun t a b e' y' => Law.calls_mono (ih r.1.1 (h.2 _) (r.2, t) y.1) (y'.1.trans e'))))
theorem forgerCalls : ForgerCalls := by
  intro T a N A q m h o k
  have := calls_runT a N o k (A o) (h o).1 ((fun _ => none, 0), [], fun _ => none) fun _ _ => rfl
  simp only [debt, plans, Option.map_none, owed, sum_const, card_range, _root_.smul_eq_mul] at this
  rw [mul_comm] at this
  unfold forger toNma
  generalize (A o).serve _ _ = p at this ⊢
  generalize q + _ = n at this ⊢
  induction p generalizing n with
  | ret a => trivial
  | draw l g ih => exact fun b hb => ih b _ (this b hb)
  | ask y g ih => exact ⟨this.1, fun r => ih r _ (this.2 r)⟩

end Pingo.Robust.Proof
