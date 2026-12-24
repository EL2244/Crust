import JointTest.Quantum.Statement
import JointTest.Quantum.Proof.Pass
import JointTest.Proof.Ends
import Quantum.Lift.Proof.Recipe
import Common.OracleGames.Proof.AlikeLaw
/-! # The game and the solvers around a quantum adversary, and the two terms in numbers -/
noncomputable section
namespace JointTest.Quantum.Proof
open Common Common.KeyOnly Function Classical _root_.Quantum _root_.Quantum.Lifting
open scoped ENNReal

theorem met : Met := fun T α m => ⟨fun A q d h c s => ⟨sharp_bounds c, s⟩, fun A q calls => by
  have sends : Sends Sum.isLeft A m := fun o => by convert (calls o).2 using 1; funext x; cases x <;> rfl
  refine ⟨⟨(Hop.meets _ _ _ _ _).1 _ q fun o => (calls o).1, sends⟩, ?_⟩
  let B : Player T α := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (A i) .ret⟩
  have e : B.shadow = A := funext fun i => (shadow_after ..).trans (bind_ret _)
  exact ⟨B, e, ⟨by simp [B, mass], fun i => caps_after.2 (Law.spends_of_calls (calls i).1 le_rfl fun _ _ _ => trivial)⟩, e ▸ sends⟩⟩

theorem played : Played := by
  intro T N deal α last
  have run (A) : T.play N deal A >>= last = (game T N deal last).run A () := by
    refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun d => ?_))
    refine Eq.trans (Law.bind_assoc (Prog.serve _ (A (T.seen d.1)) _) (fun r => pure (r.1, (a, d.2), r.2)) last) ?_
    exact carried (K := T.Known × Key) (R := Two (fun _ : Bytes => Out) T.Reply) (fun u => hostAll (T.signer u.1 (T.seen u.1) N (pure u.2)) ⟨N.a, 64, 0⟩ u.2) (d.1, a, d.2) _ _
      fun r s => last (r, s.1.2, s.2)
  have pw : Law.Pointwise Sum.isLeft (fun _ => true) 1 (game T N deal last).host := fun x s hx => by
    rcases x with x | x
    exacts [⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, nomatch hx]
  refine ⟨run, advantages.1 _, fun A q d h M u => ?_⟩
  have meets : (A.inside (game T N deal last)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩
  have b := born _ _ _ _ _ _ M _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have alike : Alike ((game T N deal last).run A.shadow ()) ((A.inside (game T N deal last)).shadow ()) := by
    refine (congrArg (Alike _) (shadow_after _ _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve _ (u.2 y.1) (fun f v => stays_plain pw v) _ _
  have same : World.rom.env.law ((game T N deal last).run A.shadow ()) = World.rom.env.law ((A.inside (game T N deal last)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ (alike.lawWith_eq _ s))
  rw [run, ← World.rom_pr]
  show (World.rom.env.law _ True).toReal = _
  rw [same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
  rfl

section
open JointTest.Proof
variable {T : Test} (N : Test.Counts)
/-- A step of the simulator pays its calls from the debt of the attempts. -/
theorem spends_host (o : T.Open) (k : Public) (x : T.Call) (s) (hs : Capped N s.1.1) (n : ℕ) :
    Law.Spends (fun _ => true) (simHost (T.bare o N) k (.inr x) s) (debt N s.1.1 + n) fun r m => Capped N r.2.1.1 ∧ debt N r.2.1.1 + n ≤ m :=
  spends_bind (spends_via (Q := Unit) (R := fun _ => Unit) (spends_mono (spends_simulator N o k x s.1 hs n) le_rfl
    fun r m m' e y => spends_bind (spends_mono (spends_of (calls_record k.pk r.1.2 s.2) (leaves_true _) (debt N r.2.1 + n))
      (by have := y.2; omega) fun t a b e' y' => ⟨y.1, y'.1.trans e'⟩)))
theorem own_host {α : Type} (y : T.Open × Public) (p : Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) α) (s) (hs : Capped N s.1.1) :
    Law.Own Sum.isLeft (fun _ => true) (fun x (u : (T.Open × Public) × ((ℕ → Option T.Plan) × ℕ) × List Bytes × Table) =>
      (fun r => (r.1, u.1, r.2)) <$> simHost (T.bare u.1.1 N) u.1.2 x u.2) p (y, s) (debt N s.1.1) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b _ => ih b s hs
  | ask x f ih =>
    rcases x with x | x
    · exact (if_pos rfl).mpr fun r => ih r s hs
    · exact (if_neg Bool.false_ne_true).mpr (Law.spends_map.2 ((spends_host N y.1 y.2 x s hs 0).imp fun r m h => (ih r.1 r.2 h.1).mono h.2))
end
theorem solvers : Solvers := by
  intro T N all e
  refine ⟨fun J β pre last => ?_, fun r k => ⟨trivial, ⟨by simp [all], fun _ => ⟨by simp [all], fun _ => ⟨by simp [all], fun _ => ⟨by simp [all], fun _ => trivial⟩⟩⟩⟩,
    ⟨by simp [all], fun _ => ⟨by simp [all], fun _ => ⟨by simp [all], fun _ => trivial⟩⟩⟩⟩,
    fun A => ⟨fun o k => ?_, fun o a t => ?_, fun known a t => ?_, fun known u a t => ?_⟩⟩
  · intro c
    have one (V : Type) (enc : ∀ x, Two (fun _ => Out) T.Reply x → V) :
        _root_.Quantum.Forwards Sum.isLeft all enc (fun x => enc (.inl x)) c.host := by
      rintro (x | x) s hx
      · cases e : s.2.2.2 x with
        | none => exact .inr ⟨x, id, rfl, by simp only [c, solverCode, simHost, KeyOnly.read, e]; rfl, fun _ => rfl⟩
        | some z => exact .inl ⟨z, by simp only [c, solverCode, simHost, KeyOnly.read, e]; rfl⟩
      · simp at hx
    have paid (A : T.Player (Bytes × Sig)) (j) :
        Law.Spends all (c.first j) 0 fun y _ => Law.Own Sum.isLeft all c.host (A y.1) y.2 e :=
      Law.spends_map.2 (Law.spends_of_calls (p := sample (pre j)) (fun _ _ => trivial) le_rfl fun y _ _ =>
        (own_host N y _ _ fun _ _ => rfl).mono (by simp [e, JointTest.Proof.debt, JointTest.Proof.owed, own, mul_comm]))
    refine ⟨fun p j => ?_, one, paid, fun A q d h n few => ?_⟩
    · refine .trans ?_ (Law.map_bind (fun k : T.Open × Public => (k.1, k, ((fun _ => none, 0), [], fun _ => none))) (sample (pre j)) _).symm
      refine congrArg (sample (pre j)).bind (funext fun k => .trans (Law.map_bind Prod.fst _ _) ?_)
      exact carried (K := T.Open × Public) (R := Two (fun _ : Bytes => Out) T.Reply) (σ := ((ℕ → Option T.Plan) × ℕ) × List Bytes × Table)
        (fun y => simHost (T.bare y.1 N) y.2) k (p k.1) _ fun r s => last r s.1.2
    · have s := serve _ _ _ _ _ _ _ _ A c Sum.isLeft all q d h 0 e n (paid A.shadow) fun _ _ => few _ _
      refine ⟨fun enc u => ?_, fun u => ?_⟩
      · obtain ⟨w, same⟩ := s.2 enc _ u (one _ enc)
        exact ⟨⟨w.1, fun j => (w.2 j).mono (by omega)⟩, same⟩
      · obtain ⟨w, same⟩ := s.1 1 u (pointwise_one (one Unit fun _ _ => ()))
        exact ⟨⟨w.1, fun j => (w.2 j).mono (by omega)⟩, same⟩
  · exact (Prog.Same.of_eq (bind_pure _).symm).trans (Prog.Same.sample_pure (o, k) fun y => T.forger N A y.1 y.2 >>= pure).symm
  · exact (Prog.Same.sample_pure (o, a, t) fun y => T.forger N A y.1 y.2 >>= fun r => accepts call 55 (Public.pk y.2) r.1 r.2).symm
  · refine Prog.Same.trans ?_ (Prog.Same.sample_map known (·, a, t) _).symm
    exact .of_eq (by simp only [solving, lastTarget, map_eq_pure_bind]; rfl)
  · exact (Prog.Same.sample_map known (fun κ => ((κ, a, t + image a.2 (u κ)) : T.Open × Public))
      fun y => T.forger N A y.1 y.2 >>= fun r => accepts call 55 (Public.pk y.2) r.1 r.2).symm

set_option exponentiation.threshold 6000 in
theorem sizes : Sizes := by
  intro n N q d h m k0 k2 ha hL hq hd hh hm
  have root {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : √x ≤ b := Real.sqrt_le_iff.2 ⟨hb, h⟩
  have c₁ : (((66 * own N + 7) * (m + 2) : ℕ) : ℝ) ≤ 2 ^ 112 := by
    exact_mod_cast (Nat.mul_le_mul (show 66 * own N + 7 ≤ 2 ^ 31 by unfold own; omega) (show m + 2 ≤ 2 ^ 81 by omega))
  have c₂ : ((m * (4 * own N) + 3 + h : ℕ) : ℝ) ≤ 2 ^ 108 := by
    have := Nat.mul_le_mul hm (show 4 * own N ≤ 2 ^ 26 + 260 by unfold own; omega)
    exact_mod_cast (show m * (4 * own N) + 3 + h ≤ 2 ^ 108 by omega)
  have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hd.trans hq
  have h' : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have a' : (N.a : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  refine ⟨?_, ?_, fun l => ?_⟩
  · simp only [fresh, sharp, Gains.quantum, Nat.cast_one, one_mul]
    have e : (q + ((((66 * own N + 7) * (m + 2) : ℕ) : ℝ) + h)) * N.a * (n.k / 2 ^ 6000) ≤ (1 / 2 ^ 2899) ^ 2 :=
      (mul_le_mul (mul_le_mul (show _ ≤ (2 : ℝ) ^ 129 by linarith) a' (by positivity) (by positivity))
        (div_le_div_of_nonneg_right k2 (by positivity)) (by positivity) (by positivity)).trans (by norm_num)
    have r := root (by positivity) e
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), max_eq_left (by positivity)]
    refine (add_le_add (add_le_add e (mul_le_mul_of_nonneg_left r zero_le_two)) e).trans (by norm_num)
  · refine (add_le_add_left (max_le (c := (2 * (3 * 2 ^ 127) + 2 ^ 108) ^ 2 * ((2 ^ 128 + 2 ^ 108) * (1 / 2 ^ 512)))
      (((min_le_left ..).trans (min_le_right ..)).trans ?_) (by positivity)) _).trans (by norm_num)
    simp only [collisionBound, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, one_mul]
    have : √(2 * (d : ℝ) * q) ≤ 3 * 2 ^ 127 := root (by positivity)
      ((mul_le_mul (mul_le_mul_of_nonneg_left d' zero_le_two) q' (by positivity) (by positivity)).trans (by norm_num))
    rw [← Nat.cast_add]
    gcongr
  · have l' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast l
    have r₁ : √(2 * (d : ℝ) * q) ≤ 3 * 2 ^ 95 := root (by positivity)
      ((mul_le_mul (mul_le_mul_of_nonneg_left l' zero_le_two) q' (by positivity) (by positivity)).trans (by norm_num))
    have r₂ : √((m * (4 * own N) + 3 + h : ℕ) : ℝ) ≤ 2 ^ 54 := root (by positivity) (c₂.trans (by norm_num))
    have b : Hybrid.factor q d ((m * (4 * own N) + 3 + h : ℕ) : ℝ) ≤ 4 * (2 * (3 * 2 ^ 95) + 2 ^ 54) ^ 2 * (2 ^ 128 + 2 ^ 108) :=
      (Hybrid.shape q d _ (by positivity) (by positivity)).2.trans (by gcongr)
    refine (add_le_add_left (max_le (c := 4 * (2 * (3 * 2 ^ 95) + 2 ^ 54) ^ 2 * (2 ^ 128 + 2 ^ 108) * (1 / 2 ^ 512))
      ((min_le_right ..).trans ?_) (by positivity)) _).trans (by norm_num)
    simp only [Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, one_mul]
    rw [← Nat.cast_add]
    gcongr
end JointTest.Quantum.Proof
