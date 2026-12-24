import Ml87.Glaze.Centred.JointTest.Proof.Hosts
import Ml87.Glaze.Common.Ladder.Proof.Forgery
import Ml87.Glaze.Common.KeyOnly.Proof.Count
import Ml87.Glaze.Common.Tools.Same
-- A copy of `Glaze.Centred.JointTest.Proof.Ends` at the constants of ML-DSA-87.
/-! # The end of the reduction and its calls -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Function Classical Test
open Finset hiding image
open scoped ENNReal

theorem pr_same {p p' : P Prop} (e : p.Same p') : Pr p = Pr p' := by
  rw [← World.rom_pr, ← World.rom_pr]; exact e.pr _
theorem ends : Ends := by
  intro K B
  refine ⟨fun deal => ?_, fun known χ u D => ?_⟩
  · have h := Ladder.uniform_le (W := World.rom) Ladder.worlds.1.1 true 75 fun k => sample (deal.map (·.1)) >>= fun κ => B κ k
    have e : Ladder.toStmsis World.rom true (fun k => sample (deal.map (·.1)) >>= fun κ => B κ k) = solving (deal.map (·.1)) B := by
      funext a t; simp only [Ladder.toStmsis, solving, bind_assoc, shown, if_true]; rfl
    rw [e] at h
    have e' : Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal; accepting B d.1 a (← sample (Common.unif _))) =
        World.rom.env.Pr (do
          let a ← World.rom.matrix
          Ladder.toMlwe World.rom true 75 (fun k => sample (deal.map (·.1)) >>= fun κ => B κ k) a (← sample (Common.unif _))) := by
      rw [← World.rom_pr]
      refine Prog.Same.pr (Prog.Same.right _ fun a => (Prog.Same.sample_swap _ _ _).trans (Prog.Same.right _ fun t => ?_)) _
      simp only [Ladder.toMlwe, bind_assoc, shown, if_true]
      exact (Prog.Same.sample_map deal (·.1) fun κ => accepting B κ a t).symm
    have e'' : keyOnly deal B =
      Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample deal; accepting B d.1 a (image a.2 d.2)) := rfl
    rw [decides, e', e'']; linarith
  · rw [decides, World.mlwe, lwe, ← World.rom_pr, ← World.rom_pr]
    refine congrArg₂ _ (Prog.Same.pr (Prog.Same.right _ fun a => ?_) _) (Prog.Same.pr (Prog.Same.right _ fun a => ?_) _)
    · refine (Prog.Same.sample_bind _ _ _).trans (.trans ?_ (Prog.Same.sample_swap known χ fun κ s =>
        D κ a (image a.2 s + image a.2 (u κ))))
      refine Prog.Same.right _ fun κ => (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun s => ?_)
      rw [← Ladder.image_add]
      exact Prog.Same.sample_pure _ _
    · refine (Prog.Same.sample_bind _ _ _).trans (.trans ?_ (Prog.Same.sample_swap known (Common.unif _) fun κ t =>
        D κ a (t + image a.2 (u κ))))
      refine Prog.Same.right _ fun κ => (Prog.Same.sample_bind _ _ _).trans (.trans (Prog.Same.right _ fun s =>
        Prog.Same.sample_pure _ _) ((Prog.Same.sample_const χ (sample (Common.unif _) >>= D κ a)).trans ?_))
      exact (Prog.Same.sample_unif_equiv (Equiv.addRight (image a.2 (u κ))) (D κ a)).symm

/-! ## Calls -/
variable {T : Test} (N : Counts) (o : T.Open) (k : Public)
/-- The calls that an attempt may still cost. -/
def owed (L : ℕ) : Option T.Plan → ℕ
  | none => 64 * (L + 1) + 2
  | some z => (if z.tossed = none then 64 else 0) + if z.closed = none then 64 * L + 2 else 0
/-- The calls of one step. -/
def spent (L : ℕ) : T.Act → ℕ | .toss _ => 64 | .last .. => 64 * L | _ => 0
theorem calls_balls (y : Fin 64 → Out) : (challenges call y : OnBall _).Calls (fun _ => true) 64 :=
  (Prog.Calls.each (a := 1) fun _ => (Prog.Calls.call_one _).map).mono (by norm_num)
theorem calls_fake (L : ℕ) (x : T.Act) (z : T.Plan) : (T.fake o L k x z).Calls (fun _ => true) (spent L x) := by
  cases x with
  | start A => trivial
  | toss e =>
    refine Prog.Calls.ite (fun _ => trivial) (Prog.Calls.bind_le (a := 64) (b := 0) (fun _ _ => ?_) (fun _ _ => trivial) le_rfl)
    exact (calls_balls _).bind_le (b := 0) (fun _ => trivial) le_rfl
  | draw i tw => exact fun _ => trivial
  | last i tw msg shift =>
    refine Prog.Calls.bind_le (a := 64 * L) (b := 0) ?_ (fun kept => ?_) le_rfl
    · cases z.ahead.bind (·.pick) with
      | none => trivial
      | some p =>
        refine (Prog.Calls.firstSome (a := 64) (fun _ _ _ => ?_) L).mono (by rw [mul_comm])
        exact (calls_balls _).bind_le (b := 0) (fun _ => trivial) le_rfl
    · cases kept with
      | none => exact fun _ => trivial
      | some r => trivial
  | score i c =>
    refine Prog.Calls.ite ?_ trivial
    cases z.ahead with
    | none => exact fun _ => trivial
    | some a => trivial
  | release π => trivial
theorem leaves_fake (L : ℕ) (x : T.Act) (z : T.Plan) (h : z.toSeen.Allows x) :
    Leaves (fun r => spent L x + 2 * r.1.2.length + owed L (some r.2) ≤ owed L (some z)) (T.fake o L k x z) := by
  cases x with
  | start A => exact h.elim
  | toss e =>
    have last (w : Option T.Toss) (z' : T.Plan) (a : z'.tossed ≠ none) (b : z'.closed = z.closed) :
        spent L (.toss e : T.Act) + 2 * ([] : Writes).length + owed L (some z') ≤ owed L (some z) := by
      simp [spent, owed, a, b, h.1]
    rw [fake]; split_ifs
    · refine leaves_bind _ fun ω => ?_
      exact last (some ω) { z with tossed := some (e, ω) } (by simp) rfl
    · generalize T.picking z.team k = pk
      refine leaves_bind pk fun ⟨p, y⟩ => ?_
      refine leaves_bind (sample _) fun ⟨ω, v⟩ => ?_
      exact last (some ω) { z with tossed := some (e, ω), ahead := some ⟨p, y, v⟩ } (by simp) rfl
  | draw i tw => exact leaves_bind _ fun w => by simp [Leaves, pure, spent, owed]
  | last i tw msg shift =>
    refine leaves_bind _ fun _ => leaves_bind _ fun r => ?_
    show 64 * L + 2 * 1 + owed L (some _) ≤ _
    simp [owed, h.2.2.2, h.2.2.1]
  | score i c =>
    rw [fake]; split_ifs
    · exact leaves_bind _ fun v => by simp [Leaves, pure, spent, owed]
    · simp [Leaves, pure, spent, owed]
  | release π => simp [fake, Leaves, pure, spent, owed]
/-- The calls that all attempts may still cost. -/
def debt (s : ℕ → Option T.Plan) : ℕ := ∑ a ∈ range N.a, owed N.L (s a)
/-- Only numbers below the cap hold attempts. -/
def Capped (s : ℕ → Option T.Plan) : Prop := ∀ a, N.a ≤ a → s a = none
theorem debt_update {s : ℕ → Option T.Plan} {a : ℕ} (ha : a < N.a) (z) :
    debt N (update s a z) + owed N.L (s a) = debt N s + owed N.L z := by
  have m := mem_range.2 ha
  rw [debt, debt, ← add_sum_erase _ _ m, ← add_sum_erase _ _ m, update_self,
    sum_congr rfl fun b hb => by rw [update_of_ne (ne_of_mem_erase hb)]]
  omega
theorem capped_update {s : ℕ → Option T.Plan} (h : Capped N s) {a : ℕ} (ha : a < N.a) (z) : Capped N (update s a z) :=
  fun b hb => by rw [update_of_ne (by omega)]; exact h b hb
theorem spends_simulator (x : T.Call) (s) (hs : Capped N s.1) (n : ℕ) : Law.Spends (fun _ => true) (T.simulator o N k x s) (debt N s.1 + n)
    fun r m => Capped N r.2.1 ∧ 2 * r.1.2.length + debt N r.2.1 + n ≤ m := by
  rcases x with u | ⟨a, x⟩
  · exact ⟨hs, by simp⟩
  · rcases e : s.1 a with _ | z
    · cases x with
      | start A =>
        simp only [simulator, route, e]
        refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs with c
        · exact capped_update N hs c _
        · exact hs
        · have := debt_update N (s := s.1) c (some { team := A })
          simp only [e, owed, if_true] at this
          simp only [List.length_nil]; omega
        · simp
      | _ => simp only [simulator, route, e]; exact ⟨hs, by simp⟩
    · simp only [simulator, route, e]
      split_ifs with c
      · have ha : a < N.a := not_le.1 fun l => by rw [hs a l] at e; cases e
        have le : spent N.L x ≤ owed N.L (some z) ∧ owed N.L (some z) ≤ debt N s.1 := by
          refine ⟨?_, e ▸ single_le_sum (f := fun a => owed N.L (s.1 a)) (fun _ _ => Nat.zero_le _) (mem_range.2 ha)⟩
          have := c.1
          cases x <;> simp_all [spent, owed, Seen.Allows] <;> omega
        refine spends_bind (spends_mono (spends_of (calls_fake o k N.L x z) (leaves_fake o k N.L x z c.1)
          (debt N s.1 + n - spent N.L x)) (by omega) fun r m m' l y => ⟨capped_update N hs ha _, ?_⟩)
        have := debt_update N (s := s.1) ha (some r.2)
        rw [e] at this
        have := y.1; have := y.2
        show 2 * r.1.2.length + debt N (update s.1 a (some r.2)) + n ≤ m'
        omega
      · exact ⟨hs, by simp⟩
theorem calls_record (pk : PK) (l : Writes) (s) : (record pk l s).Calls (fun _ => true) (2 * l.length) := by
  induction l generalizing s with
  | nil => trivial
  | cons e l ih => exact (Prog.Calls.digest (calls_read s.2) pk e.1).bind_le (fun _ => ih _) (by rw [List.length_cons]; omega)
theorem spends_via {Q α : Type} {R : Q → Type} {p : Prog Dig (fun _ => Out) α} {n : ℕ} {P : α → ℕ → Prop}
    (h : Law.Spends (fun _ => true) p n P) : Law.Spends (fun _ => true) (p.via fun ct => (call (List.ofFn ct) : Common.P Out)) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_run {α : Type} (A : Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) α) {q : ℕ} (h : Law.Calls Sum.isLeft A q) (s)
    (hs : Capped N s.1.1) : Law.Calls (fun _ => true) (A.serve (simHost (T.bare o N) k) s) (q + debt N s.1.1) := by
  induction A generalizing q s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb) s hs
  | ask x f ih =>
    have fin {p : P (Two (fun _ => Out) T.Reply x × (T.bare o N).Sim × List Bytes × Table)} {n}
        (hp : Law.Spends (fun _ => true) p n fun r m => Law.Calls (fun _ => true) ((f r.1).serve (simHost (T.bare o N) k) r.2) m) :
        Law.Calls (fun _ => true) (p.bind fun r => (f r.1).serve (simHost (T.bare o N) k) r.2) n := by
      induction p generalizing n with
      | ret a => exact hp
      | draw l g ih => exact fun b hb => ih b (hp b hb)
      | ask y g ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    refine fin ?_
    rcases x with x | x
    · have l : 1 ≤ q := h.1
      refine spends_bind (spends_mono (spends_of (calls_read s.2.2 x) (leaves_true _) (q - 1 + debt N s.1.1)) (by omega)
        fun r m m' e y => Law.calls_mono (ih r (h.2 r) s hs) (y.1.trans e))
    · refine spends_bind (spends_via (Q := Unit) (R := fun _ => Unit) (spends_mono (spends_simulator N o k x s.1 hs q) (by omega)
        fun r m m' e y => spends_bind (spends_mono (spends_of (calls_record k.pk r.1.2 s.2) (leaves_true _) (q + debt N r.2.1))
          (by have := y.2; omega) fun t a b e' y' => Law.calls_mono (ih r.1.1 (h.2 _) (r.2, t) y.1) (y'.1.trans e'))))
theorem forgerCalls : ForgerCalls := by
  intro T N A q m h o k
  have := calls_run N o k (A o) (h o).1 ((fun _ => none, 0), [], fun _ => none) fun _ _ => rfl
  simp only [debt, owed, sum_const, card_range, smul_eq_mul] at this
  rw [mul_comm] at this
  unfold forger toNma
  generalize (A o).serve _ _ = p at this ⊢
  generalize q + _ = n at this ⊢
  induction p generalizing n with
  | ret a => trivial
  | draw l g ih => exact fun b hb => ih b _ (this b hb)
  | ask y g ih => exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
end JointTest.Proof
