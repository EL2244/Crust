import Aggregate.Witness.Strength
import Aggregate.Witness.Quantum
/-! Controls that pin the moves and the budgets of the quantum games. -/
noncomputable section
namespace Aggregate.Quantum.Tables.Witness
open Classical Common _root_.Quantum Form Aggregate.Witness Quantum.Witness

/-- A form whose check accepts the one valid signature beside the table's bit, after a registration. -/
abbrev busy : Form stamp (bit (unif Bool)) :=
  ⟨Bool, Unit, Unit, Unit, bare (fun x (w : Bool × Bool) => w = (true, x)) fun x w => w = (true, x), fun _ => False,
    fun _ l _ => l ≠ [], fun T _ _ => T (), fun _ => [((), [])], fun _ _ => (), fun _ _ => {()}, fun _ _ _ => (), fun _ _ _ => true⟩
/-- One layer of reads and one of queries, then one classical call of the hash, one read, a signature on another message, a
corruption of another key and a registration. It hands in the signature and the bit. -/
def mover : Reader 2 (Layout.short busy fun _ => [()]) Unit 1 := ⟨Pi.single 0 1, fun _ =>
  .layer Finset.univ (fun _ => .ask (.inl (.inr (.inl ()))) fun _ => .ret 1) <| .layer Finset.univ query <|
  .ask (.inr ()) fun _ => .ask (.inl (.inr (.inl ()))) fun x => .ask (.inl (.inl (.sign 0 [0]))) fun s =>
  .ask (.inl (.inl (.corrupt 1))) fun _ => .ask (.inl (.inl (.register ()))) fun _ => .ret ((), Option.getD (α := Bool) s false, x)⟩
/-- The reader keeps a budget, and fails it with any count lowered. Given both tables it keeps the counts on the hash and no
lower ones. It wins with certainty. -/
def Pins : Prop := mover.Meets ⟨1, 1, 1, 1, 1, 1, 2, 0⟩ ∧
  (∀ b ∈ [(⟨0, 1, 1, 1, 1, 1, 2, 0⟩ : Budget), ⟨1, 0, 1, 1, 1, 1, 2, 0⟩, ⟨1, 1, 0, 1, 1, 1, 2, 0⟩, ⟨1, 1, 1, 0, 1, 1, 2, 0⟩,
    ⟨1, 1, 1, 1, 0, 1, 2, 0⟩, ⟨1, 1, 1, 1, 1, 0, 2, 0⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0⟩], ¬ mover.Meets b) ∧
  (mover.whole.Meets 1 1 1 ∧ ¬ mover.whole.Meets 0 1 1 ∧ ¬ mover.whole.Meets 1 0 1 ∧ ¬ mover.whole.Meets 1 1 0) ∧
  advantage mover.whole.shadow.machine = 1

theorem hashing {σ β : Type} {U : ℕ} (h : (x : busy.Call U) → σ → Closed (Call.Answer x × σ))
    (p : Prog (busy.Call U ⊕ Unit) (Two Call.Answer fun _ => ZMod 2) β) (hp : p.Calls (·.isLeft) 0) (log v) (f : _ → ENNReal)
    (hf : ∀ a l, f ((a, l), v) = 1) : wp ((p.serve (keeps fun _ => unif (ZMod 2)) log).serve h v) f = 1 := by
  induction p generalizing log with
  | ret a => exact hf _ _
  | draw μ k ih => simp only [serve_draw, wp_draw, fun b => ih b (hp b) log, mul_one, PMF.tsum_coe]
  | ask x k ih =>
    rcases x with x | x
    · exact absurd hp.1 (by simp)
    simp only [serve_ask, keeps]
    cases log x
    · simp only [map_eq, sample_bind, draw_bind, ret_bind, serve_draw, wp_draw, fun r l => ih r (hp.2 r) l, mul_one, PMF.tsum_coe]
    · simp only [pure_eq, ret_bind, fun r l => ih r (hp.2 r) l]

theorem pins : Pins := by
  have ne : ¬ ((fun _ => .ask (.inl (.inr (.inl ()))) fun _ => .ret 1 : Unit → Prog ((busy.Call 2 ⊕ (Unit ⊕ Unit)) ⊕ Unit)
      (Two (Two Call.Answer (Layout.short busy fun _ => [()]).Value) fun _ => ZMod 2) (ZMod 2)) = query) := fun h => by
    have := congrFun h ()
    cases this
  have one : mass mover.start = 1 := by
    rw [mass, Finset.sum_eq_single 0 (fun z _ hz => by simp [mover, hz]) (by simp)]
    simp [mover]
  have met : mover.Meets ⟨1, 1, 1, 1, 1, 1, 2, 0⟩ := ⟨one, fun _ _ => trivial, fun _ =>
    ⟨(if_neg ne).mpr ⟨fun _ => ⟨⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, le_rfl, le_rfl,
      (if_pos rfl).mpr ⟨le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩,
    fun _ _ _ _ _ => le_rfl⟩⟩
  have tree (pk T s) : mover.whole.tree pk T s = .act 0 (fun _ => adding Finset.univ fun _ => 1) fun _ => .layer Finset.univ query <|
      .ask (.inr ()) fun _ => .ask (.inl (.sign 0 [0])) fun s => .ask (.inl (.corrupt 1)) fun _ => .ask (.inl (.register ())) fun _ =>
        .ret ((), Option.getD (α := Bool) s false, T ()) :=
    (if_neg ne).trans (congrArg _ (funext fun _ => if_pos rfl))
  refine ⟨met, fun b hb h => ?_, ⟨(given_claim mover _ met).1, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.2.2 fun _ => ()
    obtain ⟨-, a, a', h1⟩ := (if_neg ne).mp h1
    obtain ⟨c, c', c'', -⟩ := (if_pos rfl).mp h1
    have d := (h2.2 0).1
    have e := h3 0 true none () ()
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.not_succ_le_zero 0 c, Nat.not_succ_le_zero 0 c', Nat.not_succ_le_zero 0 c'', Nat.not_succ_le_zero 0 a,
      Nat.not_succ_le_zero 0 a', Nat.not_succ_le_zero 0 d, Nat.not_succ_le_self 1 e]
  iterate 3
    have := (h.2 (fun _ => ()) (fun _ => true) ()).2
    rw [tree] at this
    obtain ⟨-, a, b, c, -⟩ := this.2 0
    first | exact Nat.not_succ_le_zero 0 a | exact Nat.not_succ_le_zero 0 b | exact Nat.not_succ_le_zero 0 c
  have all : ∀ {α : Type} (μ : PMF α) (f : α → ENNReal), (∀ a, f a = 1) → ∑' a, μ a * f a = 1 := fun μ f h => by
    simp only [h, mul_one, PMF.tsum_coe]
  rw [advantage_eq, onTables, congrArg (wp _) (funext (g := fun _ => 1) fun keys => all _ _ fun T => all _ _ fun s => ?_),
    wp_const, ENNReal.toReal_one]
  simp only [play, Form.Adversary.machine, Quantum.Adversary.shadow]
  rw [tree]
  simp only [Tree.shadow, bind_eq, pure_eq, serve_draw, draw_bind, wp_draw, serve_bind, wp_bind, wp_ret]
  refine all _ _ fun _ => hashing _ _ ?_ _ _ _ fun a l => ?_
  · have many : ∀ (n : ℕ) (f : Fin n → Prog (busy.Call 2 ⊕ Unit) (Two Call.Answer fun _ => ZMod 2) (ZMod 2)),
        (∀ i, (f i).Calls (·.isLeft) 0) → (each n f).Calls (·.isLeft) 0 := fun n => by
      induction n with
      | zero => exact fun _ _ => trivial
      | succ n ih => exact fun f h => calls_bind (a := 0) (b := 0) (h _) fun _ => calls_bind (a := 0) (b := 0) (ih _ fun _ => h _) fun _ => trivial
    exact calls_bind (a := 0) (b := 0) (many _ _ fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial
  · simp only [serve_ask, keeps]
    cases l () <;> simp only [map_eq, sample_bind, draw_bind, ret_bind, serve_draw, wp_draw, pure_eq, call_bind, serve_ask, serve_ret, host,
      bind_eq, ask_bind, inside_closed, wp_ret, Run.Forges, if_false] <;> simp [ind, ENNReal.mul_inv_cancel]
end Aggregate.Quantum.Tables.Witness
