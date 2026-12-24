import Refine.MoulinMajorityFull.Stock.Circuits.Proof.Bridge
import Refine.MoulinMajorityFull.Stock.Controls.Proof.Chance
import Refine.MoulinMajorityFull.Stock.Controls.Proof.Quiet
/-! # The program that panics fails the claims -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority TopWitness MeasureTheory
open scoped ENNReal
variable {G : Setup} {R m : ℕ}

/-- The premises, from the counts of calls and the premise on the solvers. -/
theorem meets_of (hR : R ≤ 2 ^ 23) (hm : m ≤ 2 ^ 39) {N h M : ℕ} (hM : M ≤ 4) (hh : h ≤ 4) {A : Attacker (trio R) (Forgery (trio R))}
    (calls : ∀ i, Law.Calls Move.isOra (A i) h) (sends : Sends Move.isOra A M) (sol : Solved (kit R m) N (reading A) 0 0) :
    Meets (kit R m) N A h M := by
  obtain ⟨ok, tk, caps, reach, clash⟩ := kit_meets hR hm hM
  have sz := ceiling_le 128 le_rfl (2 ^ 23) 0 le_rfl _ (kit R m) M 0 0 h 0 0 caps reach clash (by norm_num) (by norm_num) (by omega) hR le_rfl
    (by positivity) le_rfl
  have v : (1.07 : ℝ) * (1 / 2 ^ 82 + 0 + 1.6 * (2 ^ 23 : ℕ) / 2 ^ 128) ≤ 1 / 2 ^ 81 := by norm_num
  refine ⟨ok, tk, caps, reach, clash, calls, by unfold own; omega, sends, sol, sz.2.1.trans v, ?_⟩
  simpa only [Nat.cast_zero] using sz.2.2.trans v
/-- An attacker that meets the premises and wins with chance at least 1/2 refutes the plain bound. -/
theorem not_plain {win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop} {N h M : ℕ}
    {P : (G : Setup) → Program G} {k : Kit G} {A : Attacker G (Forgery G)} (hA : Meets k N A h M) (r : Rest)
    (wins : 1 / 2 ≤ chance k N (P G) r (win k) A) : ¬ PlainFor win N P := fun H => by
  obtain ⟨ok, tk, caps, reach, clash, calls, room, sends, sol, -, low⟩ := hA
  have := wins.trans (((H G k M ok tk caps reach clash r 0 0).2 A h calls room sends sol).trans low)
  norm_num at this
theorem caps_wide {Q α : Type} {R : Q → Type} {S : Quantum.Regs} (o ok) (p : Common.Prog Q R α) (q d h) (c : Law.Calls o p h) :
    (Quantum.after p (.ret : α → Quantum.Tree S Q R α)).Caps o ok q d h := by
  induction p generalizing h with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b h (c b hb)
  | ask x f ih => exact ⟨c.1, fun r => ih r _ (c.2 r)⟩
theorem lifted_of {N h M : ℕ} {A : Attacker (trio (2 ^ 23)) (Forgery (trio (2 ^ 23)))} (hA : Meets fullKit N A h M) (hh : h ≤ 4) :
    MeetsLifted A h M := by
  obtain ⟨-, -, caps, reach, clash, calls, -⟩ := hA
  obtain ⟨e, u⟩ := Solvers.lifted_caps _ _ A h calls
  have sz := ceiling_le 128 le_rfl (2 ^ 23) 0 le_rfl _ fullKit M (2 ^ 128) (2 ^ 32) h 0 0 caps reach clash le_rfl le_rfl (by omega) le_rfl le_rfl
    (by positivity) le_rfl
  have v : (1.07 : ℝ) * (1 / 2 ^ 82 + 0 + 1.6 * (2 ^ 23 : ℕ) / 2 ^ 128) ≤ 1 / 2 ^ 81 := by norm_num
  exact ⟨e, ⟨u.1, fun i => caps_wide _ _ _ _ _ _ (calls i)⟩, sz.2.2.trans v⟩
/-- The same attacker, read as a quantum one, refutes the quantum clause at circuits. -/
theorem not_quantum {win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop} {N h M : ℕ}
    {P : (G : Setup) → Program G} {A : Attacker (trio (2 ^ 23)) (Forgery (trio (2 ^ 23)))} (hA : Meets fullKit N A h M) (hh : h ≤ 4) (r : Rest)
    (wins : 1 / 2 ≤ chance fullKit N (P _) r (win fullKit) A) : ¬ QuantumClause win N P := fun H => by
  obtain ⟨e, u', low⟩ := lifted_of hA hh
  obtain ⟨ok, tk, caps, reach, clash, calls, room, sends, sol, -, -⟩ := hA
  have t := (Circuits.atCircuits ok u' (e.symm ▸ sends)).1 (H _ fullKit M ok tk caps reach clash r (lifted A) h u' room (e.symm ▸ sends)) 0 0
    (e.symm ▸ sol)
  rw [e] at t
  have := wins.trans (t.trans low)
  norm_num at this
theorem quantum_of {win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop} {N : ℕ}
    {P : (G : Setup) → Program G} (H : Circuits.PlainFor win N P) : QuantumClause win N P :=
  fun G k M ok tk caps reach clash r A h hA room hs =>
    (H G k M ok tk caps reach clash r).1 A (2 ^ 128) (2 ^ 32) h hA (by norm_num) le_rfl room hs

/-! ## The program that panics -/
theorem starter_meets (N : ℕ) (o : Forgery (trio (2 ^ 23))) : Meets fullKit N (starting fun _ => pure o) 0 2 :=
  meets_of le_rfl le_rfl (by norm_num) (by norm_num) (fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => trivial⟩⟩)
    (fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => trivial⟩⟩)
    (solved_two _ N fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩)
/-- The attacker with two messages, as one that may call SHAKE128. -/
def reader (o : Forgery (trio R)) : Reader (trio R) (Forgery (trio R)) := fun pk =>
  .ask (.send (.committee 0 (committeeOf pk)) trivial) fun _ =>
  .ask (.send (.spawn j1 (committeeOf pk) (List.replicate 64 0) 0 calm) trivial) fun _ => .ret o
theorem stream_panics (N : ℕ) (r : Rest) (o : Forgery (trio R)) (win : (g : Tables) → Forgery (trio R) → World (panics (trio R)) g → Prop) :
    1 - 1 / 2 ^ 256 ≤ streamChance (kit R m) N (panics _) r win (reader o) := by
  unfold streamChance
  generalize PMF.uniformOfFintype (ExpandA.Spot → ExpandA.Stream) = p
  refine le_trans (by rw [zero_add]) (near_one (F := fun _ => 0) (ε := 1 / 2 ^ 256) (δ := 0) (by positivity) le_rfl (fun d => ?_)
    measurable_const (fun d => ?_) (by simp))
  · refine tsum_le_of p _ 1 fun x => ?_
    split_ifs
    · exact TopWitness.outer_le_one _ _
    · exact le_rfl
  · have e (c : ℝ≥0∞) : ∑' x, p x * c = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [zero_add, ← e (.ofReal _), ← ENNReal.tsum_add]
    refine (e 1).symm.trans_le (ENNReal.tsum_le_tsum fun x => ?_)
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    split_ifs
    · exact play_panics N _ o _ fun _ h => .inl h
    · exact self_le_add_left (1 : ℝ≥0∞) _
set_option exponentiation.threshold 2000 in
theorem panicFails (N : ℕ) : PanicFails N := by
  let o : Forgery (trio (2 ^ 23)) := ⟨j1, fun _ => 0, [], [], []⟩
  have wins (win) := (half_le 256 (by norm_num)).trans (chance_panics (R := 2 ^ 23) (m := 2 ^ 39) N rest0 o win)
  obtain ⟨ok, tk, caps, reach, -, calls, room, sends, sol, low, -⟩ := starter_meets N o
  refine ⟨starter_meets N, fun o r => chance_panics N r o _, fun H => ?_, fun H => ?_,
    fun win => not_plain (starter_meets N o) rest0 (wins _), fun win => not_quantum (starter_meets N o) (by norm_num) rest0 (wins _)⟩
  · have := (wins _).trans (((H _ _ 2 ok tk caps reach rest0 0 0).2 _ 0 calls room sends sol).trans low)
    norm_num at this
  · have sol' : Solved fullKit N (reading (narrowed (reader o))) 0 0 := solved_two _ N fun i => by
      have hr (pk) : Only (fun x : Ask (trio (2 ^ 23)) => ∃ y h, x = .send y h ∧ okM y) (fun _ => True) (reader o pk) :=
        ⟨⟨_, _, rfl, trivial⟩, fun _ => ⟨⟨_, _, rfl, trivial⟩, fun _ => trivial⟩⟩
      refine Only.run _ (fun _ => True) hr i trivial ?_ fun _ _ _ _ => trivial
      rintro _ s ⟨y, h, rfl, hy⟩ -
      exact ⟨hy, fun _ => trivial⟩
    have := (H _ _ 2 ok tk caps reach rest0 0 0).2 (reader o) 0
      (fun _ => by simp [reader, Law.Calls, Move.isOra, ExpandA.Ask.isOra]) room
      (fun _ => by simp [reader, Law.Calls, Move.isOra, ExpandA.Ask.isOra]) sol'
    have := ((half_le 256 (by norm_num)).trans (stream_panics N rest0 o _)).trans (this.trans (add_le_add_left low _))
    norm_num at this
end Refine.MoulinMajorityFull.Stock.Controls
