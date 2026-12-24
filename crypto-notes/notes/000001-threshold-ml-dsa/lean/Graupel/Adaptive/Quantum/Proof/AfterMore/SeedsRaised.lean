import Graupel.Adaptive.Quantum.Proof.AfterMore.SeedsLimits
import Graupel.Adaptive.Quantum.Statement.AfterMore
/-! # After an altered dealer on seeds: the bounds are raised -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Finset Common Common.Hop Common.Threshold Graupel.Falls Graupel.KeySeed Graupel.Proof
open Common (Sends)
open Graupel.Adaptive.Strong (Mark pointGoal hashGoal plainGoal)
open Graupel.Tamper.Release (Test Answered Opens Clear)
namespace Seeds
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} {win : List Mark → Goal (scheme F T N) α}
theorem pointwise (test : Test E) : Law.Pointwise (isOracle F T N) (fun _ => true) 1 (fromKeys S F T N test win).answer := by
  rintro ((x | _) | _) ⟨⟨a, b, κ, g, l⟩, m⟩ u <;> try cases u
  rcases x with z | _ | _ | _ <;> cases u
  refine ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, ?_⟩
  cases b <;> refine congrArg (Prog.ask z) (funext fun r => congrArg (fun k => Prog.ret (r, _, k)) ?_) <;>
    simp [entries]
theorem raised_of (test : Test E) {B : Quantum.Attacker (Given E) (Call S F T N ⊕ Expand) (Two (Reply S F T N) Expand.Ans) α} {q d h k : ℕ}
    (caps : B.Caps (Sum.elim (isOracle F T N) fun _ => true) 1 q d h) {p : ℝ} (u : (fromKeys S F T N test win).chance (unseeded B.shadow) ≤ p) :
    (fromKeys S F T N test win).seeded k B.shadow ≤ raised q d h k p :=
  (quantumTransfer _ _ _ _ _ _ (fromKeys S F T N test win) (isOracle F T N) B q d h k (pointwise test) caps).trans (raised_mono u)
theorem passes_on {A : Searcher (Reply S F T N) (Given E) α} {M : ℕ}
    (s : ∀ x, Law.Calls (Sum.elim (!isOracle F T N ·) fun _ => false) (A x) M) : Sends (isOracle F T N) (unseeded A) M :=
  fun i => Law.calls_map.2 (aside_calls _ _ M _ (s i))
/-- A bound for each of the three tests gives the bound for each member of the list. -/
theorem each_test {t} (m : t ∈ tests) {f : Test E → ℝ} {g : ℝ → ℝ} {ε : ℝ}
    (u : f Answered ≤ g ε ∧ f Opens ≤ g ε ∧ f Clear ≤ g (2 * ε)) : f t.1 ≤ g (t.2 * ε) := by
  simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  exacts [(one_mul ε).symm ▸ u.1, (one_mul ε).symm ▸ u.2.1, u.2.2]
end Seeds
open Seeds
/-- The bounds by hashes for each program with these gains and parts. -/
def Hashed : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (X : Given E → Prog (Call dealer F T N) (Reply dealer F T N) (Forgery types × Sig))
  ε q d h M, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Tamper.Correct E ε → ((Mixed.mixed q d h).under (max · 1) 0).Bounds (isOracle F T N) X →
  Commit.Parts (isOracle F T N) X (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) (fun _ _ => 0) → Sends (isOracle F T N) X M →
  let chance (test : Test E) := (fromKeys dealer F T N test (hashGoal F T N)).chance X
  let bound := limit F T N (advantage Graupel.generator) (World.rom.nma65 true) X q d h M
  chance Answered ≤ bound ε ∧ chance Opens ≤ bound ε ∧ chance Clear ≤ bound (2 * ε)
/-- The bounds on seeds with the two terms kept. -/
def SeededKept : Prop := ∀ (k : ℕ), ∀ t ∈ tests,
  (Seeding (Forgery types) fun _ F T N B ε q d h M => let A := unseeded B.shadow
    let bound (rel : Bool) (ε : ℝ) := raised q d h k (Steady.limit F T N A dealt Dealt.table rel ε q d h M)
    (fromKeys dealer F T N t.1 (momentGoal F T N .opened)).seeded k B.shadow ≤ bound false ε ∧
    (fromKeys dealer F T N t.1 (momentGoal F T N .answered)).seeded k B.shadow ≤ bound true ε ∧
    (fromKeys dealer F T N t.1 (plainGoal F T N)).seeded k B.shadow ≤ bound true (t.2 * ε)) ∧
  (Seeding Many fun _ F T N B ε q d h M => ∀ n, (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) →
    (fromKeys dealer F T N t.1 (pointGoal F T N)).seeded k B.shadow ≤ raised q d h k (Strong.limit F T N (advantage Graupel.generator)
      (World.rom.nma65 true) n (unseeded B.shadow) (d * q + calls (q + (h + 11 * n)) M) (t.2 * ε))) ∧
  Seeding (Forgery types × Sig) fun _ F T N B ε q d h M => (fromKeys dealer F T N t.1 (hashGoal F T N)).seeded k B.shadow ≤
    raised q d h k (limit F T N (advantage Graupel.generator) (World.rom.nma65 true) (unseeded B.shadow) q d h M (t.2 * ε))
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Leaves limit Strong.limit Steady.limit in
theorem seeded_of (tied : Tied) (hashed : Hashed) : SeededKept := fun k t m => by
  refine ⟨fun E F T N B ε q d h M one l l' e ok caps sends => ?_, fun E F T N B ε q d h M one l l' e ok caps sends n short => ?_,
    fun E F T N B ε q d h M one l l' e ok caps sends => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := Steady.counts_le one l l' e ok (apart_meets caps).1 (apart_meets caps).2 (passes_on sends)
    obtain ⟨u, v⟩ := (tied dealer E F T N t.1).1 (unseeded B.shadow)
    exact ⟨raised_of _ caps ((u _).trans_le a1), raised_of _ caps ((u _).trans_le a2), raised_of _ caps (v.trans_le
      (each_test m (f := fun test => forgeBy dealer F T N test (unseeded B.shadow))
        (g := fun ε => Steady.limit F T N (unseeded B.shadow) dealt Dealt.table true ε q d h M) a3))⟩
  · have a := Strong.points_le one l l' e ok (apart_meets caps).1 (apart_meets caps).2 (passes_on sends) n fun x => leaves_unseeded (short x)
    exact raised_of _ caps (((tied dealer E F T N t.1).2 _).trans_le
      (each_test m (f := fun test => Strong.forge F T N test (unseeded B.shadow)) a))
  · have a := hashed E F T N _ ε q d h M one l l' e ok (apart_meets caps).1 (apart_meets caps).2 (passes_on sends)
    exact raised_of _ caps (each_test m (f := fun test => (fromKeys dealer F T N test (hashGoal F T N)).chance (unseeded B.shadow)) a)
end Graupel.Adaptive.After.More
