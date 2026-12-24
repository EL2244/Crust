import Refine.Yedoma.Witness.Serves
import Refine.Yedoma.Statement.Items
import Refine.Yedoma.Statement.Builder
/-! # The premises can be met -/
noncomputable section
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Result Rust yedoma Classical
open _root_.seed_engine.program (Wire)

/-- An engine accepts what comes in turn. finish and grow give a plan on each program whose places and Verdicts lie before round 256. A
preparer whose keys are sealed just if it has guards starts a run on it for each request that fits, or opens one on any names. take, send, grow and finish pass at their stages, and
the relay answers each round and takes each plan. No clause covers its call on the messages of Verdict in a batch. -/
def Accepts [X : Engine] (E : Sight) : Prop :=
  (∀ c n z, E.Sees c n z → n.last < 256 → (∀ k, ∀ v ∈ n.check k, v < 256) →
    (∃ P, Build.finish c = some (.ok P)) ∧ ∃ P c', Build.grow c = some (.ok P, c')) ∧
  (∀ P n R k s q g (held : Common.Bytes) (names : List Tag), E.Plans P n R → k.me.val < n.terms.n.val →
    n.parties.preparers.val.testBit k.me.val → n.guards.isSome = k.«seal».isSome → held.length < lanes → names.length < lanes →
    (SeedEngine.Admits q k s → q.preparers = n.parties.preparers → q.outsiders = n.parties.outsiders →
      ∃ a, Play.start k s q held P = some (.ok a)) ∧ ∃ r, Play.open k g names P = some (.ok r)) ∧
  (∀ r x k b, E.Runs r x → (x.stage = .joined ∨ x.stage = .sent → ∃ r', Play.take k b r = some (.ok (), r')) ∧
    (x.stage = .ready → x.done < x.rounds ∨ x.net.run = false → ∃ m r', Play.send k r = some (.ok m, r')) ∧
    (∀ P n R, E.Plans P n R → x.stage = .ready → x.done ≤ R → x.me < n.terms.n.val → n.parties.preparers.val.testBit x.me →
      ∃ r', Play.grow k P r = some (.ok (), r')) ∧
    (x.stage = .verdict → ∃ g r', Play.finish b r = some (.ok g, r'))) ∧
  ∀ c n R k, E.Relays c n R k → (∀ m, k ≤ R → ∃ l c', Pass.round m c = some (.ok l, c')) ∧ ∀ P, ∃ c', Pass.grow P c = some (.ok (), c')

attribute [local instance] engine in
/-- **The laws are met by an engine that accepts.** -/
theorem laws_met : ∃ (_ : Engine) (E : Sight), Laws E ∧ Accepts E := by
  refine ⟨engine, sight, ⟨builds, serves, passes⟩, fun c n _ e l h => ?_, fun P n R k s q g held names h a b gd lh ln => ?_,
    fun r x k b h => ?_, fun c n R k h => ?_⟩
  · have few : Prog.rounds c < 256 := by
      obtain ⟨rfl, -, -, -, -, z | ⟨w, z⟩⟩ := e
      · simp only [Prog.rounds, z]; omega
      · exact max_lt l (h w _ z)
    have (m : Net) : Prog.plan c m = .Ok (m, Prog.rounds c) := if_pos (by split <;> omega)
    exact ⟨⟨_, by simp [Build.finish, Engine.program_finish, this, outcome]; rfl⟩,
      _, _, by simp [Build.grow, Engine.program_grow, answers, this, outcome]; exact ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, -⟩ := h
    have : Member n k.me.val := ⟨a, b⟩
    exact ⟨fun c d e => ⟨_, by simp [Play.start, Engine.run_start, this, gd, c, d, e, outcome, lh]; rfl⟩,
      _, by simp [Play.open, Engine.run_open, this, gd, outcome, ln]; rfl⟩
  · obtain ⟨rfl, -⟩ := h
    refine ⟨?_, fun j d => ?_, fun P n R e j d a b => ?_, fun j => by simp [Play.finish, Engine.run_finish, answers, j, outcome]⟩
    · rintro (j | j) <;> simp [Play.take, Engine.run_take, answers, j, outcome]
    · have : r.net.run = true → r.done < r.rounds := fun e => d.resolve_right (by simp [e])
      simp [Play.send, Engine.run_send, answers, j, eq_true this, outcome]
    · obtain ⟨rfl, -⟩ := e
      have : Member n r.me := ⟨a, b⟩
      simp [Play.grow, Engine.run_grow, answers, j, d, this, outcome]
  · obtain rfl : c = (n, R, k) := h
    exact ⟨fun m a => ⟨_, _, answered m ⟨by omega, fun _ => a⟩⟩, fun P => by simp [Pass.grow, Engine.relay_grow, answers, outcome]⟩

/-- Valid profiles with leaders, with a circulant code and on slots, plain and sealed, each with a formed order that fits. -/
def one : Order := ⟨0#u32, [⟨0, 0⟩], [⟨0, 0⟩], [(.new 0, .new 0)], 1⟩
theorem profiles_met : ∀ p ∈ [(⟨3, 1, 3, 3, 2, 1, true, false, true, .None⟩ : Profile), ⟨9, 4, 9, 9, 5, 1, true, false, false, .None⟩,
    ⟨13, 4, 13, 13, 5, 5, true, true, true, .None⟩, ⟨3, 1, 3, 3, 2, 1, true, false, false, .All⟩,
    ⟨13, 4, 13, 13, 5, 5, true, true, false, .Lean⟩], p.Valid ∧ one.Formed ∧ one.Fits p [] := by
  have formed : one.Formed := ⟨by decide, by decide, by simp [one, Order.named, Order.news], by simp [one, Order.named, Order.carried]⟩
  simp only [List.forall_mem_cons]
  refine ⟨⟨?_, formed, ?_⟩, ⟨?_, formed, ?_⟩, ⟨?_, formed, ?_⟩, ⟨?_, formed, ?_⟩, ⟨?_, formed, ?_⟩, nofun⟩
  all_goals first
    | exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨by decide, [⟨0, 0⟩, ⟨0, 0⟩], by simp [one, Order.named, Order.known, Order.news], by decide⟩

attribute [local instance] engine in
/-- A step that the code must follow returns: on the engine of nets, a new program takes two vectors of zeros and their sum. -/
theorem steps_return (t p) : ∃ b ∈ Builder.new t p, ∃ w b',
    (do let x ← Builder.gates.zeros 1; let y ← Builder.gates.zeros 1; Builder.gates.xor x y : Does Builder Wire) b = some (w, b') := by
  refine ⟨_, by simp [Builder.new, Build.new, Build.follow, changes, Engine.program_new, Engine.program_follow, Prog.tick]; rfl, ?_⟩
  simp [Builder.gates, Builder.on, Build.zeros, Build.xor, answers, Engine.program_zeros, Engine.program_xor, Prog.node, lanes]

end Refine.Yedoma.Witness
