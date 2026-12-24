import SeedEngine.Keyed.Proof.Local
import SeedEngine.Witness.GameSmall
/-! # From keys to streams: the premise on the shape of programs is needed -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Common Finset Function Classical Setting Keyed.Proof SeedEngine.Witness.Small

/-- A program with no round, whose outputs are marked as known to holder 1 and read the seed of the set `{1}`, which holder 1 lacks. -/
def unshaped : G.Program :=
  { prog univ Role.idle.get none fun _ => some ⟨wire (fun U t => if 1 ∈ U.1 then t else 0) false 0, none, {1}⟩ with depth := 0 }

/-- A profile with this program and no test in Verdict. -/
def untested : G.Profile := { profile fun _ => unshaped with used := ∅ }

/-- A run of holder 1 under the name `n`, before Verdict. -/
def ready (n : Dg) : G.Live := ⟨⟨unshaped, fun _ => n, fun _ _ => (n, false)⟩, 0, fun _ _ => none, 0, 0, ⟨n, []⟩, 0, fun _ => none⟩

/-- The value that holder 1 holds at an output after a step. -/
def valueAfter (r : Unit × G.Real) : Option Z := (r.2.runs 1 1).result.bind fun o => (o.held () true).bind (·.value)

theorem value_engine (n : Dg) (s : G.Real) (hs : s.runs 1 1 = .live (ready n)) : ∃ r, engine untested (.verdict 1 1 0) s = pure r ∧
    valueAfter r = some ((s.table unshaped).src n ⟨{1}, rfl⟩) := by
  have pass : (ready n).view.len = (ready n).req.prog.last ∧ (∀ p, (ready n).req.prog.target p = some 1 → ((ready n).got p).isSome) ∧
      ∀ c ∈ untested.rings unshaped, (0 : G.Ver) c + (ready n).toward untested (s.table unshaped) 1 1 c = 0 :=
    ⟨by
      have : unshaped.height = 0 := le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)
      show 0 = 0 + unshaped.height + if unshaped.height = 0 then 0 else 1
      rw [this]; rfl, nofun, fun c h => absurd h (notMem_empty c)⟩
  refine ⟨_, by simp only [engine, hs, if_pos pass]; rfl, ?_⟩
  simp only [valueAfter, put_apply, and_self, if_true, Run.result, Option.bind_some, Live.result, ready, unshaped, Option.map_some,
    mem_singleton]
  refine congrArg some ?_
  simp only [Program.wire, wire, Points.at, Live.world, Bool.false_eq_true, if_false]
  rw [Finset.sum_eq_single (⟨{1}, rfl⟩ : G.Sets) (fun U _ h => if_neg fun k => h (Subtype.ext (eq_of_subset_of_card_le
    (singleton_subset_iff.2 k) U.2.le).symm)) (by simp)]
  simp
  rfl

theorem collect_else {G : Setting} (t : G.Program → G.Answers) (j : G.H) (P : G.Program) (l : List G.Use) :
    ∃ a : G.Answers, (collect j P l).via (give t) = pure a ∧ ∀ u ∉ l, a u = Classical.arbitrary G.Answers u := by
  induction l with
  | nil => exact ⟨_, rfl, fun _ _ => rfl⟩
  | cons u l ih =>
    obtain ⟨a, e, ha⟩ := ih
    refine ⟨update a u (t P u), by simp only [collect, via_bind, via_call, give, pure_bind, via_map, e, map_pure], fun v hv => ?_⟩
    rw [update_of_ne fun e : v = u => hv (e ▸ List.mem_cons_self), ha v fun k => hv (List.mem_cons_of_mem _ k)]

/-- **Control: the shape of programs is needed.** For a program that marks an output as known to a holder that lacks a seed of it, the
step of Verdict in query form is not the step of the engine. So `StepAgrees` fails without its premise on the shape. -/
theorem shape_needed : ¬ ∀ (G : Setting) [G.Chosen] (X : G.Profile) (t : G.Program → G.Answers) (P : G.Program) (s : G.Real) (c : G.Call),
    (∀ k, c ≠ .fix k) → (∀ P', c.program X s = some P' → P' = P) →
    (fun r => (r.1, r.2.on (t P).table)) <$> (asks X c s).via (give t) = engine X c (s.on (t P).table) := fun h => by
  let n : Dg := default
  let b : G.Answers := Classical.arbitrary _
  let t : G.Answers := update b (.seed n ⟨{1}, rfl⟩) ((b (.seed n ⟨{1}, rfl⟩)).1 + 1, (b (.seed n ⟨{1}, rfl⟩)).2)
  let s : G.Real := { Real.first b.table with runs := fun _ _ => .live (ready n) }
  have e := h G untested (fun _ => t) unshaped s (.verdict 1 1 0) nofun fun P' k => (Option.some.inj k).symm
  obtain ⟨a, ea, ha⟩ := collect_else (fun _ => t) 1 unshaped (univ.filter fun u => Has 1 u.key ∧ (ready n).Wants u).toList
  obtain ⟨r₁, e₁, v₁⟩ := value_engine n (s.on a.table) rfl
  obtain ⟨r₂, e₂, v₂⟩ := value_engine n (s.on t.table) rfl
  have e₃ : (asks untested (.verdict 1 1 0) s).via (give fun _ => t) = pure r₁ := by
    show ((Answers.table <$> collect 1 unshaped _) >>= _).via _ = _
    rw [via_bind, via_map, ea, map_pure, pure_bind, hashOnly_give, e₁]
  rw [e₃, e₂, map_pure] at e
  have v : valueAfter r₁ = valueAfter r₂ := by
    have k := congrArg (fun r => r.2.runs) (Prog.ret.inj e)
    exact congrArg (fun u : Fin 4 → ℕ → G.Run => (u 1 1).result.bind fun o => (o.held () true).bind (·.value)) k
  have v' : a.table.src n ⟨{1}, rfl⟩ = t.table.src n ⟨{1}, rfl⟩ := by
    have w := Option.some.inj (v₁.symm.trans (v.trans v₂))
    rwa [table_on, table_on] at w
  have lacks : a (.seed n ⟨{1}, rfl⟩) = b (.seed n ⟨{1}, rfl⟩) :=
    ha _ fun k => by
      rw [mem_toList, mem_filter] at k
      exact k.2.1 (mem_singleton_self _)
  have : (b (.seed n ⟨{1}, rfl⟩)).1 = (b (.seed n ⟨{1}, rfl⟩)).1 + 1 :=
    (congrArg (·.1) lacks).symm.trans (v'.trans (congrArg (·.1) (update_self (Use.seed (G := G) n ⟨{1}, rfl⟩) _ b)))
  exact absurd (left_eq_add.1 this) (by decide : ¬ (1 : ZMod 8380417) = 0)

end SeedEngine.Keyed.Witness
