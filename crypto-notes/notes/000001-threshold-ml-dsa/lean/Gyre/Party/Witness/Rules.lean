import Gyre.Party.Witness.HonestGame
/-! # Witness: the game on bytes bars no move of signing

With `signs_once` and `signs_wide`, which run the same functions, this says that the adversary can make honest parties sign. -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical
variable {p : Engine.Setup} {κ : Fixed} {g : Table} {M : Machine} {ids links : Fin p.N → Seed} {s : State M}

/-- On any machine and in any state with a record: an honest party joins each signing job that its machine accepts on the stored share, below the cap on processes;
each delivery under `2 ^ 62` bytes is a step of the member, whose reply leaves if it stores nothing; and a caller's approval reaches the member of a signing job and
is the one thing that the game notes. -/
theorem open_moves : let A := answer p κ g M ids links
    (∀ c i name B w (v : Seed) y, s.record = some c → Honest p i → s.procs.length < p.procs →
      M.join (identity p κ ids i []) c (.sign name B w) i (List.ofFn (Circuit.nth links (i - 1))) (s.stored i name) (List.ofFn v) = some y →
      (pure y.2, { s with procs := s.procs ++ [(i, .sign name B w, y.1)] }) ∈ (Env.closed.law (A (.join i (.sign name B w)) s)).support) ∧
    (∀ n b x, b.length < 2 ^ 62 → s.procs[n]? = some x → let y := M.step x.2.2 (identity p κ ids x.1 []) b
      ∀ z, M.take y.2 ((s.disk.find? (·.1 = x.1)).map (·.2)) = (none, z) →
      A (.deliver n b) s = pure (y.1, { s with procs := s.procs.set n (x.1, x.2.1, z) })) ∧
    ∀ n ctx m i name B w x h, ctx.length ≤ 255 → m.length < 2 ^ 61 → s.procs[n]? = some (i, .sign name B w, x) → s.stored i name = some h →
      A (.approve n ctx m) s = pure (pure [], { s with
        procs := s.procs.set n (i, .sign name B w, M.approve x ctx m)
        approved := (i, ((M.sharing h).rho, (M.sharing h).t), formatted ctx m) :: s.approved }) := by
  refine ⟨fun c i name B w v y hc hi hp e => ?_, fun n b x hb hx z e => ?_, fun n ctx m i name B w x h hc hm hx hs => ?_⟩
  · simp only [answer, hc]
    rw [if_pos ⟨hi, hp⟩]
    exact mem_of_eq _ v (by simp only [e, Option.elim_some])
  · simp only [answer, if_neg hb.not_ge, hx, Option.elim_some, e, Option.elim_none, Option.toList_none, List.map_nil, List.append_nil]
  · simp only [answer, if_neg (show ¬ 2 ^ 62 ≤ ctx.length + m.length by omega), hx, hs, Option.elim_some, if_pos hc]
end Gyre.Party.Witness
