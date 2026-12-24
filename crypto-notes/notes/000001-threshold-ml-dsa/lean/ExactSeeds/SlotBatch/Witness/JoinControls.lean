import ExactSeeds.SlotBatch.Witness.JoinSetup
import ExactSeeds.Witness.Game
/-! # Controls on the game on slots: it can be won, and the test on sharings refuses some requests -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Joined Setup
open SlotRuns (Engine)
open Prep.Design (program)
open scoped BigOperators ENNReal

/-- **Control: the test (L2) refuses.** A party has passed the first batch among 25 holders and holds its outputs only. It refuses each request
that reads the tables of the first test slot of attempt 0 in another slot than the first. -/
theorem refuses_other (κ : Eight) (lever brief : Bool) (A : Mat) (B : (setup κ lever brief A).Book) (o : (setup κ lever brief A).E.Result)
    (out : B.out = some o) (only : ∀ s z, o.held s z ≠ none → (program (Full.order κ A lever false 0 0)).out s z ≠ none)
    (r : RunReq 25) (first : r.attempts[0]? = some (0, 0)) (gates : r.gates ≠ []) (l : (engine κ lever brief).Plan)
    (L : (engine κ lever brief).Lay) (named : l.attempts[0]? = some L) (other : L.1.table .low 0 ≠ (0 : Fin 9)) : ¬ Admits [B] r l := by
  intro h
  have := h .two (.rows (0, 0) .low 0 0) (L.1.table .low 0) ⟨0, (List.getElem?_eq_some_iff.1 first).1, 0, List.length_pos_iff.2 gates,
    .mark ⟨.low, ⟨0, (by decide : 0 < design.count .low)⟩⟩, .inr (.inl ⟨0, by decide, by simp [Engine.Seen.owner, Engine.Mem.first, first]⟩), by
      simp only [Engine.Seen.slot, Engine.Seen.apart, Engine.Seen.home, Option.getD_none, ite_self, Engine.Mem.first,
        List.getD_eq_getElem?_getD, named, Option.getD_some]⟩
  obtain ⟨B', hB, o', ho, x, hx, held⟩ := this
  cases hB
  cases out.symm.trans ho
  cases hx
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (only _ _ held)
  exact other ((show _ = slot ((26 * 0 + 0) / 26) from (Prep.Proof.out_some hu).1).trans (by decide))

section Solver
variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (H : Bytes → Out) (e : Rho → Mat) (C : Finset G.H)
/-- The forger that finds a short key and signs on the nonce 0. It makes no call. -/
def solver : Forger J := fun pk => pure ([], ExactSeeds.Witness.zeroSig H pk.1 (ExactSeeds.Witness.someKey pk) [])
theorem play_pure {α : Type} (J : Setup Γ G) (a : Rho × Mat) (s : Pair) (y : α) :
    (SeedEngine.Setting.real J.X).law (play H C a s (pure y : J.Caller α)) = PMF.pure (y, State.start J) :=
  ((SeedEngine.Setting.real J.X).law_sample_seq _ fun _ => pure (y, State.start J)).trans
    (by simp only [Env.law_pure, PMF.bind_const])
theorem start_attempts (J : Setup Γ G) : (State.start J).attempts C = 0 :=
  sum_eq_zero fun _ h => by simp [State.start] at h
theorem start_unsigned (J : Setup Γ G) (few : #C < Γ.approvers) (m : Bytes) : ¬ (State.start J).Signed C m := by
  rintro ⟨r, -, sub, card, all, -⟩
  obtain ⟨j, hj, out⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := r.S) (by omega)
  obtain ⟨_, ⟨_, h, -⟩, -⟩ := all j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], out⟩)
  exact List.not_mem_nil h
/-- **Control: the game can be won.** With fewer corrupt holders than approvers, a forger that finds a short key wins the ordinary
and the strong game surely, with no call and no attempt. So the bounds say something only through the stock signer. -/
theorem solver_wins (few : #C < Γ.approvers) (cap : ℕ) (strong : Bool) :
    (World.plain H e).Pr (game J H e C cap strong (solver J H)) = 1 := by
  have key (a : Rho × Mat) (s : Pair) (hs : s ∈ Stock.key.support) :
      (accepts (World.plain H e).hash 55 (.of a (image a.2 s)) []
        (ExactSeeds.Witness.zeroSig H a (ExactSeeds.Witness.someKey (a, image a.2 s)) []) : LowerBounds.Exact.Plain Prop) = pure True := by
    have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image a.2 s' = image a.2 s := ⟨s, Stock.key_short hs, rfl⟩
    have k : ExactSeeds.Witness.someKey (a, image a.2 s) = h.choose := dif_pos h
    have := ExactSeeds.Witness.zeroSig_accepts H a [] h.choose_spec.1.1 h.choose_spec.1.2
    rwa [h.choose_spec.2, ← k] at this
  have draw {α : Type} (p : PMF α) (f : α → (World.plain H e).Prog Prop)
      (h : ∀ a ∈ p.support, mean ((World.plain H e).env.law (f a)) ind = 1) :
      mean ((World.plain H e).env.law (sample p >>= f)) ind = 1 := by
    rw [Env.law_sample_seq, mean_bind]
    exact (mean_congr _ h).trans (mean_const _ _)
  have : (World.plain H e).env.law (game J H e C cap strong (solver J H)) True = 1 := by
    rw [← mean_ind_true]
    refine draw (unif Rho) _ fun rho _ => draw Stock.key _ fun s hs => draw _ _ fun y hy => ?_
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 (play_pure H C _ _ s _ ▸ hy)
    refine (congrArg (fun p => mean ((World.plain H e).env.law (p >>= _)) ind) (key _ s hs)).trans ?_
    refine (congrArg (mean · ind) (Env.law_pure _ _)).trans ((mean_pure _ _).trans ?_)
    refine ind_pos ⟨trivial, (start_attempts C _).trans_le (Nat.zero_le _), ?_⟩
    split_ifs
    · rintro ⟨_, -, _, h, -⟩
      exact List.not_mem_nil h
    · exact start_unsigned C _ few _
  exact (congrArg ENNReal.toReal this).trans ENNReal.toReal_one
/-- **Limit: the count of corrupt holders matters.** With as many corrupt holders as approvers and no round of approval, each message
counts as signed in each state, so no forger wins the ordinary game and the claim on it says nothing. A valid profile with at most `f`
corrupt holders excludes this case. -/
theorem signed_all (J : Setup Γ G) (many : Γ.approvers ≤ #C) (none : Γ.approval = false) (st : J.State) (m : Bytes) :
    st.Signed C m := by
  obtain ⟨S, sub, card⟩ := exists_subset_card_eq many
  refine ⟨⟨m, S, S, [], [], false, ⟨[], []⟩⟩, rfl, Subset.rfl, card, fun j hj => ?_, by simp [none]⟩
  rw [ite_self] at hj
  exact absurd (sub (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2
end Solver
end ExactSeeds.SlotBatch.Witness.Join
