import MoulinHelped.Live.Proof.Link.Walk
import MoulinHelped.Live.Proof.NoFinding.Lifetime
import MoulinHelped.Live.Proof.NoFinding.Says
/-! # The cheaters keep the sum of the deposits that the coordinator recorded -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {g : Oracles} {D : Driver G} {s s₀ : FaithfulState G} {t : Task G} {i : Party G} {S : Finset (Party G)}

variable (g D t i s₀) in
def Loads (p : PostCommit G ReadyBatch) (v : View G) (s : FaithfulState G) : Prop := ∀ said w s', ((∀ j k d, said j ≠ .disclosed k d) ∨ s.phase = .load i) →
  Says g D s { v with said := said } w s' → ∃ u : FaithfulState G, u.t = s₀.t ∧ u.lead = (some <$> p).run g ∧ s' = u.afterOpeningRound i ∧
    (s.phase = .load i → u.deposit = ∑ j ∈ t.parties \ t.signers, (if j ∈ G.corrupt then w j else said j).body.sum)
theorem loaded_deposit (u : FaithfulState G) : (u.afterOpeningRound i).deposit = u.deposit := by
  unfold FaithfulState.afterOpeningRound FaithfulState.awaitRequest
  split_ifs
  · rfl
  split
  · split_ifs <;> rfl
  · dsimp only; split_ifs <;> rfl
  · rfl
theorem loads_next (st : s₀.t.afterCommit = t) {u : FaithfulState G} {f k} (ut : u.t = s₀.t)
    (ld : u.lead = (some <$> (.send f k : PostCommit G ReadyBatch)).run g) (v : View G) :
    Loads g D s₀ t i (k v.broadcast (hubEntries f v i)) v { u with phase := .load i } := fun said w s' _ hs => by
  simp only [Says, FaithfulState.step] at hs
  have e := says_goOn hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  refine ⟨_, ?_, ?_, rfl, fun _ => ?_⟩
  · exact ut
  · simp only [FaithfulState.noted, FaithfulState.gone, ld]; rfl
  · rw [← st, ← ut]; rfl
theorem FollowL.loads {p v} (h : FollowL g D i s₀ p v s) (ph : s.phase ≠ .load i) : Loads g D s₀ t i p v s := fun said w s' ns hs =>
  let ⟨u, l, ld, e, _⟩ := h said w s' (ns.resolve_right ph) hs; ⟨u, l.t, ld, e, fun n => absurd n ph⟩
theorem load_deposit (nb : ¬ isKeygen s₀.t) (st : s₀.t.afterCommit = t) (p : PostCommit G ReadyBatch) :
    ∀ {v cmd x new opens c due m z s}, (∀ j, Alone (forgetCommands (x j))) → Loads g D s₀ t i p v s → (s.phase = .load i ∨ ∃ f k, p.run g = .send f k) →
    GivesF g D (forgetCommands (Recording.afterCommit t i S p v cmd x new opens c due)) m z s fun y _ _ s' => ∀ b c l, y = .inr (some b, c, l) →
      l ≠ [] ∧ s'.deposit = ∑ j ∈ t.parties \ t.signers, l.getLast?.elim 0 fun y => (y.messages j).sum := by
  induction p with
  | fail =>
    intro v cmd x new opens c due m z s hx _ _
    rw [dropLate_end t i S _ none (.inl ⟨rfl, rfl⟩)]
    exact GivesF.bind ((GivesF.gathered hx).mono fun _ _ _ _ _ => GivesF.pure fun b c l e => by split_ifs at e <;> cases e)
  | done b =>
    intro v cmd x new opens c due m z s hx lo ph
    have ph := ph.resolve_right fun ⟨_, _, e⟩ => nomatch e
    rw [dropLate_end t i S _ (some b) (.inr ⟨_, rfl, rfl⟩)]
    refine GivesF.bind ((GivesF.gathered hx).mono fun y _ _ s₁ ⟨w, hw, _, ew⟩ => GivesF.pure fun b c l e => ?_)
    obtain ⟨u, -, -, rfl, dp⟩ := lo _ _ _ (.inr ph) hw
    obtain rfl : l = [⟨bodies y.2.1, v, none⟩] := by
      dsimp only at e
      split_ifs at e <;> cases e <;> rfl
    refine ⟨nofun, (loaded_deposit u).trans ((dp ph).trans (sum_congr rfl fun j hj => ?_))⟩
    by_cases hc : j ∈ G.corrupt
    · rw [if_pos hc, ← ew j hc]; rfl
    · simp only [if_neg hc, if_pos (mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, hc⟩)]; rfl
  | ask y k ih =>
    intro v cmd x new opens c due m z s hx lo ph
    rw [Recording.afterCommit, drop_bind, drop_oraclesS]
    refine GivesF.bind ((GivesF.alone (.oracles _) (Gives.oracles_eval (Q := fun a m' z' => a.1 = y.at g ∧ m' = m ∧ z' = z)
      (noDraw_serve' ..) ⟨by rw [eval_serve], rfl, rfl⟩)).mono ?_)
    rintro a _ _ _ ⟨⟨e', rfl, rfl⟩, rfl⟩
    rw [e']
    exact ih _ hx lo ph
  | send f k ih =>
    intro v cmd x new opens c due m z s hx lo _
    rw [dropLate_fly]
    refine GivesF.bind ((GivesF.gathered hx).mono fun y m₁ z₁ s₁ ⟨w, hw, _⟩ => ?_)
    dsimp only
    by_cases h0 : (sortMessages t y.2.1 Sends S).Nonempty
    · rw [if_pos h0]; exact GivesF.pure nofun
    rw [if_neg h0]
    obtain ⟨u, ut, ld, rfl, -⟩ := lo _ _ _ (.inl fun j k d e => by
      split_ifs at e with hj
      exact h0 (.inl (List.ne_nil_of_mem (mem_names.2 ⟨(mem_sdiff.1 hj).1, by simp [e]⟩)))) hw
    split
    · exact GivesF.pure nofun
    cases tested t f (bodies y.2.1)
    · exact GivesF.pure nofun
    dsimp only [Option.elim]
    by_cases e0 : f.echo = ∅
    · rw [if_pos e0]; exact GivesF.pure nofun
    rw [if_neg e0, loaded_fly (ut ▸ nb) ld e0]
    refine GivesF.bind ((ih _ _ (fun j => drop_next' (c := _) _ _ ▸ .move _) (loads_next st ut ld _) (.inl rfl)).mono fun r _ _ _ h => GivesF.pure fun b c l e => ?_)
    rcases r with r | ⟨b', c', l'⟩ <;> cases e
    obtain ⟨ne, dp⟩ := h _ _ _ rfl
    exact ⟨nofun, by rw [dp]; obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil ne; rfl⟩
end MoulinHelped.Live
