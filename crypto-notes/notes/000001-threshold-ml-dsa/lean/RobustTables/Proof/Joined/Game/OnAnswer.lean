import RobustTables.Proof.Joined.Game.Shared
import RobustTables.Proof.Joined.Game.Fits

/-! # Step 4 of an account gives one reply in both games -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding law_byFun gives_fixed law_foldlM foldl_masks passes)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {N : Note J C} {t : PairKeys X}

namespace Answering
variable {s : J.Inside C} {O : J.Oath C} {L : Log J C} {b : Keys J.Y} {k : X.Side × J.Streams C} {l : p.Party} {z : J.Summary C}
/-- An answer on a valid signature is no foul, unless two summaries have one digest. -/
theorem no_foul (fine : X.Fine C U.1 ε) (ok : J.Ok C) (h : Books U w key g s O L b N) (nb : ¬ Bad t N) (hk : O.fixed = some k) (hl : l ∉ C)
    (straight : Checks.Straight (G := (J.accounting C).toChecks) (flat C z.claim)) (asked : Asked g N (.summary z))
    (pass : z.prover ∈ b.shown ∨ (z.prover, J.Y.code (.summary z.prover (more g (.summary z)))) ∈ b.signed) :
    ¬ L.Fouls (.answer z.prover (more g (.summary z)) l (z.points U k.2 (worldOf w key (low g) (keysIn g) s z.sources z.runs k.1) (more g (.summary z)))) := by
  obtain ⟨-, lies, -, own⟩ := fits p X J C U ε k.2 fine ok
  rintro (e | ⟨y, e, ne⟩ | e)
  · exact hl e
  · obtain ⟨z', k', -, a, c, d, -, rfl⟩ := h.first _ _ _ e
    obtain rfl : z' = z := summary_inj nb a asked c
    obtain rfl : k' = k := Option.some.inj (d.symm.trans hk)
    exact ne rfl
  · by_cases j : z.prover ∈ C
    · rw [if_pos j] at e
      obtain ⟨v, ⟨c, e⟩ | ⟨l', a, e⟩⟩ := e
      · exact e ((lies z _ _ v straight).1 c)
      · exact e ((lies z _ _ v straight).2 l' a)
    · rw [if_neg j] at e
      rcases h.signed _ _ (pass.resolve_left fun a => j (h.shown _ a)) with ⟨src, runs, st, S, u, k', a, c, d, -, f⟩ | ⟨_, _, a, -⟩
      · have a' := ok.ledger.code a
        rw [Text.summary.injEq] at a'
        have e' := summary_inj nb asked c a'.2
        obtain rfl : k' = k := Option.some.inj (d.symm.trans hk)
        obtain ⟨y, y₁, y₂⟩ := own z.prover src runs st S u (worldOf w key (low g) (keysIn g) s src runs k'.1) (more g (.summary z))
        refine e ⟨st, S, _, u, f, y, y₁, fun v l c => ?_⟩
        rw [← y₂ v l c, ← e']
        rw [show src = z.sources from (congrArg Summary.sources e').symm, show runs = z.runs from (congrArg Summary.runs e').symm]
      · cases ok.ledger.code a
theorem books (fine : X.Fine C U.1 ε) (ok : J.Ok C) (h : Books U w key g s O L b N) (nb : ¬ Bad t N) (hk : O.fixed = some k) (hl : l ∉ C)
    (named : Named s z.sources z.runs) (straight : Checks.Straight (G := (J.accounting C).toChecks) (flat C z.claim)) (asked : Asked g N (.summary z))
    (pass : z.prover ∈ b.shown ∨ (z.prover, J.Y.code (.summary z.prover (more g (.summary z)))) ∈ b.signed) (m) :
    Books U w key g s O (answered L z.prover (more g (.summary z)) l
      (z.points U k.2 (worldOf w key (low g) (keysIn g) s z.sources z.runs k.1) (more g (.summary z))) m) b N where
  fair e := e.elim h.fair (no_foul fine ok h nb hk hl straight asked pass)
  shown := h.shown
  signed := h.signed
  proved := h.proved
  first j sm y e := by
    rw [answered_first] at e
    split_ifs at e with c
    · obtain ⟨rfl, rfl⟩ := c
      exact ⟨z, k, rfl, asked, rfl, hk, named, (Option.some.inj e).symm⟩
    · exact h.first j sm y e
end Answering
open Answering

theorem onAnswer : OnAnswer := by
  rintro p X J _ _ C U w Q ε key g g' x fine ok link ⟨l, z, σ, rfl⟩ ⟨⟨s, K, O⟩, L, b, ⟨⟩⟩ ⟨⟨u, O'⟩, L', b', N, s', ⟨⟩⟩ h
  obtain rfl : s = wiped s' := h.state
  obtain rfl : K = u.1.records := h.records
  obtain rfl : O = O' := h.oath
  obtain rfl : b = b' := h.book
  rw [left_deed (x := .answer l z σ) fun _ e => (by cases e), right_deed (x := .answer l z σ) fun _ e => (by cases e)]
  refine Coupled.map ?_
  simp only [deed, lawWith_map]
  refine Coupled.map ?_
  unfold answering
  cases hk : O.fixed with
  | none => exact .pure (.inr ⟨rfl, h⟩)
  | some k =>
    simp only [Option.elim_some, stands_congr h.tracks u.1.records]
    by_cases c : l ∉ C ∧ (boardOf (wiped s') u.1.records).Stands z.sources z.runs ∧ Allowed C z.claim ∧
        z.talk.length = Checks.depth (G := (J.accounting C).toChecks) (flat C z.claim) + 2
    swap
    · rw [if_neg c, if_neg c]; exact .pure (.inr ⟨rfl, h⟩)
    rw [if_pos c, if_pos c,
      tower_port_seq _ _ _ _ _ (x := (truePorts w.1 w.2 key (wiped s')).extra _) (true_more link (z := .summary z) (fun _ _ _ => nofun) ()),
      tower_port_seq _ _ _ _ _ (false_more u.1 (z := .summary z) (fun _ _ _ => nofun) N s'), lawWith_seq, lawWith_seq, tower_check, tower_check,
      PMF.pure_bind, PMF.pure_bind]
    have h' := h.note (subset_noted (.summary z) (more g' (.summary z)) N)
    dsimp only
    split_ifs with pass
    swap
    · exact .pure (.inr ⟨rfl, h'⟩)
    rw [tower_port_seq _ _ _ _ _ (true_world link s' z.sources z.runs k.1 ()), tower_port_seq _ _ _ _ _ (false_world U w Q key g' _ s' u.1 z.sources z.runs k.1),
      lawWith_map, lawWith_map, tower_answer, tower_answer, PMF.map_comp, PMF.map_comp]
    refine MoulinCores.coupled_maps _ fun v _ => ?_
    by_cases nb : Bad (keysIn g') (noted (.summary z) (more g' (.summary z)) N)
    · exact .inl nb
    have same : (fun l' : (J.accounting C).veils.corrupt =>
        z.points U k.2 (worldOf w key (low g') (keysIn g') s' z.sources z.runs k.1) (more g' (.summary z)) 0 l') =
        fun l' : (J.accounting C).veils.corrupt => z.points U k.2 (falseOf C (low g') (keysIn g') u.1 z.sources z.runs k.1) (more g' (.summary z)) 0 l' :=
      funext fun l' => (fits p X J C U ε k.2 fine ok).2.2.1 z w key _ _ s' u k.1 _ h.tracks l' l'.2
    have said : L.said = L'.said := h.said
    refine .inr ⟨?_, rfl, rfl, rfl, ?_, rfl, h.tracks, h.kept, ?_⟩
    · simp only [comp_apply, same, said]
    · simp only [comp_apply, answered, same, said]
    · exact books fine ok h'.books nb hk c.1 (named_of c.2.1) c.2.2.1.2.1 List.mem_cons_self (passes b pass) _

end RobustTables.Knitting
