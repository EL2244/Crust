import RobustTables.Proof.Sworn.Shared
import RobustTables.Proof.Sworn.Fits

/-! # Step 4 of an account gives one reply in both games -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns Y C} {N : Note Y C} {t : PairKeys X}

namespace Answering
variable {s : X.State} {O : Y.Oath C} {L : Log Y C} {b : Keys Y} {k : X.Side × Y.Streams C} {l : p.Party} {z : Y.Summary C}
/-- An answer on a valid signature is no foul, unless two summaries have one digest. -/
theorem no_foul (fine : X.Fine C C' ε) (ok : Y.Ok C) (h : Books C' key g s O L b N) (nb : ¬ Bad t N) (hk : O.fixed = some k) (hl : l ∉ C)
    (straight : Checks.Straight (G := (Y.accounting C).toChecks) z.claim) (asked : Asked g N (.summary z))
    (pass : z.prover ∈ b.shown ∨ (z.prover, Y.code (.summary z.prover (more g (.summary z)))) ∈ b.signed) :
    ¬ L.Fouls (.answer z.prover (more g (.summary z)) l (z.points C' k.2 (worldOf key (low g) (keysIn g) s.1 s.2.2 z.sources k.1) (more g (.summary z)))) := by
  obtain ⟨-, lies, -, own⟩ := fits p X Y C C' ε k.2 fine ok
  rintro (e | ⟨y, e, ne⟩ | e)
  · exact hl e
  · obtain ⟨z', k', -, a, c, d, -, rfl⟩ := h.first _ _ _ e
    obtain rfl : z' = z := summary_inj nb a asked c
    obtain rfl : k' = k := Option.some.inj (d.symm.trans hk)
    exact ne rfl
  · by_cases j : z.prover ∈ C
    · rw [if_pos j] at e
      obtain ⟨w, ⟨c, e⟩ | ⟨l', a, e⟩⟩ := e
      · exact e ((lies z _ _ w straight).1 c)
      · exact e ((lies z _ _ w straight).2 l' a)
    · rw [if_neg j] at e
      rcases h.signed _ _ (pass.resolve_left fun a => j (h.shown _ a)) with ⟨src, st, S, u, k', a, c, d, -, f⟩ | ⟨_, _, a, -⟩
      · have a' := ok.code a
        rw [Text.summary.injEq] at a'
        have e' := summary_inj nb asked c a'.2
        obtain rfl : k' = k := Option.some.inj (d.symm.trans hk)
        obtain ⟨y, y₁, y₂⟩ := own z.prover src st S u (worldOf key (low g) (keysIn g) s.1 s.2.2 src k'.1) (more g (.summary z))
        refine e ⟨st, S, _, u, f, y, y₁, fun w l c => ?_⟩
        rw [← y₂ w l c, ← e']
        rw [show src = z.sources from (congrArg Summary.sources e').symm]
      · cases ok.code a
theorem books (fine : X.Fine C C' ε) (ok : Y.Ok C) (h : Books C' key g s O L b N) (nb : ¬ Bad t N) (hk : O.fixed = some k) (hl : l ∉ C)
    (named : Named s.1 z.sources) (straight : Checks.Straight (G := (Y.accounting C).toChecks) z.claim) (asked : Asked g N (.summary z))
    (pass : z.prover ∈ b.shown ∨ (z.prover, Y.code (.summary z.prover (more g (.summary z)))) ∈ b.signed) (m) :
    Books C' key g s O (answered L z.prover (more g (.summary z)) l
      (z.points C' k.2 (worldOf key (low g) (keysIn g) s.1 s.2.2 z.sources k.1) (more g (.summary z))) m) b N where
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
  rintro p X Y C C' Q ε key g g' x fine ok link ⟨l, z, σ, rfl⟩ ⟨⟨s, O⟩, L, b, ⟨⟩⟩ ⟨⟨u, O'⟩, L', b', N, s', ⟨⟩⟩ h
  obtain rfl : s = unsign s' := h.state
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
    simp only [Option.elim_some, stands_congr h.tracks.1, show (unsign s').1 = s'.1 from rfl]
    by_cases c : l ∉ C ∧ Y.Stands s'.1 z.sources ∧ Checks.Valid (G := (Y.accounting C).toChecks) z.claim ∧
        Checks.Straight (G := (Y.accounting C).toChecks) z.claim ∧ z.talk.length = Checks.depth (G := (Y.accounting C).toChecks) z.claim + 2
    swap
    · rw [if_neg c, if_neg c]; exact .pure (.inr ⟨rfl, h⟩)
    rw [if_pos c, if_pos c, tower_port_seq _ _ _ _ _ (x := (truePorts key (unsign s')).extra _) (true_more link (z := .summary z) (fun _ _ _ => nofun) ()),
      tower_port_seq _ _ _ _ _ (false_more u.1 (z := .summary z) (fun _ _ _ => nofun) N s'), lawWith_seq, lawWith_seq, tower_check, tower_check,
      PMF.pure_bind, PMF.pure_bind]
    have h' := h.note (subset_noted (.summary z) (more g' (.summary z)) N)
    dsimp only
    split_ifs with pass
    swap
    · exact .pure (.inr ⟨rfl, h'⟩)
    rw [tower_port_seq _ _ _ _ _ (x := (truePorts key (unsign s')).world _ _) (true_world link (unsign s') z.sources k.1 ()), tower_port_seq _ _ _ _ _ (false_world C' Q key g' _ s' u.1 z.sources k.1),
      lawWith_map, lawWith_map, tower_answer, tower_answer, PMF.map_comp, PMF.map_comp]
    refine MoulinCores.coupled_maps _ fun v _ => ?_
    by_cases nb : Bad (keysIn g') (noted (.summary z) (more g' (.summary z)) N)
    · exact .inl nb
    have same : (fun l' : (Y.accounting C).veils.corrupt =>
        z.points C' k.2 (worldOf key (low g') (keysIn g') (unsign s').1 (unsign s').2.2 z.sources k.1) (more g' (.summary z)) 0 l') =
        fun l' : (Y.accounting C).veils.corrupt => z.points C' k.2 (falseOf (low g') (keysIn g') C u.1 z.sources k.1) (more g' (.summary z)) 0 l' :=
      funext fun l' => (fits p X Y C C' ε k.2 fine ok).2.2.1 z key _ _ s'.1 u.1 s'.2.2 k.1 _ h.tracks.1 h.tracks.2.1 l' l'.2
    have said : L.said = L'.said := h.said
    refine .inr ⟨?_, rfl, rfl, ?_, rfl, h.tracks, h.kept, ?_⟩
    · simp only [comp_apply, same, said]
    · simp only [comp_apply, answered, same, said]
    · exact books fine ok h'.books nb hk c.1 ⟨c.2.1.1, c.2.1.2.1⟩ c.2.2.2.1 List.mem_cons_self (passes b pass) _

end RobustTables.Sworn
