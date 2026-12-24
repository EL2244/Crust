import RobustTables.Proof.Joined.Whole.Shared

/-! # Step 4 of an account gives one reply in both games -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
open RobustTables.Knitting (answered proved answered_first proved_proved)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn (passes)
variable {Z : Setup E J} {ε : ℝ} {g : Fns E J} {N : Note C J} {t : PairKeys Y.firm}

namespace Answering
variable {s : Inside E J.toJoint} {L : Book' C C' J} {O : Oath J C} {A : Acts C J} {b : Keys J.Y} {k : Y.firm.Side × Streams J.toJoint C} {l : p.Party} {z : Summary J C}
/-- An answer on a valid signature is no foul, unless two summaries have one digest. -/
theorem no_foul (fits : Fits) (good : Good Z ε) (h : Books Z g s L O A b N) (nb : ¬ Bad t N) (hk : O.fixed = some k) (hl : l ∉ C)
    (straight : Checks.Straight (G := (accounting J.toJoint C).toChecks) (flat C z.claim)) (asked : Asked g N (.summary z))
    (pass : z.prover ∈ b.shown ∨ (z.prover, J.Y.code (.summary z.prover (more g (.summary z)))) ∈ b.signed) :
    ¬ A.Fouls (.answer z.prover (more g (.summary z)) l (z.points Z.X k.2 (worldOf Z (mid g) (keysIn g) s L z.sources k.1) (more g (.summary z)))) := by
  obtain ⟨-, lies, -, own⟩ := fits p F Y C C' E J Z ε good k.2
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
      rcases h.signed _ _ (pass.resolve_left fun a => j (h.shown _ a)) with ⟨src, st, S, u, k', a, c, d, -, f⟩ | ⟨_, _, a, -⟩
      · have a' := good.ok.ledger.code a
        rw [Text.summary.injEq] at a'
        have e' := summary_inj nb asked c a'.2
        obtain rfl : k' = k := Option.some.inj (d.symm.trans hk)
        obtain ⟨y, y₁, y₂⟩ := own z.prover src st S u (worldOf Z (mid g) (keysIn g) s L src k'.1) (more g (.summary z))
        refine e ⟨st, S, _, u, f, y, y₁, fun v l c => ?_⟩
        rw [← y₂ v l c, ← e']
        rw [show src = z.sources from (congrArg Summary.sources e').symm]
      · cases good.ok.ledger.code a
theorem books (fits : Fits) (good : Good Z ε) (h : Books Z g s L O A b N) (nb : ¬ Bad t N) (hk : O.fixed = some k) (hl : l ∉ C)
    (named : L.Stands Z.many z.sources) (straight : Checks.Straight (G := (accounting J.toJoint C).toChecks) (flat C z.claim)) (asked : Asked g N (.summary z))
    (pass : z.prover ∈ b.shown ∨ (z.prover, J.Y.code (.summary z.prover (more g (.summary z)))) ∈ b.signed) (m) :
    Books Z g s L O (answered A z.prover (more g (.summary z)) l
      (z.points Z.X k.2 (worldOf Z (mid g) (keysIn g) s L z.sources k.1) (more g (.summary z))) m) b N where
  fair e := e.elim h.fair (no_foul fits good h nb hk hl straight asked pass)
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

theorem onAnswer_of (fits : Fits) : OnAnswer := by
  rintro p F Y C C' E J _ _ Z ε good g g' x link ⟨l, z, σ, rfl⟩ ⟨⟨s, L, O⟩, A, b, ⟨⟩⟩ ⟨⟨L', O'⟩, A', b', N, s', ⟨⟩⟩ h
  obtain rfl : s = wiped s' := h.state
  obtain rfl : L = L' := h.log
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
    simp only [Option.elim_some]
    by_cases c : l ∉ C ∧ L.Stands Z.many z.sources ∧ Allowed C z.claim ∧
        z.talk.length = Checks.depth (G := (accounting J.toJoint C).toChecks) (flat C z.claim) + 2
    swap
    · rw [if_neg c, if_neg c]; exact .pure (.inr ⟨rfl, h⟩)
    rw [if_pos c, if_pos c,
      tower_port_seq _ _ _ _ _ (x := (honest Z (wiped s') L).extra _) (true_more link (z := .summary z) (fun _ _ _ => nofun) ()),
      tower_port_seq _ _ _ _ _ (false_more L (z := .summary z) (fun _ _ _ => nofun) N s'), lawWith_seq, lawWith_seq, tower_check, tower_check,
      PMF.pure_bind, PMF.pure_bind]
    have h' := h.note (subset_noted (.summary z) (more g' (.summary z)) N)
    dsimp only
    split_ifs with pass
    swap
    · exact .pure (.inr ⟨rfl, h'⟩)
    rw [tower_port_seq _ _ _ _ _ (true_world link s' L z.sources k.1 ()), tower_port_seq _ _ _ _ _ (false_world Z g' _ h.kept.ties (fits_of Z c.2.1) k.1),
      lawWith_map, lawWith_map, tower_answer, tower_answer, PMF.map_comp, PMF.map_comp]
    refine MoulinCores.coupled_maps _ fun v _ => ?_
    by_cases nb : Bad (keysIn g') (noted (.summary z) (more g' (.summary z)) N)
    · exact .inl nb
    have same : (fun l' : (accounting J.toJoint C).veils.corrupt =>
        z.points Z.X k.2 (worldOf Z (mid g') (keysIn g') s' L z.sources k.1) (more g' (.summary z)) 0 l') =
        fun l' : (accounting J.toJoint C).veils.corrupt => z.points Z.X k.2 (falseOf Z (mid g') (keysIn g') L z.sources k.1) (more g' (.summary z)) 0 l' :=
      funext fun l' => (fits p F Y C C' E J Z ε good k.2).2.2.1 z _ _ s' L k.1 _ h.kept c.2.1 l' l'.2
    have said : A.said = A'.said := h.said
    refine .inr ⟨?_, rfl, rfl, rfl, ?_, rfl, h.kept, ?_⟩
    · simp only [comp_apply, same, said]
    · simp only [comp_apply, answered, same, said]
    · exact books fits good h'.books nb hk c.1 c.2.1 c.2.2.1.2.1 List.mem_cons_self (passes b pass) _

end RobustTables.Whole.Knit.Hop
