import LedgerRules.SortingFormGames
import LedgerRules.SortingCoreLimits
import LedgerRules.UngroundedRequest
/-! What the recursive view loses: Criterion and both leak clauses on any slot (host keys tie addresses); Notions at the stated settings. -/
namespace LedgerRules.Lost.ViewLosses
open LedgerRules.ChainCircuits
/-- the text of nodeC -/
abbrev recRow (P : Par) (Hs : Hist) (em : Bool) : Design := fun _ _ o => coreV o P em Hs (fun _ => 0) (arch o P Hs)
variable {P : Par} {Hs : Hist} {em : Bool}
/-- the coalition gets the host keys of (0, 0), then of a -/
def hosts (a : Acct) (h : accts.contains a = true) : Play (recRow P Hs em) accts [] :=
  ⟨Term.lt, ord, [.reveal (.host (0, 0)), .reveal (.host a)], _, by
    simp only [run, List.foldlM_cons, List.foldlM_nil, step, revOk, symEnv, h]; rfl⟩
/-- The authority word repeats between two addresses of one party. No leak that hides this is met. -/
theorem not_priv {mde A} {L : Leak}
    (a : A [.reveal (.host (0, 0)), .reveal (.host (0, 1))] = true) (b : A [.reveal (.host (0, 0)), .reveal (.host (1, 0))] = true)
    (l : L [] [.reveal (.host (0, 0)), .reveal (.host (0, 1))] = L [] [.reveal (.host (0, 0)), .reveal (.host (1, 0))]) :
    ¬ PrivOn (recRow P Hs em) mde A L := fun h => by
  have good : ∀ a h, A [.reveal (.host (0, 0)), .reveal (.host a)] = true → (hosts (P := P) (Hs := Hs) (em := em) a h).good mde A = true :=
    fun a h g => by
      refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by cases mde <;> rfl, ?_⟩, rfl⟩, rfl⟩, g⟩
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.lt_of_lt_of_le (show 0 < 2 ^ 24 by decide) (Nat.le_max_right ..)), rfl⟩
  obtain ⟨q, act, _, _, o⟩ := (h accts [] (hosts (0, 1) rfl) (hosts (1, 0) rfl) (good _ _ a) (good _ _ b)
    (by show LeakEq (L [] [_, _]) (L [] [_, _]); exact l ▸ Obs.Iso.refl _)).1 ⟨rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩
  obtain ⟨lt, od, ms, w, ok⟩ := q
  have ev : w.ev.map Ev.req = [.reveal (.host (1, 0)), .reveal (.host (0, 0))] :=
    List.reverse_inj.1 (List.map_reverse.symm.trans (congrArg Prod.fst act))
  have ln : ms.length = 2 := (List.length_map _).symm.trans (congrArg (·.2.length) act)
  match ms, ln, ok, o with
  | [m, m'], _, ok, o =>
    obtain ⟨u, s, t⟩ := run_cons ok
    obtain ⟨_, s', t⟩ := run_cons t
    cases t
    cases was s' ev
    cases s'
    cases was s (List.tail_eq_of_cons_eq ev)
    cases s
    cases (o.2 (.seed 0) (.seed 4) rfl rfl).1.1 rfl

theorem not_privBase {mde} (d : AllowedLeakage.Decl) :
    ¬ PrivOn (recRow P Hs em) mde (admBase d) (leakBaseD d) :=
  not_priv rfl rfl ((leak_d ..).trans (Eq.trans (by decide +kernel) (leak_d ..).symm))
theorem not_privPlus {mde} (d : AllowedLeakage.Decl) :
    ¬ PrivOn (recRow P Hs em) mde admPlus (leakBasePlus d) :=
  not_priv rfl rfl ((leak_d ..).trans (Eq.trans (by decide +kernel) (leak_d ..).symm))
/-- Criterion fails at all values of its parameters. -/
theorem not_criterion (P Hs em mde lax lo hi z calls) : ¬ Criterion (recRow P Hs em) mde lax lo hi z calls :=
  fun h => not_privBase _ h.2.2.2.2.2.2.2.1

theorem oob {A L} (t : LedgerRules.TakenNotions.pair (D := recRow P Hs em) [] A L (LedgerRules.TakenNotions.oob _ 2) (LedgerRules.TakenNotions.oob _ 0) = true) : ¬ PrivOn (recRow P Hs em) .fresh A L :=
  LedgerRules.TakenNotions.lost (D := recRow P Hs em) [] _ _ (fun lt ks d ch q co => LedgerRules.TakenNotions.ground (P := P) (Hs := Hs) (em := em) (cap := none) lt ks d ch q co) t
/-- through NotePrivOOB (a shown zero note of a plan without ground) -/
theorem not_notions (s : SortingForm.Sw) : ¬ Notions (recRow s.par (hGap s.par s.two s.rows) true) laxK ∧ ¬ Notions (recRow s.par (hQuad s.par s.two false 13 8 16384) true) laxK := by
  refine ⟨fun h => oob ?_ h.2.2.1, fun h => oob ?_ h.2.2.1⟩ <;> clear h <;> obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> decide +kernel
end LedgerRules.Lost.ViewLosses
#print axioms LedgerRules.Lost.ViewLosses.not_criterion
#print axioms LedgerRules.Lost.ViewLosses.not_notions
