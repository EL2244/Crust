import AccountVoids.TableOwnPrivacy
import AccountVoids.TableLiteralVoids
import HostLayer.Faults
import LedgerRules.PrivacyPairs
/-! The three models of the table: clause (A) fails at L0 and L0+; the classes of table_priv hold runs that differ. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace LedgerRules.Lost
open LedgerRules.ChainCircuits LedgerRules.HostCore
/-- clause (A) of PrivOn alone -/
def ClauseA (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) : Prop := ∀ accts roles (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ q' : Play D accts roles, q'.act = q.act ∧ q'.good mde P = true ∧ LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)
theorem ClauseA.of {D mde P L} (h : PrivOn D mde P L) : ClauseA D mde P L := fun a r p q x y l => (h a r p q x y l).1
/-- a host's keys begin with the word of the party's authority -/
def HostKeys (D : Design) : Prop := ∀ lt sd j, (D Term (symOps lt)).docPK ((D Term (symOps lt)).pak sd j) = let k := pak (symOps lt) box sd j; .ws [k.au, k.bl, k.nk, k.hk]
variable {D : Design}
def hostsOf (D : Design) (a : Acct) (h : accts.contains a = true) : Play D accts [] :=
  ⟨Term.lt, ord, [.reveal (.host (0, 0)), .reveal (.host a)], _, by
    simp only [run, List.foldlM_cons, List.foldlM_nil, step, revOk, symEnv, h]; rfl⟩
theorem not_A (k : HostKeys D) {mde A} {L : Leak}
    (a : A [.reveal (.host (0, 0)), .reveal (.host (0, 1))] = true) (b : A [.reveal (.host (0, 0)), .reveal (.host (1, 0))] = true)
    (l : L [] [.reveal (.host (0, 0)), .reveal (.host (0, 1))] = L [] [.reveal (.host (0, 0)), .reveal (.host (1, 0))]) : ¬ ClauseA D mde A L := fun h => by
  have good : ∀ a h, A [.reveal (.host (0, 0)), .reveal (.host a)] = true → (hostsOf D a h).good mde A = true :=
    fun a h g => by
      refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by cases mde <;> rfl, ?_⟩, rfl⟩, rfl⟩, g⟩
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.lt_of_lt_of_le (show 0 < 2 ^ 24 by decide) (Nat.le_max_right ..)), rfl⟩
  obtain ⟨q, act, _, _, o⟩ := h accts [] (hostsOf D (0, 1) rfl) (hostsOf D (1, 0) rfl) (good _ _ a) (good _ _ b)
    (by show LeakEq (L [] [_, _]) (L [] [_, _]); exact l ▸ Obs.Iso.refl _) ⟨rfl, fun _ _ _ _ => ⟨.rfl, rfl⟩⟩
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
    have := (o.2 (.seed 0) (.seed 4) rfl rfl).1
    simp only [Play.seen, hostsOf, World.emit, World.start, keys, k Term.lt, k lt] at this
    cases this.1 rfl
/-- (A) fails at L0 and at L0+ for the three models and the two cores, whatever they declare -/
theorem target_lost (s : SortingForm.Sw) (mde d) : ∀ D ∈ [tabA, tabB, tabC, SettingsPrivacy.N s, SettingsPrivacy.V s],
    ¬ ClauseA D mde (admBase d) (leakBaseD d) ∧ ¬ ClauseA D mde admPlus (leakBasePlus d) := fun D m => by
  have k : HostKeys D := by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl <;> exact fun _ _ _ => rfl
  exact ⟨not_A k rfl rfl ((leak_d ..).trans (Eq.trans (by decide +kernel) (leak_d ..).symm)), not_A k rfl rfl ((leak_d ..).trans (Eq.trans (by decide +kernel) (leak_d ..).symm))⟩
end LedgerRules.Lost
namespace LedgerRules.SharedClauses
open LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.Criterion LedgerRules.SettingsPrivacy LedgerRules.SettingsPrivacy.Pairs LedgerRules.Sort LedgerRules.Priv.TallyMatch
open Law.StandardPayment.Trees (le le_ok)
def scanning (r : Faults.Rel Term) : Core Term := let o := symOps le
  { tabB Term o with R := r, prove := fun k d ch p _ _ fee dp _ => Faults.proveOn o r false k d ch p fee dp }
theorem onB {z B L C} (h : check (scanning (Fast.Rs (symOps le) Faults.P Faults.Hs)) Fast.light z B L C le = true) : Pairs.Apart tabB B L C le := by
  obtain ⟨law, -⟩ := duties_blt (SortingForm.Sw.quadOk SettingsGames.stdSetting true 16384) le_ok.1
  rw [Fast.Rs_eq _ Faults.P Faults.Hs law] at h; exact apart_of (D := tabB) le_ok.1 Fast.light_ok h
theorem table_apart : Pairs.Apart tabB (on (cut (inPool gT)) (own false)) (leakK gT) [.pool] le ∧ Pairs.Apart tabB (on (cut (inBase s [] gT)) (own false)) (leakBaseD s.decl) [] le :=
  ⟨onB (z := .grid) (by play_check), onB (z := .grid) (by play_check)⟩
theorem table_alike : Pairs.Alike tabB (on (cut (inPool gT)) (own false)) (leakK gT) [.pool] ∧ Pairs.Alike tabB (on (cut (inBase s [] gT)) (own false)) (leakBaseD s.decl) [] :=
  ⟨table_apart.1.alikeO le_ok.2 (table_priv .fresh Pairs.accts _).1.1.1.1, table_apart.2.alikeO le_ok.2 (table_priv .fresh Pairs.accts _).2.1.1.1.1⟩
/-! Padded payments, on the copy that renames the voids' owner. -/
open LiteralVoids
def keyC (x : Term) : Term := match x with
  | .h _ (.cons (.h _ (.cons _ (.cons (.h _ (.cons _ (.cons _ (.cons (.num j) _)))) _))) _) => if x = zk .stdFour (3, 0) j.toNat then LiteralVoids.nm (3, 0) j.toNat else x
  | _ => x
theorem keyC_eq : keyC = LiteralVoids.keyN .stdFour (3, 0) := funext fun x => by
  by_cases h : ∃ j, HEq x (zk .stdFour (3, 0) j)
  · obtain ⟨j, e⟩ := h; cases eq_of_heq e
    exact (if_pos rfl : keyC (zk .stdFour (3, 0) j) = LiteralVoids.nm (3, 0) j).trans ((key_eq (P := .stdFour) (s := (3, 0)) 3 j).trans (if_pos rfl)).symm
  · rw [LiteralVoids.keyN, dif_neg h]; unfold keyC; split
    · exact if_neg fun e => h ⟨_, heq_of_eq e⟩
    · rfl
def padded (v : Term) (key : Term → Term) (idle : Term → Bool) (r : Faults.Rel Term) : Core Term :=
  lit (.num 0) v (scanning r) (swN (.num 0) v) (swQ (.num 0) v) (swP (.num 0) v) key idle
theorem onLit {B L C} (h : check (padded (.adv 0) keyC (· == .seed 3) (Fast.Rs (symOps le) Faults.P Faults.Hs)) Fast.light .padded B L C le = true) : Pairs.Apart (litB (3, 0)) B L C le := by
  obtain ⟨law, -⟩ := duties_blt (SortingForm.Sw.quadOk SettingsGames.stdSetting true 16384) le_ok.1
  have k : ∀ v key idle r, v = put (.adv 0) (Term.num 0) → key = LiteralVoids.keyN .stdFour (3, 0) → idle = idl (3, 0) → r = R (symOps le) Faults.P Faults.Hs box →
      check (padded v key idle r) Fast.light .padded B L C le = true → Pairs.Apart (litB (3, 0)) B L C le := fun _ _ _ _ a b c d h => by
    subst a b c d; exact apart_of (D := litB (3, 0)) le_ok.1 Fast.light_ok h
  exact k _ _ _ _ (put_eq ..).symm keyC_eq (funext fun x => Bool.eq_iff_iff.2 ⟨fun e => by unfold idl; exact @decide_eq_true _ (_) (heq_of_eq (beq_iff_eq.1 e)), fun e => beq_iff_eq.2 (eq_of_heq (@of_decide_eq_true _ (_) e))⟩) (Fast.Rs_eq _ _ _ law) h
theorem padded_alike : let vo := VoidMachine.voided gT (3, 0) (unserved fun _ => true)
    Pairs.Alike (litB (3, 0)) (on (vo (cut (inPool gT))) (own false)) (leakK gT) [.pool] ∧ Pairs.Alike (litB (3, 0)) (on (vo (cut (inBase s [] gT))) (own false)) (leakBaseD s.decl) [] :=
  ⟨(onLit (by play_check)).alikeO le_ok.2 (table_lit .fresh Pairs.accts _ _ _).1.1.1.1, (onLit (by play_check)).alikeO le_ok.2 (table_lit .fresh Pairs.accts _ _ _).2.1.1.1.1⟩
end LedgerRules.SharedClauses
#print axioms LedgerRules.Lost.target_lost
#print axioms LedgerRules.SharedClauses.table_alike
#print axioms LedgerRules.SharedClauses.padded_alike
