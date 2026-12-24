import Sylvanite.Witness.TimedPerm
import Sylvanite.Spec.Leak.ExtraClaims
/-! The budgets of the claims against servers bar no kind of call, and one call of each kind costs little. -/
namespace Sylvanite.Witness.Budgets
open Final Cost Model Scheme Sylvanite.Comp Timed
variable {L α G : Type} {RG : G → Type} {M : Model Final.Bytes (Bridge.RB Final.Bytes Block)}

/-- One hash call, then these calls. -/
def calls (qs : List G) (a : α) : M.Adv G RG α :=
  .query (.inl (.inr [])) fun _ => qs.foldr (fun q k => .query (.inr q) fun _ => k) (.pure a)

theorem bound_calls {qs : List G} {a : α} {w : (M.E ⊕ Final.Bytes) ⊕ G → ℕ} {n} {P : α → Prop}
    (h : w (.inl (.inr [])) + (qs.map fun q => w (.inr q)).sum ≤ n) (p : P a) : (calls (RG := RG) qs a).Bound w n P := by
  refine ⟨by omega, fun _ => ?_⟩
  replace h : (qs.map fun q => w (.inr q)).sum ≤ n - w (.inl (.inr [])) := by omega
  generalize n - _ = m at h
  induction qs generalizing m with
  | nil => exact p
  | cons q qs ih => exact ⟨by simp at h; omega, fun _ => ih _ (by simp at h; omega)⟩

theorem cost_calls {qs : List G} {a : α} {w : (M.E ⊕ Final.Bytes) ⊕ G → ℕ} {n}
    (h : w (.inl (.inr [])) + (qs.map fun q => w (.inr q)).sum ≤ n) : (calls (RG := RG) qs a).Cost w n :=
  (bound_calls (P := fun _ => True) h trivial).cost

/-- Calls of each kind that the one-more bound without values and sessions (`Secure.omu`) allows. `all` adds the other
server calls and `victim` lists further calls of the password game. `nPlain` counts `plain`, `nAll` counts `all`, and `nPw`
counts an enrolment, `all` and `victim`. -/
def plain : List Srv := [.key none, .key (some (0, [1])), .corrupt 1, .upkeep 0, .eval 0 [] [1], .check 0 [] [1] [2]]
def all : List Srv := plain ++ [.value 0 [] [1], .session 0 [] [[1]] true, .start 0 [] [[1]], .finish 0 [1]]
def victim : List Pw := [.steal 0 [], .watch 0 [], .start 0 [], .cli (.load (.full [1] none)), .cli (.load (.short [1] [2])),
  .cli (.start 0 [] ()), .cli (.finish 0 [1])]
def nPlain : Count := ⟨1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0⟩
def nAll : Count := ⟨1, 2, 1, 1, 1, 1, 2, 1, 0, 0, 0⟩
def nPw : Count := ⟨1, 2, 1, 1, 2, 1, 4, 1, 2, 1, 1⟩

theorem within (a : α) (D) : AtServers (calls (M := M) (RG := Srv.Ans L) plain a) nPlain ∧
    AtServers (calls (M := M) (RG := Srv.Ans L) all a) nAll ∧
    Within (calls (M := M) (RG := Pw.Ans L) (.enrol D :: all.map .srv ++ victim) a) Pw.srvCalls Pw.cliCalls nPw := by
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> refine cost_calls (M := M) ?_ <;> dsimp only [Sum.elim] <;>
    (try simp only [List.cons_append, List.map_cons, List.sum_cons]) <;>
    first | decide | exact le_of_eq_of_le (congrArg (_ + ·) (congrArg (· + _) (show _ = 0 from rfl))) (by decide)

theorem withinP {l} (hl : 2 ≤ l) (a : α) (D) : AtServersP l (calls (RG := Srv.Ans L) all a) nAll (2 ^ 61) ∧
    WithinP l (calls (RG := Pw.Ans L) (.enrol D :: all.map .srv ++ victim) a) Pw.srvCalls Pw.cliCalls nPw (2 ^ 62) := by
  have p : (Shake.pad []).length = 1 := by decide +kernel
  have ⟨_, b, c⟩ := within (M := Rpm) (L := L) a D
  refine ⟨⟨b, ?_, ?_⟩, c, ?_, ?_⟩ <;> refine cost_calls (M := Rpm) ?_ <;> dsimp only [Sum.elim, Sponge.calls, Sponge.long] <;>
    simp [all, plain, victim, Pw.srvCalls, Pw.cliCalls, Srv.keccaks, Srv.long, Shake.sponge, p] <;> omega

/-- The same calls meet the premises of the claims that bound running time. -/
theorem timed_premises (a : α) : Checks (calls (RG := Srv.Ans L) plain ((0, [], [([1], [2])]) : Forgery)) ⟨1, 5, 1⟩ 20 ∧
    Wide (calls (RG := Srv.Ans L) plain ((0, [], [([1], [2])]) : Forgery)) srvNums srvStrs forged (1 - ·.wCheck) nPlain 0 50 ∧
    Asks (calls (RG := Srv.Ans L) all a) srvStrs corrupts ⟨0, 0, 1⟩ 50 ∧
    Wide (calls (RG := Srv.Ans L) all a) srvNums srvStrs (fun _ => []) (1 - ·.wCheck) nAll 0 50 ∧
    let B := calls (M := timed) (RG := Told.Out L) (.set [1] :: (all.map Pw.srv ++ victim).map .pw) a
    Within B Told.srvCalls Told.cliCalls nPw ∧ Asks B toldStrs Told.spare ⟨0, 0, 2⟩ 90 ∧
      Wide B toldNums toldStrs (fun _ => []) (fun _ => 1) nPw 0 90 := by
  refine ⟨⟨?_, ?_, ?_, bound_calls ?_ ?_⟩, ⟨⟨?_, bound_calls ?_ ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, bound_calls ?_ ?_⟩, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, bound_calls ?_ ?_⟩, ?_, ?_⟩
  all_goals first | exact cost_calls (M := timed) (by decide) | decide

/-- The work and the steps that these counts stand for in the bounds. -/
theorem prices : nPw.work + 6 * nPw.hash ≤ 2 ^ 45 ∧ (nPw.told (2 ^ 20)).work + 6 * (nPw.told (2 ^ 20)).hash ≤ 2 ^ 45 ∧
    ∀ r ∈ [Rates.plain, .tagged, Rates.plain.long, Rates.tagged.long],
      strings nPw + (32 + r.weight) * 1 ≤ 2 ^ 47 ∧ r.steps nAll ⟨1, 5, 1⟩ 50 50 ≤ 2 ^ 64 ∧ r.steps nPw ⟨1, 5, 2⟩ 90 90 ≤ 2 ^ 76 := by
  decide

/-- For these calls the machines add at most 2^64 steps to the adversary's, and ask the PRF once for each slot, output and test. -/
theorem quick {Z : Suite} {r} (hr : r ∈ [Rates.plain, .tagged, Rates.plain.long, Rates.tagged.long]) (N : Machines Z L) (F t) :
    (∀ A : timed.Adv G RG α, Quick r N A F nAll ⟨1, 5, 1⟩ t 50 50 →
      N.Run (F 1) (t + 2 ^ 64) 1 1 ∧ (N.onPrf (F 1)).Calls (2 * Z.P.nMain + Z.P.nChk + 2)) ∧
    ∀ (d : Aeneas.Std.Usize) (A : timedP.Adv G RG α), 136 * d.val < 2 ^ 30 → QuickP r d N A F nAll ⟨1, 5, 1⟩ t 50 50 →
      (N.onPrf (F 1)).Runs (t + 2 ^ 64) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨fun A h => ?_, fun d A hd h => Bound.mono (h 1 (by decide)).1.2.2.1 ?_ fun _ h => h⟩
  · have ⟨a, b, c, e⟩ := (h 1 (by decide)).1
    have k : t + r.steps nAll ⟨1, 5, 1⟩ 50 50 ≤ t + 2 ^ 64 := Nat.add_le_add_left (by rcases hr with rfl | rfl | rfl | rfl <;> decide) _
    exact ⟨⟨fun i x y => (a i x y).mono k fun _ h => h, fun i x y => (b i x y).mono k fun _ h => h, c.mono k fun _ h => h, e⟩,
      e.mono (by simp [nAll])⟩
  · rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [Rates.steps, overhead, bytesP, nAll, Rates.plain, Rates.tagged, Rates.long] <;> omega

end Sylvanite.Witness.Budgets
