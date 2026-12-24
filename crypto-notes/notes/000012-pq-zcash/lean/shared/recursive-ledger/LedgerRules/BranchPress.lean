import LedgerRules.Press
/-! The device takes its dials from its own table, by the request's branch; an unknown branch is refused. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (d : Nat) (sd : W) (R : Reads W)
def pressB (tab : List Par) (chk : Par → W → W → SReq W → Option (List (Shown W))) (c : Card W) (en : W) (ln : Option Nat) (own : Bool)
    (q : SReq W) (x : Option R.Sec) := ((tab.find? (·.branch == q.hd.branch)).filter fun Q => Q.off (.slot 77) || q.ends).bind fun Q =>
  pressL o Q d sd R (chk Q) c en ln own q x
theorem pressB_inv {tab chk c en ln own q x r} (h : pressB o d sd R tab chk c en ln own q x = some r) :
    ∃ Q ∈ tab, Q.branch = q.hd.branch ∧ pressL o Q d sd R (chk Q) c en ln own q x = some r :=
  let ⟨Q, a, b⟩ := Option.bind_eq_some_iff.1 h; have a := (Option.filter_eq_some_iff.1 a).1
  ⟨Q, List.mem_of_find?_eq_some a, by simpa using List.find?_some a, b⟩
theorem pressB_ends {tab chk c en ln own q x r} (on : ∀ Q ∈ tab, Q.off (.slot 77) = false) (h : pressB o d sd R tab chk c en ln own q x = some r) :
    q.ends = true := by
  obtain ⟨Q, a, _⟩ := Option.bind_eq_some_iff.1 h; have a := Option.filter_eq_some_iff.1 a
  simpa [on Q (List.mem_of_find?_eq_some a.1)] using a.2
/-- if the head of the table has the request's branch and the request ends, the device answers as pressL does with that entry -/
theorem pressB_head {tab chk c en ln own x} {q : SReq W} {Q : Par} (e : Q.branch = q.hd.branch) (l : q.ends = true) :
    pressB o d sd R (Q :: tab) chk c en ln own q x = pressL o Q d sd R (chk Q) c en ln own q x := by simp [pressB, e, l, Option.filter]
end LedgerRules.ChainCircuits
