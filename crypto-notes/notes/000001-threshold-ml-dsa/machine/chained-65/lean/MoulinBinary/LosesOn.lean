import Moulin.LosesHidden
import MoulinBinary.HiddenStmt
/-! Controls: the statement on shares, on binaries, covers the play for a share, and where a flawed program answers in the place of the
binary this play wins. No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Lang Processor Classical

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {x : ι × Caller Entry} {W : Num → Com} {p : Id} {j : Nat} {y pk inp c c' : Octets}
  {modq : Bool}
theorem via_tag {Q Q' A τ α : Type} (e : Q → Q') (st : τ → Q' → Orc (A × τ)) : ∀ (T : Prog Q A α) (s : τ), (T.mapQ e).via st s = T.via (fun s q => st s (e q)) s
  | .ret _, _ => rfl
  | .ask q k, s => congrArg (st s (e q)).bind (funext fun r => via_tag e st (k r.1) r.2)
  | .coin d k, s => congrArg (Prog.coin d) (funext fun b => via_tag e st (k b) s)
theorem budget_tag {Q Q' A α : Type} {e : Q → Q'} {f : Q' → Nat} : ∀ {T : Prog Q A α} {n}, T.Budget (fun q => f (e q)) n → (T.mapQ e).Budget f n
  | .ret _, _, _ => trivial
  | .ask .., _, h => ⟨h.1, fun a => budget_tag (h.2 a)⟩
  | .coin .., _, h => fun b s => budget_tag (h b s)
theorem fit_zero (h : x.2.Ok (B x.1) code) {l : List Octets} (k : ∀ z ∈ l, z.length ≤ 2 ^ 31) : unfit (B x.1) code x.2 l = 0 :=
  if_pos ⟨h, List.all_eq_true.2 fun z m => decide_eq_true (k z m)⟩
/-- The chance of found, where the machine M x answers the calls that name x. -/
noncomputable def foundOn (M : ι × Caller Entry → Machine XQ Store) (code : Entry → Lang.Proc) (W : Num → Com) (A : Prog (CmdOn ι) Ans Guess) : Rat :=
  Processor.wins (fun s c => stepL (M c.2) W s c.1) (start _, []) (fun o s => .ret (decide (found (codeMachine code) W s o))) A
theorem foundOn_tag (code' : Entry → Lang.Proc) (A : Prog (Cmd XQ) Ans Guess) :
    foundOn (fun _ => codeMachine code') code W (A.mapQ (·, x)) = foundWith (fun _ => True) code' W A := by
  simp only [foundOn, foundWith, Processor.wins, via_tag, true_and]; rfl
/-- No call of the play for a share is outside the premise on callers. -/
theorem spy_off (hx : x.2.Ok (B x.1) code) (hy : y.length = 64) (hk : pk.length = 1952) :
    (spy W modq p j y pk).Budget (fun c => off B code (c, x)) 0 := by
  refine (keys_budget (a := 0) (b := 0) (n := 0) (fun _ => fit_zero hx (l := []) nofun) (fun _ _ => rfl) ?_ _).mono (by omega)
  have z := fun l => fit_zero hx (l := l)
  simp [spyRest, Prog.Budget, off, z, hy, hk]
/-- **The statement on binaries covers the play for a share**, under each calling program that keeps its rules; the play wins where the program
that reveals answers, and loses where the silent one does. -/
theorem hiddenOn_covers {red} (h : HiddenOn B code red) (hx : x.2.Ok (B x.1) code) (hW : ∀ d, (W d).Fit) (hp : Honest W p) (hj : Honest W (p.1, j)) (ne : j ≠ p.2) (hy : y.length = 64) (hk : pk.length = 1952)
    {γ : Rat} (hγ : Spread γ) {q n k r g : Nat} (hq : q ≤ 2 ^ 120) (hn : 2 * (W p.1).N + 6 ≤ n ∧ n ≤ 2 ^ 59) (hm : (W p.1).N ≤ k) (hr : 3 ≤ r) (hg : 4 ≤ g) :
    let A := (spy W modq p j y pk).mapQ (·, x); let all := q + 2 ^ 33 * (n + 1); let R := red W A n k r g
    (foundOn (machine B code) code W A ≤
      21 / 20 * (g * (38 / 25 * (E2E.advMLWE R.dist + E2E.succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + (g / 2 ^ 146 + n / 2 ^ 249) +
        advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)) ∧
    foundOn (fun _ => codeMachine (keeper spill)) code W A = 1 ∧ foundOn (fun _ => codeMachine (keeper (says 0))) code W A = 0 := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := spy_budget (W := W) (modq := modq) (p := p) (j := j) (y := y) (pk := pk)
  have o : (spy W modq p j y pk).Budget (fun c => off B code (c, x)) 0 := spy_off hx hy hk
  exact ⟨h W _ q n k r g γ hW hγ hq hn.2 (budget_tag o) (budget_tag (b1.mono (Nat.zero_le _))) (budget_tag (b2.mono hn.1)) (budget_tag (b3.mono hm))
    (budget_tag (b4.mono hr)) (budget_tag (b5.mono hg)), (foundOn_tag ..).trans (spill_loses hW hp hj ne hy hk fun _ _ => trivial),
    (foundOn_tag ..).trans (silence_holds hW hp hj ne hy hk)⟩
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.hiddenOn_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.hiddenOn_covers
/-- info: 'Threshold.Moulin.Toy.spy_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.spy_off
