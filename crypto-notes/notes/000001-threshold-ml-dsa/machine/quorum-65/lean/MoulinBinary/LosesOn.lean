import Moulin.LosesHidden
import Moulin.LosesHeard
import MoulinBinary.HiddenStmt
import MoulinBinary.HeardStmt
/-! Controls: the statements on binaries cover the plays of the controls on programs, and where a flawed program answers in the place of the
binary these plays win. No theorem uses them. -/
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
    {γ : Rat} (hγ : Spread γ) {q n k r g : Nat} (hq : q ≤ 2 ^ 252) (hn : 2 * (W p.1).N + 6 ≤ n ∧ n ≤ 2 ^ 59) (hm : (W p.1).N ≤ k) (hr : 3 ≤ r) (hg : 4 ≤ g) :
    let A := (spy W modq p j y pk).mapQ (·, x); let all := q + 2 ^ 33 * (n + 1); let R := red W A n k r g
    (foundOn (machine B code) code W A ≤
      21 / 20 * (g * (153 / 100 * (E2E.advMLWE R.dist + E2E.succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + (g * tieLoss all + n / 2 ^ 384) +
        advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)) ∧
    foundOn (fun _ => codeMachine (keeper spill)) code W A = 1 ∧ foundOn (fun _ => codeMachine (keeper (says 0))) code W A = 0 := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := spy_budget (W := W) (modq := modq) (p := p) (j := j) (y := y) (pk := pk)
  have o : (spy W modq p j y pk).Budget (fun c => off B code (c, x)) 0 := spy_off hx hy hk
  exact ⟨h W _ q n k r g γ hW hγ hq hn.2 (budget_tag o) (budget_tag (b1.mono (Nat.zero_le _))) (budget_tag (b2.mono hn.1)) (budget_tag (b3.mono hm))
    (budget_tag (b4.mono hr)) (budget_tag (b5.mono hg)), (foundOn_tag ..).trans (spill_loses hW hp hj ne hy hk fun _ _ => trivial),
    (foundOn_tag ..).trans (silence_holds hW hp hj ne hy hk)⟩
/-- The chance of exposed, where the machine M x answers the calls that name x. -/
noncomputable def heardOn (M : ι × Caller Entry → Machine XQ Store) (B : ι → Binary Entry) (code : Entry → Lang.Proc) (W : Num → Com)
    (A : Prog (CmdOn ι) Ans (Plea × ι × Caller Entry)) : Rat :=
  Processor.wins (fun w c => step (M c.2) W w c.1) (start _) (fun o w => (step (M o.2) W w (.hear o.1.1 o.1.2.1)).map
    fun t => decide (off B code (.hear o.1.1 o.1.2.1, o.2) = 0 ∧ exposed W t.2 o.1 t.1)) A
/-- The play for a dispute, on the binary and under the calling program x. -/
def pleadOn (x : ι × Caller Entry) (W : Num → Com) (p : Id) (j : Nat) (inp c c' : Octets) : Prog (CmdOn ι) Ans (Plea × ι × Caller Entry) :=
  ((plead W p j inp c c').map (·, x)).mapQ (·, x)
theorem keys_map {α β : Type} (f : α → β) (d k) : ∀ l, (keys d k l).map f = keys d (k.map f) l
  | [] => rfl
  | _ :: l => congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ => keys_map f d k l))
theorem budget_out {Q A α β : Type} {c : Q → Nat} (f : α → β) : ∀ {T : Prog Q A α} {n}, T.Budget c n → (T.map f).Budget c n
  | .ret _, _, _ => trivial
  | .ask .., _, h => ⟨h.1, fun a => budget_out f (h.2 a)⟩
  | .coin .., _, h => fun b s => budget_out f (h b s)
/-- Nor is a call of the play for a dispute. -/
theorem plead_off (hx : x.2.Ok (B x.1) code) (hl : inp.length ≤ 2 ^ 31 ∧ c.length ≤ 2 ^ 31 ∧ c'.length ≤ 2 ^ 31) :
    (plead W p j inp c c').Budget (fun c => off B code (c, x)) 0 := by
  have z := fun l => fit_zero hx (l := l)
  refine (keys_budget (a := 0) (b := 0) (n := 0) (fun _ => z [] nofun) (fun _ _ => rfl) ?_ _).mono (by omega)
  simp [Prog.Budget, off, z [inp, c] (by simpa using ⟨hl.1, hl.2.1⟩), z [inp, c'] (by simpa using ⟨hl.1, hl.2.2⟩)]
theorem keys_then {α β τ : Type} (st : τ → Cmd XQ → Orc (Ans × τ)) {d} {k : Prog (Cmd XQ) Ans α} {k' : Prog (Cmd XQ) Ans β} {f : α × τ → Orc Bool} {f'}
    (h : ∀ s, (k.via st s).bind f = (k'.via st s).bind f') : ∀ l s, ((keys d k l).via st s).bind f = ((keys d k' l).via st s).bind f'
  | [], s => h s
  | _ :: l, s => by simp only [keys, Prog.via, bind_assoc', keys_then st h l]
theorem heardOn_tag (hx : x.2.Ok (B x.1) code) (hi : inp.length ≤ 2 ^ 31) (code' : Entry → Lang.Proc) :
    heardOn (fun _ => codeMachine code') B code W (pleadOn x W p j inp c c') = heardWith (fun _ => True) code' W (plead W p j inp c c') := by
  have o : off B code (.hear p inp, x) = 0 := fit_zero hx (by simpa using hi)
  simp only [heardOn, heardWith, Processor.wins, pleadOn, via_tag, plead, keys_map]
  rw [keys_then]
  intro s
  simp only [Prog.map, Prog.bind, Prog.via, bind_assoc', o, true_and]
/-- **The statement on binaries covers the play for a dispute**; where a program answers in the place of the binary, its chance is that of the
controls on programs. -/
theorem heardOn_covers {red} (h : HeardOn B code red) (hx : x.2.Ok (B x.1) code) (hW : ∀ d, (W d).Fit)
    (hl : inp.length ≤ 2 ^ 31 ∧ c.length ≤ 2 ^ 31 ∧ c'.length ≤ 2 ^ 31) {γ : Rat} (hγ : Spread γ) {q n k r g : Nat} (hq : q ≤ 2 ^ 252)
    (hn : 2 * (W p.1).N + 3 ≤ n ∧ n ≤ 2 ^ 59) (hm : (W p.1).N ≤ k) (hr : 2 ≤ r) (hg : 3 ≤ g) : let A := pleadOn x W p j inp c c'
    (heardOn (machine B code) B code W A ≤ 21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 3)) (n + 2) (k * r)) ∧
      Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)) ∧
    ∀ code', heardOn (fun _ => codeMachine code') B code W A = heardWith (fun _ => True) code' W (plead W p j inp c c') := by
  have b : ∀ (f : Cmd XQ → Nat) (a : Nat × Nat) n m, (∀ p, f (.make p) = a.1) → (∀ p x, f (.claim p x) = a.2) → (a.1 + a.2) * (W p.1).N + m ≤ n →
      f (.start p .keygen 0 0 0 inp c) + f (.start (p.1, j) .keygen 0 0 0 inp c') + f (.copy 0 true) ≤ m →
      ((plead W p j inp c c').map (·, x)).Budget f n := fun f a n m h1 h2 h3 h4 => by
    rw [plead, keys_map]
    refine (keys_budget (n := m) h1 h2 ?_ _).mono (by rwa [List.length_range])
    simp only [Prog.map, Prog.bind, Prog.Budget]
    exact ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩⟩
  have z := fun l => fit_zero hx (l := l)
  exact ⟨h W _ q n k r g γ hW hγ hq hn.2
    (budget_tag (b _ (0, 0) 0 0 (fun _ => z [] nofun) (fun _ _ => rfl) (by omega) (by
      simp only [off, z [inp, c] (by simpa using ⟨hl.1, hl.2.1⟩), z [inp, c'] (by simpa using ⟨hl.1, hl.2.2⟩)]; decide)))
    (budget_tag (b _ (0, 0) q 0 (fun _ => rfl) (fun _ _ => rfl) (by omega) (Nat.le_refl _)))
    (budget_tag (b _ (1, 1) n 3 (fun _ => rfl) (fun _ _ => rfl) hn.1 (Nat.le_refl _)))
    (budget_tag (b _ (1, 0) k 0 (fun _ => rfl) (fun _ _ => rfl) (by omega) (Nat.le_refl _)))
    (budget_tag (b _ (0, 0) r 2 (fun _ => rfl) (fun _ _ => rfl) (by omega) (Nat.le_refl _)))
    (budget_tag (b _ (0, 0) g 3 (fun _ => rfl) (fun _ _ => rfl) (by omega) (Nat.le_refl _))), heardOn_tag hx hl.1⟩
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.hiddenOn_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.hiddenOn_covers
/-- info: 'Threshold.Moulin.Toy.heardOn_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.heardOn_covers
/-- info: 'Threshold.Moulin.Toy.spy_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.spy_off
/-- info: 'Threshold.Moulin.Toy.plead_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.plead_off
