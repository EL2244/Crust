import Frm.TestProg
import Frm.AdPlainSch
/-! Tests of a program on Shamir openings with adaptive corruptions and of its reduction, modulo 7. -/
namespace Frm.Test.AdOnShares
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad Frm.Ad.Eng

abbrev F := Arith.Zp 7
def pt (i : Nat) : F := [0, 1, 2, 3].getD i 0
def inv (i : Nat) : F := [0, 1, 4, 5].getD i 0
def φ (v : Nat → F) : F := 2 * v 1
private theorem lin : Lin F [0, 1] φ :=
  ⟨fun a b r => show 2 * (a 1 + r * b 1) = 2 * a 1 + r * (2 * b 1) by grind, fun _ _ h => by simp at h; simp [φ, h]⟩
/-- The parties 1, 2, 3 open φ once. -/
def once : Prg Nat Unit Unit Unit F F Unit Unit :=
  ⟨false, fun _ => [0, 1], fun _ _ => some [1, 2, 3], fun _ _ _ vs => .ret (if vs = [] then some φ else none), 0⟩
def r : Req Nat (Lab Unit Unit) F F := ⟨((), (), 1), [1, 2, 3], [0, 1], φ⟩
def val (g : Nat) : F := if g = 0 then 3 else 5
def src : Src Nat Unit F Unit Unit := ⟨Unit, .pure (), fun _ q => .pure (some ((), val q.2), ()), fun _ _ => .pure ((), ())⟩
abbrev S := shamir F F pt inv 1 2
private theorem parts : S.m = 2 ∧ (∀ c, S.fit c ↔ c.length ≤ 1) ∧ (∀ i, S.ell [] i = 1) ∧ ∀ i, S.ell [3] i = (1 - 5 * pt i) * 1 :=
  ⟨rfl, fun _ => .rfl, fun _ => rfl, fun _ => rfl⟩
private theorem on_line (e : Nat → F) : (∃ y, S.Code [1, 2, 3] e y) ↔ e 3 = 2 * e 2 - e 1 := by
  simp only [Sch.Code, S, shamir, poly, Lss.msum, List.range, List.range.loop, List.foldr, Mod.smul]
  refine ⟨fun ⟨_, _, ⟨ρ, h⟩, k⟩ => ?_, fun h => ⟨2 * e 1 - e 2, _, ⟨fun _ => e 2 - e 1, fun _ => rfl⟩, ?_⟩⟩
  · have := (k 1 (by simp)).trans (h 1); have := (k 2 (by simp)).trans (h 2); have := (k 3 (by simp)).trans (h 3)
    simp [pt] at *; grind
  · simp [pt]; grind

/-- With degree 1, two records and all coefficients 1, party i has the shares 3 + i and 5 + i, a list on a line passes, and one party may be corrupted. -/
theorem onShares_run :
    let low (q : EN Nat (Lab Unit Unit) F F) (a : ED Nat (Lab Unit Unit) F F) := adv (.inr (.inl (.inl (.inl q)))) (.inr (.inl (.inl (.inl a))))
    Says (onShares once (· = [1, 2, 3]) pt inv [1] 1 2 (fun _ => True) 0 [()] src fun _ => val)
      [hon (.inl (.approve (1, (), none))) (.inl .unit), hon (.inl (.approve (2, (), none))) (.inl .unit), adv (.inl (.inl (1, .begin () ()))) (.inl (.inl ())),
       adv (.inl (.inl (2, .begin () ()))) (.inl (.inl ())), hon (.inr 3) (.inr ()), low (.peek 0 3) (.share (some 6)), low (.peek 1 3) (.share (some 1)),
       low (.take 2 r (3 + 2 * pt ·)) (.bit true), low (.take 2 r fun i => if i = 3 then 0 else 3 + 2 * pt i) (.bit false), (.inl (.inr 2), none)] := by
  steps [onShares, schemeA, runA, up, plain, plainP, plainH, Eng.ans, Passes, on_line, Sch.deal, Sch.cut, uniform, prodF, setAt, poly, Lss.msum, fieldBox, lin,
    Fam.dyn, Ad.pol, mem, Frm.run, party, infos, opn, advance, oracle, HP.prog, Prg.name, Approved, readAll, read1, Cache.keep, E_one, once, r, src, List.range,
    List.range.loop, Mod.smul, pt, φ, val, parts]

/-- The numbers in an answer: 1 for a list that passes, a share, or the opening shares. -/
def view : (SB Unit Unit ⊕ Unit) ⊕ (Unit ⊕ Option (Late.Phs Nat Unit Unit Unit F F)) ⊕ ((ED Nat (Lab Unit Unit) F F ⊕ Unit) ⊕ List Nat) ⊕ Unit → List F
  | .inr (.inr (.inl (.inl (.inl (.bit true))))) => [1]
  | .inr (.inr (.inl (.inl (.inl (.share (some x)))))) => [x]
  | .inr (.inr (.inl (.inl (.inl (.tags l))))) => l.map (·.2.2)
  | _ => []

/-- On the ideal execution the reduction shows the same opening shares, solves for record 1 at the corruption, and stops at a second corruption. -/
theorem reduce_run (G : List (List F) → Rat) :
    let low (q : EN Nat (Lab Unit Unit) F F) := Sum.inr (.inr (.inl (.inl (.inl q))))
    let run qs := ((reduce once (· = [1, 2, 3]) pt inv [1] [2] [id] 1 2 (fun _ => True) 0 Unit Unit ((script qs).map (·.map view))).out
      (ideal once (Ad.pol (· = [1, 2, 3]) []) 0 [()] src).sys).E G
    run [.inl (.inl (.approve (1, (), none))), .inl (.inl (.approve (2, (), none))), .inr (.inl (.inl (1, .begin () ()))), .inr (.inl (.inl (2, .begin () ()))),
      low .tags, .inl (.inr 3), low (.peek 0 3), low (.peek 1 3), low (.take 2 r (3 + 2 * pt ·))] = G [[], [], [], [], [0, 5], [], [3], [1], [1]] ∧
    run [.inl (.inr 3), .inl (.inr 2)] = 0 := by
  unfolds [reduce, toStill, Simu.absorb, Simu.comp, Simu.left, Simu.right, Ad.still, pass, lf, upc, pubsP, approveAll, TS.Ready, sim, Ls.drawStep, step, act,
    catchUp, eqs, Sch.mv, Sch.entry, simA, simAt, Ad.ans, simRun, impl, value, hold, holdAll, SBox.Asked, ideal, exec, pubs, ESt.Ready, Pol.Signed, Pol.Gate,
    Eng.ans, Passes, on_line, Sch.cut, uniform, prodF, setAt, poly, Lss.msum, fieldBox, lin, Ad.pol, Ad.par, mem, party, infos, opn, advance, oracle, HP.prog,
    Prg.name, Approved, read1, Cache.keep, Cache.val, E_one, once, r, src, List.range, List.range.loop, Mod.smul, view, Prog.fail, parts,
    and_or_left, exists_or, φ, val, pt]
  rfl

end Frm.Test.AdOnShares
