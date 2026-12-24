import Frm.TestBox
import Frm.AdPlain
import Frm.AdEngInst
/-! Tests of openings on Shamir shares with adaptive corruptions, over the integers with degree 1. -/
namespace Frm.Test.AdShares
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad Frm.Ad.Eng
variable {H B A C N D : Type}

abbrev halts (h : H) : (H ⊕ A) × Option (B ⊕ C) := (.inl h, none)
abbrev ask (h : H) (b : B) : ((H ⊕ Nat) ⊕ A) × Option ((B ⊕ Unit) ⊕ C) := hon (.inl h) (.inl b)
abbrev corrupt (i : Nat) : ((H ⊕ Nat) ⊕ A) × Option ((B ⊕ Unit) ⊕ C) := hon (.inr i) (.inr ())
abbrev net (n : N) (d : D) : (H ⊕ (N ⊕ A) ⊕ Unit) × Option (B ⊕ (D ⊕ C) ⊕ List Nat) := adv (.inl (.inl n)) (.inl (.inl d))

/-- Party i has the point i, and the records 0 and 1 are shared. Only party 1, whose point is invertible, is corrupted below. -/
def sch : Sch Int Nat Int Int := shamir Int Int (↑·) (fun _ => 1) 1 2
/-- Party i holds the records g ≤ i, with public data g + 1 and value 10 g + 3. The adversary reads the number of reads. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.2 ≤ q.1 then some (q.2 + 1, 10 * q.2 + 3) else none, t + 1), fun t _ => .pure (t, t)⟩
def bp : BoxPar Nat Int Int := ⟨fun _ => true, (3 ≤ ·.length), fun G _ => G.length ≤ 2, 0⟩
/-- The sharing of 0 for record g is (g + 5) i. -/
def zeros : Dist (Hid Nat Int) := .pure fun g i => (g + 5) * i
def rq (l : Nat) (W G : List Nat) : Req Nat Nat Int Int := ⟨l, W, G, fun v => v 0 + 2 * v 1⟩
abbrev r := rq 0 [1, 2, 3] [0, 1]

/-- One party may be corrupted, the sharing of 1 vanishes at it, and the sharings of 0 are the lines through 0. -/
theorem sch_parts : sch.m = 2 ∧ (∀ c, sch.fit c ↔ c.length ≤ 1) ∧ (∀ i, sch.ell [] i = 1) ∧ (∀ i, sch.ell [1] i = 1 - i) ∧
    sch.ZX (5 * ·) ∧ ¬ sch.ZX (5 * · + 1) ∧ ¬ sch.ZX fun i => i * i := by
  simp only [sch, shamir, poly, Lss.msum, Lss.vanish, List.range, List.range.loop, List.foldr, Mod.smul]
  refine ⟨trivial, fun _ => trivial, fun _ => trivial, by grind, ⟨fun _ => 5, by grind⟩, fun ⟨ρ, h⟩ => ?_, fun ⟨ρ, h⟩ => ?_⟩
  · have := h 0; grind
  · have := h 1; have := h 2; grind
/-- Three opening shares belong to one sharing if they lie on a line, and the value is that of the line at 0. -/
theorem code_line (e : Nat → Int) (y) : sch.Code [1, 2, 3] e y ↔ y = 2 * e 1 - e 2 ∧ e 3 = 2 * e 2 - e 1 := by
  simp only [Sch.Code, sch, shamir, poly, Lss.msum, List.range, List.range.loop, List.foldr, Mod.smul]
  refine ⟨fun ⟨_, ⟨ρ, h⟩, k⟩ => ?_, fun h => ⟨_, ⟨fun _ => e 2 - e 1, fun _ => rfl⟩, ?_⟩⟩
  · have := (k 1 (by simp)).trans (h 1); have := (k 2 (by simp)).trans (h 2); have := (k 3 (by simp)).trans (h 3); grind
  · simp; grind
/-- The value of a list that is no sharing is 0. -/
theorem value_line (e : Nat → Int) : sch.value [1, 2, 3] e = if e 3 = 2 * e 2 - e 1 then 2 * e 1 - e 2 else 0 := by
  unfold Sch.value; split
  · next h => have := (code_line _ _).1 (Classical.choose_spec h); simp [this.1, this.2]
  · next h => rw [ite_eq_right fun k => h ⟨_, (code_line _ _).2 ⟨rfl, k⟩⟩]

/-- A list passes at a party that is not corrupted if it has the party's own share, is a sharing, and has the tags of the other honest members. -/
theorem passes_sides :
    let T := [(1, r, 4), (2, r, 5), (3, r, 6), (4, r, 7)]
    Passes sch [] T 2 r (· + 3) ∧ Passes sch [1] T 2 r (fun i => 5 * (i - 2) + 5) = False ∧ Passes sch [1, 3] [(2, r, 5)] 2 r (fun i => 7 - i) ∧
      ¬ Passes sch [2] T 2 r (· + 3) ∧ ¬ Passes sch [] T 5 r (· + 3) ∧ ¬ Passes sch [1] T 2 r (fun i => if i = 1 then 0 else i + 3) ∧
      ¬ Passes sch [] T.tail 2 r (· + 3) ∧ ¬ Passes sch [] T 2 (rq 1 [1, 2, 3] [0, 1]) (· + 3) := by
  simp [Passes, rq, code_line]

local macro "runs" : tactic => `(tactic| steps [engine, engP, engH, plain, plainP, plainH, Sch.deal, Eng.ans, Z.fix, Sch.share, Sch.cut, Eng.look, Passes,
  Fam.dyn, mem, Simu.on, sim, Ls.drawStep, step, act, catchUp, eqs, Sch.mv, Sch.entry, boxA, Ad.par, box, BSt.Asked, sch_parts,
  src, bp, zeros, rq,
  readAll, read1, Cache.keep, Cache.val, Mod.smul, code_line, value_line])

/-- Requests that are refused, and calls that pass to the source. -/
abbrev refused : List (((BH Nat Nat Int Int ⊕ Nat) ⊕ (EN Nat Nat Int Int ⊕ Unit) ⊕ Unit) × Option ((BB Nat Int ⊕ Unit) ⊕ (ED Nat Nat Int Int ⊕ Nat) ⊕ List Nat)) :=
  [ask (.opn 4 r) (.bit false), ask (.opn 2 (rq 0 [1, 2] [0])) (.bit false), ask (.opn 2 (rq 0 [1, 2, 3] [0, 1, 2])) (.bit false),
   ask (.opn 0 (rq 0 [0, 1, 2] [0, 1])) (.bit false), net (.peek 0 1) (.share none), net (.mem 1) (.mem none), corrupt 1, ask (.opn 1 r) (.bit false),
   net .tags (.tags []), ask (.info 0 1) (.pub none), ask (.info 2 1) (.pub (some 2)), adv (.inl (.inr ())) (.inl (.inr 4)), adv (.inr ()) (.inr [1]),
   halts (.inr 2)]

/-- Requests from outside the set, for a small set, for too many records, without the records or from a corrupted party send no share. -/
theorem shares_refuse : Says (engine sch bp zeros src) refused ∧ Says (plain sch bp zeros src fun _ g => 10 * g + 3) refused ∧
    Says ((sim sch (fun _ _ => 0) zeros Unit Nat).on (boxA sch.fit bp src)) refused := by
  refine ⟨?_, ?_, ?_⟩ <;> runs

/-- A record read before the corruption is shared with 1 and one read after it with 1 − i, so that the share of party 1 does not change.
A party accepts the value of a list that passes. -/
theorem engine_run : Says (engine sch bp zeros src)
    [ask (.info 2 0) (.pub (some 1)), corrupt 1, net (.peek 0 1) (.share (some 8)), net (.peek 1 1) (.share (some 6)), ask (.opn 2 r) (.bit true),
     net (.peek 1 1) (.share (some 6)), net (.take 2 r (29 - 9 * ·)) (.bit false), ask (.opn 3 r) (.bit true), ask (.opn 3 (rq 1 [1, 2, 3] [1])) (.bit true),
     net .tags (.tags [(3, rq 1 [1, 2, 3] [1], -16), (3, r, 2), (2, r, 11)]), ask (.get 2 r) (.val none), net (.take 2 r (29 - 9 * ·)) (.bit true),
     ask (.get 2 r) (.val (some 29)), ask (.get 3 r) (.val none), ask (.get 2 (rq 1 [1, 2, 3] [1])) (.val none), ask (.info 3 2) (.pub (some 3)),
     net (.peek 2 1) (.share (some 7))] := by runs

/-- The ordinary dealer shares the records below 2 at the start. The adversary reads what a corrupted party has accepted. -/
theorem plain_run : Says (plain sch bp zeros src fun _ g => 10 * g + 3)
    [ask (.opn 1 r) (.bit true), ask (.opn 2 r) (.bit true), ask (.opn 3 r) (.bit true), ask (.opn 1 (rq 1 [1, 2, 3] [])) (.bit true),
     net .tags (.tags [(1, rq 1 [1, 2, 3] [], 46), (3, r, 80), (2, r, 63), (1, r, 46)]), net (.take 1 r (29 + 17 * ·)) (.bit true),
     net (.take 2 r (29 + 17 * ·)) (.bit true), net (.take 1 r (29 + 17 * ·)) (.bit true), ask (.get 1 r) (.val (some 29)), ask (.get 3 r) (.val none),
     corrupt 1, net (.mem 1) (.mem (some [(r, 29), (r, 29)])), net (.mem 2) (.mem none), net (.take 1 r (29 + 17 * ·)) (.bit false),
     net (.peek 0 1) (.share (some 8)), net (.peek 1 1) (.share (some 19)), net (.peek 2 1) (.share (some 7)), net (.peek 1 2) (.share none)] := by runs

/-- The simulator adds the opened value to its sharings of 0. At a corruption it moves them, so that the opening shares seen stay the same. -/
theorem sim_run :
    let s : Req Nat Nat Int Int := ⟨0, [1, 2, 3], [0], (· 0)⟩
    Says ((sim sch (fun l _ => (l.map fun p => p.2 * p.1 fun _ => 1).headD 0) zeros Unit Nat).on (boxA sch.fit bp src))
      [ask (.opn 2 s) (.bit true), net .tags (.tags [(2, s, 13)]), net .tags (.tags [(2, s, 13)]), corrupt 1, net (.peek 0 1) (.share (some 8)),
       net (.peek 1 1) (.share (some 9)), net (.peek 2 1) (.share (some 7)), net (.take 2 s (3 + 5 * ·)) (.bit false), ask (.opn 3 s) (.bit true),
       net .tags (.tags [(3, s, 18), (2, s, 13)]), ask (.get 2 s) (.val none), net (.take 2 s (3 + 5 * ·)) (.bit true), ask (.get 2 s) (.val (some 3)),
       ask (.get 3 s) (.val none)] ∧
    Says ((sim sch (fun _ _ => 3) zeros Unit Nat).on (boxA sch.fit bp src))
      [ask (.opn 1 s) (.bit true), ask (.opn 2 s) (.bit true), ask (.opn 3 s) (.bit true), net (.take 1 s (3 + 5 * ·)) (.bit true),
       net (.take 1 s (3 + 5 * ·)) (.bit true), net (.take 2 s (3 + 5 * ·)) (.bit true), corrupt 1, net (.mem 1) (.mem (some [(s, 3), (s, 3)]))] := by
  constructor <;> runs

end Frm.Test.AdShares
