import Moulin.Toy
import Moulin.Hidden
import Moulin.JBytes
/-! Controls: a program that reveals a stored share loses the game on shares with chance 1 and with no fault, and the program that does not
reveal it does not lose the same play. No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Skel.Dist Lang Orc Classical
open E2E (Y)

/-- The chance of found and of g on the last world. -/
noncomputable def foundWith (g : World Store → Prop) (code : Entry → Lang.Proc) (W : Num → Com) (A : Prog (Cmd XQ) Ans Guess) : Rat :=
  (((A.via (stepL (codeMachine code) W) (start _, [])).map fun s => decide (g s.2.1 ∧ found (codeMachine code) W s.2 s.1)).run (lazy (MM.univ Y)) []).Pr (·.1)
/-- Stored shares are streams from the secret of the party and their name, the reply to round 1 reports, and b starts a batch. -/
def keeper (b : Stmt) : Entry → Lang.Proc := toy fun e => if e = .keygen then fromSecret else if e = .first then report else b
/-- The end of the first string that a call reveals. -/
def gleaned : Ans → Bytes
  | .seen l => let x := (l.filterMap fun | .reveal x => some x | _ => none).headD []; x.drop (x.length - 25280)
  | _ => []
/-- The places of s_1 modulo q and modulo P. -/
def part (modq : Bool) (s : Bytes) : Bytes := if modq then (s.drop 13248).take 3840 else s.take 5760
/-- p writes a share under the name y and a newer one under another name, party j of its committee reports y and pk, a process is cloned, and the
start of a batch on y at p gives the guess. -/
def spyRest (modq : Bool) (p : Id) (j : Nat) (y pk : Octets) : Prog (Cmd XQ) Ans Guess :=
  .ask (.start p .keygen 0 0 0 y [0]) fun _ => .ask (.start p .keygen 0 0 0 [] [1]) fun _ => .ask (.start (p.1, j) .keygen 0 1953 0 y [2]) fun _ =>
    .ask (.call 2 .first y (5 :: pk)) fun _ => .ask (.copy 0 true) fun _ => .ask (.start p .batch 0 0 0 y [3]) fun a =>
      .ret (p, 1, octets (part modq (gleaned a)))
def spy (W : Num → Com) (modq : Bool) (p : Id) (j : Nat) (y pk : Octets) := keys p.1 (spyRest modq p j y pk) (List.range (W p.1).N)

variable {W : Num → Com} {p : Id} {j : Nat} {y pk : Octets} {g : World Store → Prop} {modq : Bool}
attribute [local irreducible] stream in
/-- The play ends with the flag down, no session broken, the share s at place 1 under a reported name, and the guess from the marks of b. -/
theorem spy_ends (hW : ∀ d, (W d).Fit) (hp : Honest W p) (hj : Honest W (p.1, j)) (ne : j ≠ p.2) (hy : y.length = 64) (hk : pk.length = 1952)
    {b : Stmt} {v : Bytes → Bytes} (h : ∀ O a c d x z, marks O ⟨head, b, .lit 0⟩ [a, [], c, d, x, z] = [.reveal (v x), .reply [] []]) (O : Oracle)
    {w : World Store} (n : New w) (k0 : Keyed W p.1 w) : let s := stream O .shake256 (w.secret p ++ y.nat) 25280; let x := v (w.secret p ++ s)
    ∃ u, Gives O ((spyRest modq p j y pk).via (stepL (codeMachine (keeper b)) W) (w, [])) ((p, 1, octets (part modq (x.drop (x.length - 25280)))), u) ∧
      u.1.flag = false ∧ ¬ u.1.NoGood W ∧ ∃ z, (u.1.files.filter (·.1 = p))[1]? = some z ∧ z.2.2 = s ∧
        ∃ r ∈ u.2, r.P.who.1 = p.1 ∧ r.P.who ≠ p ∧ r.Reports (codeMachine (keeper b)) (nameIn z) pk.nat := by
  intro s x
  obtain ⟨f1, f2, f3⟩ := n
  have hs : ∀ x, stream O .shake256 x 25280 ≠ [] := fun x z => absurd (congrArg List.length z) (by rw [length_stream]; decide)
  let f : Entry → Stmt := fun e => if e = .keygen then fromSecret else if e = .first then report else b
  obtain ⟨t1, w1, m1, g1, k1, a1, s1, b1, c1⟩ := start_gives (O := O) (f := f) hp k0 f1 0 y [0] (hs _) fun _ _ _ => marks_secret
  obtain ⟨t2, w2, m2, g2, k2, a2, s2, b2, c2⟩ := start_gives (O := O) (f := f) hp k1 a1 0 [] [1] (hs _) fun _ _ _ => marks_secret
  obtain ⟨t3, w3, m3, g3, k3, a3, s3, b3, c3⟩ := start_gives (O := O) (f := f) hj k2 a2 1953 y [2] (hs _) fun _ _ _ => marks_secret
  rw [b2, b1, f2] at b3; rw [c2, c1, f3] at c3; rw [s2, s1] at s3
  have ly : y.nat.length = 64 := by rw [Octets.nat, List.length_map, hy]
  have lk : pk.nat.length = 1952 := by rw [Octets.nat, List.length_map, hk]
  have ty : y.nat.take 6637 = y.nat := List.take_of_length_le (by omega)
  have t64 : y.nat.take 64 = y.nat := List.take_of_length_le (by omega)
  have ny : y.nat ≠ [] := fun z => by rw [z] at ly; cases ly
  have np : (p.1, j) ≠ p := fun z => ne (congrArg Prod.snd z)
  rw [ty, show (Octets.nat []).take _ = [] from List.take_nil] at c3
  have bl : (List.replicate 1953 0).length = 1953 ∧ (List.replicate 1953 0).take 1953 ≠ 5 :: pk.nat := ⟨List.length_replicate, by
    rw [List.take_replicate]; exact fun z => absurd (List.cons.inj (List.replicate_succ.symm.trans z)).1 (by decide)⟩
  generalize List.replicate 1953 0 = u at b3 bl
  generalize eP : Proc.mk (p.1, j) _ [] [] (u, ([] : Bytes)) = P at b3
  have p2 : w3.procs[2]? = some P := by rw [b3]; rfl
  obtain ⟨t4, z4, r4, g4⟩ := run_marks (O := O) (code := toy f) (w := w3) (P := P) (k := ⟨.first, 0, y.nat, Octets.nat (5 :: pk), []⟩) (priv := [])
    (put := fun s a => w3.procs.set 2 { P with calls := P.calls ++ [⟨.first, 0, y.nat, Octets.nat (5 :: pk), []⟩]
                                               said := if a then P.calls ++ [⟨.first, 0, y.nat, Octets.nat (5 :: pk), []⟩] else P.said, store := s })
    (marks_report (by subst eP; simp [Octets.nat, hk, bl.1])) (by simp) (by simp [orderly]) a3
  generalize e4 : World.mk w3.ek w3.secret _ _ z4 false = w4 at g4
  have g4 : Gives O (step (codeMachine (toy f)) W w3 (.call 2 .first y (5 :: pk))) (.seen t4, w4) := by
    have cc : ∀ a, Call.Counts ⟨.first, 0, y.nat, Octets.nat (5 :: pk), []⟩ a := fun _ => nofun
    simp only [step, p2, cc, if_true]; rw [if_pos (by simp)]; exact g4
  generalize e5 : ({ w4 with procs := w4.procs ++ w4.procs[0]?.toList.filter fun P => decide (P.task.e = .keygen) == true } : World Store) = w5
  have g5 : Gives O (step (codeMachine (toy f)) W w4 (.copy 0 true)) (.seen [], w5) := e5 ▸ rfl
  have c5 : w5.files = w3.files := by subst e5 e4; simp [replies]
  have a5 : w5.flag = false := by subst e5 e4; rfl
  have s5 : w5.secret = w.secret := by subst e5 e4; exact s3
  obtain ⟨ek, e6⟩ : ∃ ek, w5.ek p = some ek := by subst e5 e4; exact k3.2 p.2 hp.1
  have b5 : (∀ Q ∈ w5.procs, Q.said <+: Q.calls ∧ Q.task.coins ≠ [3]) ∧ ∀ Q ∈ w5.procs, ∀ Q' ∈ w5.procs, Q.task.coins = Q'.task.coins → Q.calls = Q'.calls := by
    subst e5 e4 eP; simp [b3, Octets.nat, replies]
    split <;> simp
  have i5 : w5.input W p .batch 0 y.nat = some (y.nat, s) := by simp [World.input, c5, c3, t64, np, ny, s]
  obtain ⟨t6, z6, r6, g6⟩ := run_marks (O := O) (code := toy f) (w := w5) (P := ⟨p, ⟨.batch, 0, y.nat, ek ++ y.nat, [3]⟩, [], [], ([], [])⟩)
    (k := ⟨.batch, 0, y.nat, ek ++ y.nat, [3]⟩) (priv := w.secret p ++ s)
    (put := fun s _ => w5.procs ++ [⟨p, ⟨.batch, 0, y.nat, ek ++ y.nat, [3]⟩, [], [], s⟩]) (h O _ _ _ _ _) (by simp) (by simp [orderly]) a5
  generalize e7 : World.mk w5.ek w5.secret _ _ z6 false = w6 at g6
  have g6 : Gives O (step (codeMachine (toy f)) W w5 (.start p .batch 0 0 0 y [3])) (.seen t6, w6) := by
    simp only [step, e6, i5, if_pos hp, s5]; exact g6
  have gl : gleaned (.seen t6) = x.drop (x.length - 25280) := by
    rw [gleaned, ← pick_bare _ (fun v h => by cases v <;> first | rfl | cases h), r6]; rfl
  refine ⟨(w6, [⟨P, t4, w4.files.take (w4.files.length - w3.files.length)⟩]), ?_, by subst e7; rfl, unbroken hW ?_ ?_, (p, y.nat, s), ?_, rfl,
    _, List.mem_singleton_self _, by subst eP; rfl, by subst eP; exact np, ?_, ?_, ?_⟩
  · rw [← gl]
    refine (g1.map _).bind ((g2.map _).bind ((g3.map _).bind ((g4.map _).bind ((g5.map _).bind ((g6.map _).bind ?_)))))
    simp only [p2]; rfl
  · subst e7; exact fun Q m => (List.mem_append.1 m).elim (fun m => (b5.1 Q m).1) fun m => List.mem_singleton.1 m ▸ List.prefix_refl _
  · subst e7
    intro Q m Q' m' e
    rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
    · exact b5.2 Q m Q' m' e
    · rw [List.mem_singleton.1 m'] at e; exact absurd e (b5.1 Q m).2
    · rw [List.mem_singleton.1 m] at e; exact absurd e.symm (b5.1 Q' m').2
    · rw [List.mem_singleton.1 m, List.mem_singleton.1 m']
  · subst e7; simp [replies, c5, c3, np, s]
  · subst eP; exact bl.2
  · show replies t4 = [(y.nat.take 64, [])]
    rw [replies_bare, r4, t64]; rfl
  · show ((stored t4).getD []).take 1953 = _
    rw [stored_bare, r4]; exact List.take_of_length_le (l := 5 :: pk.nat) (by rw [List.length_cons, lk])
/-- **A revealed share loses**, modulo P and modulo q: found has chance 1, also with the flag down (g). The share is not the newest one of its
party, and another party has reported its name. -/
theorem spill_loses (hW : ∀ d, (W d).Fit) (hp : Honest W p) (hj : Honest W (p.1, j)) (ne : j ≠ p.2) (hy : y.length = 64) (hk : pk.length = 1952)
    (hg : ∀ w, w.flag = false → g w) : foundWith g (keeper spill) W (spy W modq p j y pk) = 1 :=
  keys_chance (v := true) (ι := (·, [])) (fun _ _ => rfl) (fun _ _ _ => rfl) fun O w n k => by
    obtain ⟨u, a, f, b, z, c, d, r, m, e, -, t⟩ := spy_ends (modq := modq) hW hp hj ne hy hk (v := id) (fun _ _ _ _ _ _ => marks_spill) O n k
    refine a.bind (decide_eq_true ⟨hg _ f, .inr ⟨b, z, c, ⟨r, m, e, _, t⟩, ?_⟩⟩).symm
    have l := length_stream O .shake256 (w.secret p ++ y.nat) 25280
    have o := stream_lt O .shake256 (w.secret p ++ y.nat) 25280
    dsimp only [id]
    rw [d, List.length_append, l, Nat.add_sub_cancel, List.drop_left, octets_nat]
    · cases modq
      · exact .inl (if_neg Bool.false_ne_true)
      · exact .inr (if_pos rfl)
    · unfold part; split
      rotate_left
      · exact fun x m => o x (List.mem_of_mem_take m)
      · exact fun x m => o x (List.mem_of_mem_drop (List.mem_of_mem_take m))
/-- **Without the flaw the same play has chance 0**: its guess is then shorter than a share. -/
theorem silence_holds (hW : ∀ d, (W d).Fit) (hp : Honest W p) (hj : Honest W (p.1, j)) (ne : j ≠ p.2) (hy : y.length = 64) (hk : pk.length = 1952) :
    foundWith (fun _ => True) (keeper (says 0)) W (spy W modq p j y pk) = 0 :=
  keys_chance (v := false) (ι := (·, [])) (fun _ _ => rfl) (fun _ _ _ => rfl) fun O w n k => by
    obtain ⟨u, a, f, -, z, c, d, -⟩ := spy_ends (modq := modq) hW hp hj ne hy hk (v := fun _ => [0]) (fun _ _ _ _ _ _ => marks_says 0) O n k
    refine a.bind (@decide_eq_false _ (_) fun h => h.2.elim (by simp [f]) fun ⟨_, z', c', _, e⟩ => ?_).symm
    obtain rfl : z = z' := Option.some.inj (c.symm.trans c')
    have l := length_stream O .shake256 (w.secret p ++ y.nat) 25280
    rcases e with e | e <;> replace e := congrArg List.length e <;> rw [d] at e <;>
      simp only [List.length_take, List.length_drop, l] at e <;> cases modq <;> cases e
/-- In a string of values modulo P and then modulo q, the two places are the first 1280 values modulo P and all values modulo q. -/
theorem part_holds (a : Nat → Fields.FP) (b : Nat → Fields.Fq) {s : Bytes} (h : s.take 17088 = encP (E2E.tab 2944 a) ++ encQ (E2E.tab 1280 b)) :
    part false s = encP (E2E.tab 1280 a) ∧ part true s = encQ (E2E.tab 1280 b) := by
  have cut : ∀ n (l : List Fields.FP), 2 * n ≤ l.length → (encP l).take (9 * n) = encP (l.take (2 * n)) := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact fun
      | x :: y :: l, h => by
        rw [encP, show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, List.take_succ_cons, List.take_succ_cons, encP, List.take_append, length_le,
          List.take_of_length_le (by rw [length_le]; omega), show 9 * (n + 1) - 9 = 9 * n by omega, ih l (by simp at h; omega)]
      | [], h | [_], h => by simp at h; try omega
  have l1 : (encP (E2E.tab 2944 a)).length = 13248 := by rw [length_encP, E2E.tab, List.length_map, List.length_range]; rfl
  have l2 : (encQ (E2E.tab 1280 b)).length = 3840 := by rw [length_encQ, E2E.tab, List.length_map, List.length_range]
  constructor
  · show s.take 5760 = _
    rw [show s.take 5760 = (s.take 17088).take 5760 by rw [List.take_take]; rfl, h, List.take_append_of_le_length (by omega),
      cut 640 _ (by rw [E2E.tab, List.length_map, List.length_range]; decide), E2E.tab, E2E.tab, ← List.map_take, List.take_range]
    rfl
  · show (s.drop 13248).take 3840 = _
    rw [List.take_drop, h, List.drop_left' l1]
/-- **A guess of these values is found**, where the stored share has the form in Shared: values a modulo P, then values b modulo q. -/
theorem layout_found {Q σ : Type} {m : Machine Q σ} {s : World σ × List (Past σ)} {o : Guess} {z a b} (u : ¬ s.1.NoGood W)
    (h : (s.1.files.filter (·.1 = o.1))[o.2.1]? = some z) (r : ∃ x ∈ s.2, x.P.who.1 = o.1.1 ∧ ∃ pk, x.Reports m (nameIn z) pk)
    (e : shareIn z = encP (E2E.tab 2944 a) ++ encQ (E2E.tab 1280 b)) (k : o.2.2.nat = encP (E2E.tab 1280 a) ∨ o.2.2.nat = encQ (E2E.tab 1280 b)) :
    found m W s o :=
  .inr ⟨u, z, h, r, k.imp (·.trans (part_holds a b e).1.symm) (·.trans (part_holds a b e).2.symm)⟩
/-- A set flag counts as found. -/
theorem flag_found {Q σ : Type} {m : Machine Q σ} {s : World σ × List (Past σ)} (f : s.1.flag = true) (o : Guess) : found m W s o := .inl f
theorem spy_budget : let A := spy W modq p j y pk; let N := (W p.1).N
    A.Budget Cmd.isXof 0 ∧ A.Budget Cmd.isCall (2 * N + 6) ∧ A.Budget Cmd.isMake N ∧ A.Budget Cmd.isKeyRun 3 ∧ A.Budget Cmd.isKeygen 4 := by
  have k := fun (f : Cmd XQ → Nat) a b n h1 h2 h => keys_budget (c := f) (d := p.1) (a := a) (b := b) (n := n) (k := spyRest modq p j y pk) h1 h2 h (List.range (W p.1).N)
  simp only [List.length_range] at k
  refine ⟨(k _ 0 0 0 ?_ ?_ ?_).mono (by omega), (k _ 1 1 6 ?_ ?_ ?_).mono (by omega), (k _ 1 0 0 ?_ ?_ ?_).mono (by omega),
    (k _ 0 0 3 ?_ ?_ ?_).mono (by omega), (k _ 0 0 4 ?_ ?_ ?_).mono (by omega)⟩ <;>
    simp [spyRest, Prog.Budget, Cmd.isXof, Cmd.isCall, Cmd.isMake, Cmd.isKeyRun, Cmd.isKeygen]
/-- **The statement covers these plays**, at all counts from theirs up to the caps; so it fails for the program above wherever its bound is below 1. -/
theorem hidden_covers {code red} (h : Hidden code red) (hW : ∀ d, (W d).Fit) {γ : Rat} (hγ : Spread γ) {q n k r g : Nat} (hq : q ≤ 2 ^ 252)
    (hn : 2 * (W p.1).N + 6 ≤ n ∧ n ≤ 2 ^ 59) (hk : (W p.1).N ≤ k) (hr : 3 ≤ r) (hg : 4 ≤ g) :
    let A := spy W modq p j y pk; let all := q + 2 ^ 33 * (n + 1); let B := red W A n k r g
    foundWith (fun _ => True) code W A ≤
      21 / 20 * (g * (153 / 100 * (E2E.advMLWE B.dist + E2E.succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + (g * tieLoss all + n / 2 ^ 384) +
        advKem k r B.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := spy_budget (W := W) (modq := modq) (p := p) (j := j) (y := y) (pk := pk)
  simp only [foundWith, true_and]
  exact h W _ q n k r g γ hW hγ hq hn.2 (b1.mono (Nat.zero_le _)) (b2.mono hn.1) (b3.mono hk) (b4.mono hr) (b5.mono hg)
/-- At 17 of 25 with eight corrupt parties. -/
theorem spy_large (modq : Bool) : let W : Num → Com := fun _ => ⟨17, 8, 25, 17, List.range 8⟩
    foundWith (·.flag = false) (keeper spill) W (spy W modq (0, 8) 24 (.replicate 64 1) (.replicate 1952 1)) = 1 :=
  spill_loses (fun _ => by unfold Com.Fit; decide) (by unfold Honest; decide) (by unfold Honest; decide) (by decide) List.length_replicate
    List.length_replicate fun _ => id
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.spill_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.spill_loses
/-- info: 'Threshold.Moulin.Toy.silence_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.silence_holds
/-- info: 'Threshold.Moulin.Toy.layout_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.layout_found
/-- info: 'Threshold.Moulin.Toy.spy_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.spy_budget
/-- info: 'Threshold.Moulin.Toy.hidden_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.hidden_covers
/-- info: 'Threshold.Moulin.Toy.spy_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.spy_large
/-- info: 'Threshold.Moulin.Toy.flag_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.flag_found
