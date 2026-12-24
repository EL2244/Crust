import Moulin.Toy
import Moulin.Heard
/-! Controls: programs that answer a show, reveal in it, or keep unequal pair keys lose the game on disputes with chance 1 and with no fault,
and the program without these flaws does not lose the same play. No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Skel.Dist Lang Orc Classical
open E2E (Y)

/-- The chance of exposed and of g on the last world. -/
noncomputable def heardWith (g : World Store → Prop) (code : Entry → Lang.Proc) (W : Num → Com) (A : Prog (Cmd XQ) Ans Plea) : Rat :=
  (((A.via (step (codeMachine code) W) (start _)).bind fun s => (step (codeMachine code) W s.2 (.hear s.1.1 s.1.2.1)).map fun t =>
    decide (g t.2 ∧ exposed W t.2 s.1 t.1)).run (lazy (MM.univ Y)) []).Pr (·.1)
/-- Key generation kg and the entry hr for disputes. -/
def judged (kg hr : Stmt) : Entry → Lang.Proc := toy fun e => if e = .hear then hr else kg
/-- p and party j of its committee start key generations on the coins c and c', the first is cloned, and p is called on inp. -/
def plead (W : Num → Com) (p : Id) (j : Nat) (inp c c' : Octets) : Prog (Cmd XQ) Ans Plea :=
  keys p.1 (.ask (.start p .keygen 0 0 0 inp c) fun _ => .ask (.start (p.1, j) .keygen 0 0 0 inp c') fun _ =>
    .ask (.copy 0 true) fun _ => .ret (p, inp, j)) (List.range (W p.1).N)

variable {W : Num → Com} {p : Id} {j : Nat} {inp c c' : Octets} {g : World Store → Prop}
theorem plead_chance (hW : ∀ d, (W d).Fit) (hp : Honest W p) (hj : Honest W (p.1, j)) (ne : j ≠ p.2) {kg hr : Stmt} {s s' : Bytes} {l : Events}
    (hs : s ≠ [] ∧ s' ≠ []) (k : ∀ O a b d x, marks O ⟨head, kg, .lit 0⟩ [a, b, inp.nat, d, x, c.nat] = [.reply inp.nat s])
    (k' : ∀ O a b d x, marks O ⟨head, kg, .lit 0⟩ [a, b, inp.nat, d, x, c'.nat] = [.reply inp.nat s'])
    (h : ∀ O d, marks O ⟨head, hr, .lit 0⟩ [[], [], inp.nat, d, s, []] = l) (h1 : Ev.fault ∉ l) (h2 : orderly l) (hg : ∀ w, w.flag = false → g w) :
    heardWith g (judged kg hr) W (plead W p j inp c c') = ind (decide ((inp.nat[65]? = some 3 ∧ Honest W (p.1, inp.nat.getD 131 0) ∧
      ((∃ x ∈ replies l, x.1 ≠ []) ∨ ∃ x, .reveal x ∈ l ∧ x ≠ [0])) ∨ keyTo s j ≠ keyTo s' p.2)) := by
  refine keys_chance (ι := id) (fun _ _ => map_same _) (fun _ _ _ => map_same _) fun O w ⟨f1, f2, f3⟩ k0 => ?_
  obtain ⟨t1, w1, m1, g1, k1, a1, -, b1, c1⟩ := start_gives (O := O) (f := fun e => if e = .hear then hr else kg) hp k0 f1 0 inp c hs.1 fun a b d => k O a b d _
  obtain ⟨t2, w2, m2, g2, -, f, -, b2, c2⟩ := start_gives (O := O) (f := fun e => if e = .hear then hr else kg) hj k1 a1 0 inp c' hs.2 fun a b d => k' O a b d _
  generalize e3 : ({ w2 with procs := w2.procs ++ w2.procs[0]?.toList.filter fun P => decide (P.task.e = .keygen) == true } : World Store) = w3
  have g0 : Gives O (step (codeMachine (judged kg hr)) W w2 (.copy 0 true)) (.seen [], w3) := e3 ▸ rfl
  have f : w3.flag = false := by subst e3; exact f
  have c2 : w3.files = _ := (show w3.files = w2.files by subst e3; rfl).trans c2
  have b3 : ∀ P ∈ w3.procs, P.said = [] ∧ P.calls = [] := by subst e3; simp [b2, b1, f2]
  clear e3
  have np : (p.1, j) ≠ p := fun z => ne (congrArg Prod.snd z)
  have tk : (inp.nat.take 6637).take 64 = inp.nat.take 64 := by rw [List.take_take]; rfl
  have i1 : ∀ b, World.input W { w3 with flag := b } p .batch 0 inp.nat = some (inp.nat.take 6637, s) := fun _ => by
    simp [World.input, c2, c1, f3, tk, np]
  have i2 : ∀ b, World.input W { w3 with flag := b } (p.1, j) .batch 0 inp.nat = some (inp.nat.take 6637, s') := fun _ => by
    simp [World.input, c2, c1, f3, tk]
  have u : ¬ World.NoGood W { w3 with flag := false } := unbroken hW (fun P m => by rw [(b3 P m).1]; exact List.nil_prefix) fun P m P' m' _ => (b3 P m).2.trans (b3 P' m').2.symm
  refine Gives.bind (x := ((p, inp, j), w3)) (g1.bind (g2.bind (g0.bind rfl))) ?_
  have g3 := events_gives O (judged kg hr .hear) [[], [], inp.nat, inp.nat.take 6637, s, []]
  have e5 : noLeak (trace O (judged kg hr .hear) [[], [], inp.nat, inp.nat.take 6637, s, []]) = l := h O _
  generalize trace O _ _ = t at g3 e5
  have g4 : Gives O (step (codeMachine (judged kg hr)) W w3 (.hear p inp)) (.seen (t.map (see (codeMachine (judged kg hr)))), { w3 with flag := false }) := by
    simp only [step, show w3.input W p .batch 0 inp.nat = _ from i1 w3.flag]
    rw [← flag_down e5 h1 h2, ← f]
    exact g3.map _
  refine g4.bind (decide_eq_decide.2 ?_)
  have r1 : (∃ x ∈ replies (t.map (see (codeMachine (judged kg hr)))), x.1 ≠ []) ↔ ∃ x ∈ replies l, x.1 ≠ [] := by
    rw [← e5, replies_noLeak]
    simp only [replies, List.filterMap_map, List.mem_filterMap, Function.comp]
    exact ⟨fun ⟨_, ⟨v, m, z⟩, n⟩ => by cases v <;> cases z; exact ⟨_, ⟨_, m, rfl⟩, n⟩, fun ⟨_, ⟨v, m, z⟩, n⟩ => by cases v <;> cases z; exact ⟨_, ⟨_, m, rfl⟩, n⟩⟩
  have r2 : ∀ x, .reveal x ∈ t.map (see (codeMachine (judged kg hr))) ↔ .reveal x ∈ l := fun x => by
    rw [← e5, noLeak, List.mem_filter, List.mem_map]
    exact ⟨fun ⟨v, m, z⟩ => by cases v <;> cases z; exact ⟨m, rfl⟩, fun m => ⟨_, m.1, rfl⟩⟩
  simp only [exposed, i1, i2, u, hg { w3 with flag := false } rfl, Ans.seen.injEq, exists_eq_left', r1, r2]
  simp [ne]
theorem zeros_equal {i j : Nat} (hi : i < 128) (hj : j < 128) : keyTo (.replicate 25280 0) i = keyTo (.replicate 25280 0) j := by
  simp only [keyTo, List.drop_replicate, List.take_replicate]; congr 1; omega
theorem small (hW : ∀ d, (W d).Fit) {x : Id} (h : Honest W x) : x.2 < 128 := Nat.lt_of_lt_of_le h.1 (hW _).2.2.2.1
theorem zeros_ne : List.replicate 25280 0 ≠ [] := fun z => absurd (congrArg List.length z) (by rw [List.length_replicate]; decide)

/-- **A show that is answered loses**: on each input of kind 3 with an honest accuser, a public reply, a revealed byte other than 0 and a revealed
stored share each give exposed with chance 1, also with the flag down (g). -/
theorem show_loses (hW : ∀ d, (W d).Fit) (hp : Honest W p) (hj : Honest W (p.1, j)) (ne : j ≠ p.2) (k : inp.nat[65]? = some 3)
    (a : Honest W (p.1, inp.nat.getD 131 0)) (hg : ∀ w, w.flag = false → g w) {hr : Stmt} (h : hr = echo ∨ hr = spill ∨ ∃ v, v ≠ 0 ∧ hr = says v) :
    heardWith g (judged fromZeros hr) W (plead W p j inp c c') = 1 := by
  have n : inp.nat ≠ [] := fun z => by rw [z] at k; cases k
  rcases h with rfl | rfl | ⟨v, hv, rfl⟩
  · rw [plead_chance hW hp hj ne ⟨zeros_ne, zeros_ne⟩ (fun _ _ _ _ _ => marks_zeros) (fun _ _ _ _ _ => marks_zeros) (fun _ _ => marks_echo) (by simp)
      (by simp [orderly]) hg, decide_eq_true (.inl ⟨k, a, .inl ⟨(inp.nat, []), by simp [replies], n⟩⟩), ind_true]
  · rw [plead_chance hW hp hj ne ⟨zeros_ne, zeros_ne⟩ (fun _ _ _ _ _ => marks_zeros) (fun _ _ _ _ _ => marks_zeros) (fun _ _ => marks_spill) (by simp only [List.mem_cons]; nofun)
      List.mem_cons_self hg, decide_eq_true (.inl ⟨k, a, .inr ⟨_, List.mem_cons_self, fun z => absurd (congrArg List.length z) (by rw [List.length_replicate]; decide)⟩⟩), ind_true]
  · rw [plead_chance hW hp hj ne ⟨zeros_ne, zeros_ne⟩ (fun _ _ _ _ _ => marks_zeros) (fun _ _ _ _ _ => marks_zeros) (fun _ _ => marks_says v) (by simp)
      (by simp [orderly]) hg, decide_eq_true (.inl ⟨k, a, .inr ⟨_, List.mem_cons_self, by simpa using hv⟩⟩), ind_true]
/-- **Unequal pair keys lose**: where stored shares are the coins, a difference in any of the 64 bytes gives exposed, on each input. -/
theorem pair_loses (hW : ∀ d, (W d).Fit) (hp : Honest W p) (hj : Honest W (p.1, j)) (ne : j ≠ p.2) (hc : c.nat ≠ [] ∧ c'.nat ≠ [])
    (hg : ∀ w, w.flag = false → g w) (h : (c.nat.drop (17088 + 64 * j)).take 64 ≠ (c'.nat.drop (17088 + 64 * p.2)).take 64) :
    heardWith g (judged fromCoins (says 0)) W (plead W p j inp c c') = 1 := by
  rw [plead_chance hW hp hj ne hc (fun _ _ _ _ _ => marks_coins) (fun _ _ _ _ _ => marks_coins) (fun _ _ => marks_says 0) (by simp)
    (by simp [orderly]) hg, decide_eq_true (.inr h), ind_true]
/-- **Without the flaws the same play has chance 0.** -/
theorem refusal_holds (hW : ∀ d, (W d).Fit) (hp : Honest W p) (hj : Honest W (p.1, j)) (ne : j ≠ p.2) :
    heardWith (fun _ => True) (judged fromZeros (says 0)) W (plead W p j inp c c') = 0 := by
  rw [plead_chance hW hp hj ne ⟨zeros_ne, zeros_ne⟩ (fun _ _ _ _ _ => marks_zeros) (fun _ _ _ _ _ => marks_zeros) (fun _ _ => marks_says 0) (by simp)
    (by simp [orderly]) fun _ _ => trivial, decide_eq_false, ind_false]
  exact fun h => h.elim (fun z => by simpa [replies] using z.2.2) fun z => z (zeros_equal (small hW hj) (small hW hp))
/-- A set flag counts as exposed. -/
theorem flag_exposed {σ : Type} {w : World σ} (f : w.flag = true) (o : Plea) (a : Ans) : exposed W w o a := .inl f
theorem plead_budget : let A := plead W p j inp c c'; let N := (W p.1).N
    A.Budget Cmd.isXof 0 ∧ A.Budget Cmd.isCall (2 * N + 3) ∧ A.Budget Cmd.isMake N ∧ A.Budget Cmd.isKeyRun 2 ∧ A.Budget Cmd.isKeygen 3 := by
  have k := fun (f : Cmd XQ → Nat) a b n h1 h2 h => keys_budget (c := f) (d := p.1) (a := a) (b := b) (n := n) (k := .ask (.start p .keygen 0 0 0 inp c) fun _ =>
    .ask (.start (p.1, j) .keygen 0 0 0 inp c') fun _ => .ask (.copy 0 true) fun _ => .ret ((p, inp, j) : Plea)) h1 h2 h (List.range (W p.1).N)
  simp only [List.length_range] at k
  refine ⟨(k _ 0 0 0 ?_ ?_ ?_).mono (by omega), (k _ 1 1 3 ?_ ?_ ?_).mono (by omega), (k _ 1 0 0 ?_ ?_ ?_).mono (by omega),
    (k _ 0 0 2 ?_ ?_ ?_).mono (by omega), (k _ 0 0 3 ?_ ?_ ?_).mono (by omega)⟩ <;>
    simp [Prog.Budget, Cmd.isXof, Cmd.isCall, Cmd.isMake, Cmd.isKeyRun, Cmd.isKeygen]
/-- **The statement covers these plays**, at all counts from theirs up to the caps; so it fails for the programs above wherever its bound is below 1. -/
theorem heard_covers {code red} (h : Heard code red) (hW : ∀ d, (W d).Fit) {γ : Rat} (hγ : Spread γ) {q n k r g : Nat} (hq : q ≤ 2 ^ 252)
    (hn : 2 * (W p.1).N + 3 ≤ n ∧ n ≤ 2 ^ 59) (hk : (W p.1).N ≤ k) (hr : 2 ≤ r) (hg : 3 ≤ g) : let A := plead W p j inp c c'
    heardWith (fun _ => True) code W A ≤ 21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 3)) (n + 2) (k * r)) ∧
      Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := plead_budget (W := W) (p := p) (j := j) (inp := inp) (c := c) (c' := c')
  simp only [heardWith, true_and]
  exact h W _ q n k r g γ hW hγ hq hn.2 (b1.mono (Nat.zero_le _)) (b2.mono hn.1) (b3.mono hk) (b4.mono hr) (b5.mono hg)
/-- At 17 of 25 with eight corrupt parties. -/
theorem plead_large : let W : Num → Com := fun _ => ⟨17, 8, 25, 17, List.range 8⟩
    let A := plead W (0, 8) 24 (.replicate 65 0 ++ 3 :: .replicate 65 0 ++ [9]) (.replicate 25280 0) (.replicate 17663 0 ++ [1])
    heardWith (·.flag = false) (judged fromZeros echo) W A = 1 ∧ heardWith (·.flag = false) (judged fromCoins (says 0)) W A = 1 := by
  intro W A
  have hW : ∀ d, (W d).Fit := fun _ => by unfold Com.Fit; decide
  exact ⟨show_loses hW (by unfold Honest; decide) (by unfold Honest; decide) (by decide) (by decide +kernel) (by unfold Honest; decide +kernel)
    (fun _ => id) (.inl rfl), pair_loses hW (by unfold Honest; decide) (by unfold Honest; decide) (by decide) (by decide +kernel) (fun _ => id) (by decide +kernel)⟩
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.show_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.show_loses
/-- info: 'Threshold.Moulin.Toy.pair_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.pair_loses
/-- info: 'Threshold.Moulin.Toy.refusal_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.refusal_holds
/-- info: 'Threshold.Moulin.Toy.plead_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.plead_budget
/-- info: 'Threshold.Moulin.Toy.heard_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.heard_covers
/-- info: 'Threshold.Moulin.Toy.plead_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.plead_large
/-- info: 'Threshold.Moulin.Toy.flag_exposed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.flag_exposed
