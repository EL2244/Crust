import Frm.TestProg
import Frm.PreGameDef
import Frm.GameSecDef
import Frm.CmaDef
/-! Tests of the standard sources, the conditions on standard programs and the games with presignatures or a hidden bit. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Std

/-- The key goes to the parties named, and each of n records is drawn once and goes to members of its set. -/
theorem std_src : Says (stdSrc (.pure 5) Sum.inl (fun k => .pure (k + 10)) Sum.inr 2)
    [hon (3, 0) none, adv .pub (.inl (.inl 5)), adv (.give 3) (.inr true), adv (.give 4) (.inr true), hon (3, 0) (some (.inl 5, 5)), hon (5, 0) none,
     adv (.hand 1 3) (.inr false), hon (3, 2) none, adv (.new 2 [3]) (.inr false), adv (.new 1 [3, 4]) (.inr true), adv (.new 1 [5]) (.inr false),
     hon (3, 2) none, adv (.hand 1 5) (.inr false), adv (.hand 0 3) (.inr false), adv (.hand 1 3) (.inr true), hon (4, 2) none, hon (3, 1) none,
     adv (.new 0 [6]) (.inr true), adv (.hand 1 4) (.inr true), hon (3, 2) (some (.inr [3, 4], 15)), hon (4, 0) (some (.inl 5, 5)),
     hon (5, 2) none] := by
  steps [stdSrc]

/-- Presignature j has the public part k + j and the state k + j + 100. -/
def two' : Pre.Two Nat Nat Nat Nat (List Nat) Nat Nat :=
  ⟨.pure 5, (· + 1), fun k => .pure (k, k + 100), fun k p x m => .ask m fun y => .ret [k, p, x, m, y], (· + ·)⟩

theorem pre_src : Says (Pre.preSrc two' (fun W p => W.length + 10 * p) 2)
    [hon (3, 0) none, adv .pub (.pub 6), adv (.give 3) (.bit true), adv (.give 4) (.bit true), hon (3, 0) (some (6, 5)), hon (5, 0) none,
     adv (.hand 1 3) (.bit false), hon (3, 2) none, adv (.new 2 [3]) (.part none), adv (.new 1 [3, 4]) (.part (some 6)), adv (.new 1 [5]) (.part none),
     hon (3, 2) none, adv (.hand 1 5) (.bit false), adv (.hand 0 3) (.bit false), adv (.hand 1 3) (.bit true), hon (4, 2) none, hon (3, 1) none,
     adv (.new 0 [6]) (.part (some 5)), adv (.hand 1 4) (.bit true), hon (3, 2) (some (62, 106)), hon (4, 0) (some (6, 5)), hon (5, 2) none] := by
  steps [Pre.preSrc, two']

/-- Each name is drawn once and finished once, on an input that all honest members approved. -/
theorem pre_res : Says (Pre.preRes two' pol [7])
    [hon (.key 3) (.key none), adv .pub (.pub 6), adv (.give 3) .unit, adv (.give 4) .unit, hon (.key 3) (.key (some 6)), hon (.key 5) (.key none),
     adv (.pre 1) (.part 6), stops (.pre 1), stops (.fin 1 8), hon (.approve (3, 8, none)) .unit, stops (.fin 1 8),
     hon (.approve (4, 8, none)) .unit, adv .appr (.appr [(4, 8, none), (3, 8, none)]), stops (.fin 1 6), stops (.fin 2 8), adv (.pre 2) (.part 7),
     adv (.fin 1 8) (.out [5, 6, 106, 8, 7]), stops (.fin 1 8), adv (.fin 2 8) (.out [5, 7, 107, 8, 7]), stops (.fin 1 8), stops (.pre 1),
     hon (.hash 1) (.y 7), adv (.hash 1) (.y 7)] := by
  steps [Pre.preRes, two', pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

theorem pre_hash (G) : ((script [.inl (.approve (3, 8, none)), .inl (.approve (4, 8, none)), .inl (.hash 1), .inr (.hash 1), .inr (.hash 2),
      .inl (.hash 2), .inr (.pre 0), .inr (.fin 0 8), .inr (.hash 8)]).out (Pre.preRes two' pol [3, 4]).sys).E G =
    (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => (unif [3, 4]).E fun c =>
      G [.inl .unit, .inl .unit, .inl (.y a), .inr (.y a), .inr (.y b), .inl (.y b), .inr (.part 5), .inr (.out [5, 5, 105, 8, c]), .inr (.y c)] := by
  unfolds [Pre.preRes, two', pol, lazy, look, Pol.Signed, Pol.Gate, Approved]

/-- The answers that the game with presignatures gives, and the messages on which the adversary cannot win. -/
theorem preEuf_values :
    let B (m : Nat) (p : Nat) : Prog (Pre.GQ Nat Nat) (Pre.GA Nat (List Nat) Nat) (Nat × Nat × List (Pre.GA Nat (List Nat) Nat)) :=
      (script [.inr (.inr (1, 2)), .inr (.inl 1), .inr (.inl 1), .inr (.inl 2), .inr (.inr (1, 8)), .inr (.inr (1, 3)), .inr (.inr (2, 9)),
        .inr (.inr (1, 4)), .inl 8]).map (m, p, ·)
    let vf (p _ : Nat) (o : Nat × List (Pre.GA Nat (List Nat) Nat)) : Prog Nat Nat Bool := .ask 8 fun y => .ask 9 fun z =>
      .ret (p == 6 && o == (6, [.inr (.inr none), .inr (.inl (some 6)), .inr (.inl none), .inr (.inl (some 7)), .inr (.inr (some [5, 6, 106, 8, y])),
        .inr (.inr none), .inr (.inr (some [5, 7, 107, 9, z])), .inr (.inr none), .inl y]))
    ([1, 2, 3, 4, 8, 9].map fun m => Pre.preEuf two' vf [3, 4] (B m)) = [1, 1, 1, 1, 0, 0] := by
  unfolds [Pre.preEuf, Pre.oracles, two', lazy, look]
  decide +kernel

theorem traces : trace (prg true) 1 [] 8 (two 3 13) 2 [] = .ask 8 (fun y => .ret [3 + y, 13 + (3 + y) + 8 + 13]) ∧
    trace (prg true) 1 [] 8 (two 3 13) 1 [] = .ask 8 (fun y => .ret [3 + y]) ∧ trace (prg true) 1 [] 8 (two 3 13) 5 [1] = .ret [1, 35, 37] ∧
    det [(8, 7)] ((prg true).next 1 [] 8 []) = some (some fun v => v 0 + 7) ∧ det [(9, 7)] ((prg true).next 1 [] 8 []) = none ∧
    All (· < 2) (.ask () fun b : Bool => .ret b.toNat) ∧ ¬ All (· < 1) (.ask () fun b : Bool => .ret b.toNat) := by
  simp +decide [trace, prg, hbind, two, det, look, All]

/-- Slot a reads G a and opens record r once. -/
def one (once : Bool) (G : Nat → List Nat) (r : Nat → Nat) : Prg Nat Nat Nat Nat Nat Nat Nat Nat :=
  ⟨once, G, fun _ _ => none, fun a _ _ vs => .ret (if vs = [] then some (· (r a)) else none), 0⟩

/-- Each clause of the shape of a standard program refuses a program that the others admit. -/
theorem shapes : (Shape (one true (fun a => [0, a + 1]) (· + 1)) some 1 ∧ Shape (one false (fun _ => [0]) fun _ => 0) (fun _ => none) 1 ∧
      ¬ Shape (one true (fun a => [0, a + 1, 9]) (· + 1)) some 1 ∧ ¬ Shape (one false (fun a => [0, a + 1]) (· + 1)) some 1 ∧
      ¬ Shape (one true (fun _ => [0, 1]) fun _ => 1) (fun _ => some 0) 1 ∧ ¬ Shape (one true (fun a => [0, a + 1]) (· + 1)) some 0 ∧
      ¬ Shape (one true (fun a => [0, a + 1]) (· + 2)) some 1) ∧
    Pre.Shape (one true (fun a => [0, a + 1]) (· + 1)) 1 ∧ ¬ Pre.Shape (one true (fun a => [0, a + 1, 9]) (· + 1)) 1 ∧
      ¬ Pre.Shape (one false (fun a => [0, a + 1]) (· + 1)) 1 ∧ ¬ Pre.Shape (one true (fun a => [0, a + 1]) (· + 1)) 0 ∧
      ¬ Pre.Shape (one true (fun a => [0, a + 1]) (· + 2)) 1 := by
  have d : ∀ o G r a p m (vs : List Nat), 1 ≤ vs.length → (one o G r).next a p m vs = .ret none := fun o G r a p m vs h => by
    cases vs <;> simp_all [one]
  have r : ∀ o G r, (∀ a, r a ∈ G a) → ∀ a p m vs, All (fun o' => ∀ φ, o' = some φ → ∀ v v' : Nat → Nat,
      (∀ g ∈ (one o G r).G a, v g = v' g) → φ v = φ v') ((one o G r).next a p m vs) := fun o G r h a p m vs φ e v v' z => by
    split at e <;> cases e; exact z _ (h a)
  refine ⟨⟨⟨fun _ => rfl, by simp [one], d _ _ _, r _ _ _ (by simp)⟩, ⟨fun _ => rfl, by simp, d _ _ _, r _ _ _ (by simp)⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨rfl, fun _ => rfl, d _ _ _, r _ _ _ (by simp)⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases h.groups 0
  · cases (h.fresh 0 0 rfl).1
  · cases (h.fresh 0 0 rfl).2 1 rfl
  · cases h.depth 0 [] 0 [] (by decide)
  · exact absurd (h.reads 0 [] 0 [] _ rfl id (min 1) (by simp [one])) (by decide)
  · cases h.groups 0
  · cases h.once
  · cases h.depth 0 [] 0 [] (by decide)
  · exact absurd (h.reads 0 [] 0 [] _ rfl id (min 1) (by simp [one])) (by decide)

/-- The key is 5, and the output is the key plus c. With presignatures, the state is 6 and the output is the state plus a value from c. -/
def bit (c : Nat) : Alg Nat Nat Nat Nat Nat Nat := ⟨.pure 5, (· + 1), fun k _ => .ret (k + c)⟩
def bit' (c : List Nat) : Pre.Two Nat Nat Nat Nat Nat Nat Nat :=
  { gen := .pure 5, pub := (· + 1), pre := fun k => .pure (k, k + 1), fin := fun _ _ x _ => .coin (unif c) fun d => .ret (x + d) }
/-- The program opens record r plus the public data, the input and H of the input, and the simulator adds these to the output. -/
def plus (r : Nat → Nat) : Prg Nat Nat Nat Nat Nat Nat Nat Nat :=
  ⟨true, fun _ => [], fun _ _ => none, fun a p m _ => .ask m fun y => .ret (some fun v => v (r a) + (p.sum + m + y)), 0⟩
def minus (_ : Nat) (p : List Nat) (m o : Nat) : Prog Nat Nat (List Nat) := .ask m fun y => .ret [o + (p.sum + m + y)]

/-- The simulation conditions hold with the distance between opened and simulated values, and fail at a smaller error. -/
theorem simulation :
    let D (k : Nat) := unif [k, k + 1]
    (OutSim (plus fun _ => 0) (bit 0) D List.length (fun _ => none) 1 [7] minus 0 ∧
      ¬ OutSim (plus fun _ => 0) (bit 1) D List.length (fun _ => none) 1 [7] minus 1 ∧
      OutSim (plus (· + 1)) (bit 1) D List.length some 1 [7] minus (1 / 2) ∧ ¬ OutSim (plus (· + 1)) (bit 1) D List.length some 1 [7] minus (1 / 3)) ∧
    (Pre.FinSim (plus (· + 1)) (bit' [0, 1]) (fun _ p => p) 1 [7] minus (1 / 2) ∧
      ¬ Pre.FinSim (plus (· + 1)) (bit' [0, 1]) (fun _ p => p) 1 [7] minus (1 / 3)) ∧
    Mix (unif [5, 6]) (({ bit 0 with gen := unif [5, 6] }).res pol true [7]) (fun k => ((bit 0).at k).res pol true [7]) ∧
      ¬ Mix (unif [5, 6]) ((bit 0).res pol true [7]) fun k => ((bit 0).at k).res pol true [7] := by
  have s : ∀ {α : Type} (x : α), (Dist.pure x).Supp x := fun x => ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  have s' : ∀ {α : Type} {x y : α}, (Dist.pure x).Supp y → y = x := fun ⟨_, m, _⟩ => (Prod.mk.inj (List.mem_singleton.1 m)).1
  have t : ∀ l : List Nat, Test fun r : List Nat × Table Nat Nat => ind (r.1 == l) := fun l r => ⟨ind_nonneg _, ind_le_one _⟩
  have two' : ∀ (a b : Nat) (f : Nat → Rat), (unif [a, b]).E f = (f a + f b) / 2 := fun a b f => by
    simp only [E, unif, List.map, lsum, List.length]; grind
  refine ⟨⟨⟨fun k a m τ h _ g _ => ?_, nofun⟩, fun h => ?_, ⟨nofun, fun k a j W m τ h _ g hg => ?_⟩, fun h => ?_⟩,
    ⟨fun k z j W m τ h h' g hg => ?_, fun h => ?_⟩, fun α T g => ?_, fun h => ?_⟩
  · cases s' h; unfolds [trace, plus, minus, hbind, two, bit, HP.prog]
  · have := h.key 5 0 2 [] (s _) rfl _ (t [20]); revert this; unfolds [trace, plus, minus, hbind, two, bit, HP.prog, lazy, look, E_one]
  · cases s' h
    cases e : @look _ _ (fun _ _ => Classical.propDecidable _) τ m <;>
      unfolds [trace, plus, minus, hbind, two, bit, HP.prog, lazy, e, E_one, two'] <;> grind [Test]
  · have := h.slot 5 0 0 [] 2 [] (s _) rfl _ (t [20]); revert this
    unfolds [trace, plus, minus, hbind, two, bit, HP.prog, lazy, look, E_one, two']; decide +kernel
  · cases s' h; cases s' h'
    cases e : @look _ _ (fun _ _ => Classical.propDecidable _) τ m <;>
      unfolds [trace, plus, minus, hbind, two, bit', HP.prog, lazy, e, E_one, two'] <;> grind [Test]
  · have := h 5 _ 0 [] 2 [] (s _) (s _) _ (t [26]); revert this
    unfolds [trace, plus, minus, hbind, two, bit', HP.prog, lazy, look, E_one, two']; decide +kernel
  · simp only [Prog.out, E_map, E_bind, Alg.res, Alg.at, bit, E_pure]
  · have := h _ (.ask (.inr .pub) fun a => .ret (match a with | .inr (.pub p) => p == 6 | _ => false)) ind
    revert this; unfolds [Alg.res, Alg.at, bit]; decide +kernel

/-- The challenge on q is the key, the bit, q and H(q), and the input m voids it if m = q + H(q). -/
def sec : Sec Nat Nat Nat (List Nat) Nat Nat := ⟨fun k b q => .ask q fun y => .ret [k, b.toNat, q, y], fun q y m => m = q + y.getLastD 0⟩

theorem dec_true {p : Prop} {i : Decidable p} (h : p) : @decide p i = true := decide_eq_true h
theorem dec_false {p : Prop} {i : Decidable p} (h : ¬ p) : @decide p i = false := decide_eq_false h

/-- The first request fixes the challenge, and it is void once a bad input is accepted. -/
theorem challenger : Says ((sec.challenger pol true 5 true).on (alg.res pol true [7]))
    [adv (.inl .void) (.inl (.inr false)), hon (.approve (3, 8, none)) .unit, adv (.inl (.chal 1)) (.inl (.inl [5, 1, 1, 7])),
     adv (.inl (.chal 2)) (.inl (.inl [5, 1, 1, 7])), adv (.inl .void) (.inl (.inr false)), hon (.approve (3, 9, none)) .unit,
     hon (.approve (4, 9, none)) .unit, hon (.hash 1) (.y 7), adv (.inl .void) (.inl (.inr false)), hon (.approve (4, 8, none)) .unit,
     adv (.inl .void) (.inl (.inr true)), adv (.inr (.eval 8)) (.inr (.out (5, 8, 7))), adv (.inl (.chal 3)) (.inl (.inl [5, 1, 1, 7]))] := by
  steps [Sec.challenger, Sec.once, Sec.Void, dec_true, dec_false, and_assoc, keep, hashH, sec, Alg.res, alg, pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

/-- The challenge is formed with the H that honest callers and the adversary see. -/
theorem challenger_hash (G) : ((script [.inr (.inl (.chal 1)), .inl (.hash 1), .inr (.inr (.hash 1))]).out
      ((sec.challenger pol true 5 false).on (alg.res pol true [3, 4])).sys).E G =
    (unif [3, 4]).E fun a => G [.inr (.inl (.inl [5, 0, 1, a])), .inl (.y a), .inr (.inr (.y a))] := by
  unfolds [Sec.challenger, Sec.once, keep, hashH, sec, Alg.res, alg, lazy, look]

/-- A guess counts unless a bad input is accepted, or evaluated in the single-party game. -/
theorem sec_values :
    let T (m : Nat) : Guess Nat Nat Nat Nat Nat Nat (List Nat) (FA Nat Nat Nat) (FC Nat Nat Nat (Nat × Nat × Nat) Nat) :=
      .ask (.inr (.inl (.chal 1))) fun a => .ask (.inl (.approve (3, m, none))) fun _ =>
        .ret (match a with | .inr (.inl (.inl y)) => y == [5, 1, 1, 7] | _ => false)
    let B (m p : Nat) : Prog (Nat ⊕ Nat ⊕ Nat) (Nat ⊕ (Nat × Nat × Nat) ⊕ List Nat) Bool :=
      (script [.inr (.inl m), .inr (.inr 1), .inr (.inr 2), .inr (.inl 3), .inl 1]).map fun l =>
        p == 6 && l == [.inr (.inl (5, m, 7)), .inr (.inr [5, 1, 1, 7]), .inr (.inr [5, 1, 1, 7]), .inr (.inl (5, 3, 7)), .inl 7]
    let real (once : Bool) := sec.real pol once alg.gen fun k => (alg.at k).res pol once [7]
    real false (T 9) true = 1 ∧ real false (T 9) false = 0 ∧ real false (T 8) true = 0 ∧ real true (T 8) true = 1 ∧
      sec.single alg [7] (B 9) true = 1 ∧ sec.single alg [7] (B 9) false = 0 ∧ sec.single alg [7] (B 8) true = 0 := by
  unfolds [Sec.real, Sec.single, Sec.oracles, Guess.fair, Sec.challenger, Sec.once, Sec.Void, dec_true, dec_false, and_assoc, keep, hashH, sec, Alg.res, Alg.at, alg, pol, lazy,
    look, E_one, Pol.Signed, Pol.Gate, Approved]

/-- The costs count calls of H on either interface, and calls of the algorithm. -/
theorem costs :
    let l : List (Ev.TQ Nat Nat Nat) := [.inl (.hash 0), .inr (.hash 0), .inr (.eval 0), .inl (.key 0), .inr .pub]
    let l' : List (Pre.TQ Nat Nat Nat) := [.inl (.hash 0), .inr (.hash 0), .inr (.fin 0 0), .inr (.pre 0), .inl (.key 0)]
    let g : List (Pre.GQ Nat Nat) := [.inl 0, .inr (.inl 0), .inr (.inr (0, 0))]
    l.map Ev.tHash = [1, 1, 0, 0, 0] ∧ l.map Ev.tEval = [0, 0, 1, 0, 0] ∧ l'.map Pre.tH = [1, 1, 0, 0, 0] ∧ l'.map Pre.tF = [0, 0, 1, 0, 0] ∧
      g.map Pre.gH = [1, 0, 0] ∧ g.map Pre.gF = [0, 0, 1] := by
  decide

end Frm.Test
