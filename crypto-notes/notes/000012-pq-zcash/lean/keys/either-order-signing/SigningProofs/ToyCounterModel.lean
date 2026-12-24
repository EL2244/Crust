import SigningProofs.RuleStatements
import Mathlib.Algebra.Group.Int.Defs
/-! A collision-free toy instance (free terms; X = Y = Int, f = id, one challenge) and checkers that turn a run into a counter-model. -/
namespace EitherOrderSigning.Toy
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
@[reducible] def lin : Lin where
  X := Int; Y := Int; C := Unit; VK := Int; Hh := Int; Wc := Int
  f := .id _; cX _ := .id _; cY _ := .id _
  comm _ _ := rfl
  lift v := v; up h := 2 * h; rep w := w; top t := t / 2; low t := t % 2
  split t := by show 2 * (t / 2) = t - t % 2; omega
  V x := x.natAbs ≤ 1000; P x := x.natAbs ≤ 100; S s := s = 0; Gam x := x.natAbs ≤ 1101
  g3 _ x x' t s _ a b c := by
    simp only [decide_eq_true_eq] at a b; show (x - (x' - t % 2) - s).natAbs ≤ 1101; omega
def h (t : Nat) (l : List Term) : Term := .h t (.ofList l)
/-- kd reads pid and vk; r is the try number -/
@[reducible] def E : Env Term := { lin with
  o := symOps, Z := Term, I := Nat, Rp := Term, z0 := .num 0, enc := fun x => [.num x]
  kd := fun c _ v => h 200 [c, .num v], mu := fun k c n f => h 201 [k, c, .num n, f]
  sr := fun t c k b f n => h 202 [t, c, k, b, f, .num n], r := fun _ _ a => (a : Int), rnd := fun _ y => y
  slt := fun k x => (h 203 [k, .num x], h 204 [k, .num x]), sa := fun s a => h 205 [s, .num a]
  co := fun k b s => h 206 [k, b, s], rh := fun k m => h 207 [k, m]
  t := fun i => Int.ofNat (10 * i), K0 := fun i => .coin i 0, kap0 := .seed, uw := fun i => .coin i 1,
  core := fun i b c r m p => h 208 [.num i, b, c, .num r, m, p] }
theorem ofList_inj : ∀ {a b}, Term.ofList a = Term.ofList b → a = b
  | [], [], _ => rfl | [], _ :: _, e => nomatch e | _ :: _, [], e => nomatch e
  | _ :: _, _ :: _, e => by injection e with p q; rw [p, ofList_inj q]
theorem nc (D) : NC E.o.H (z E) D :=
  ⟨fun _ _ _ _ e => by injection e with p q; exact Prod.ext p (ofList_inj q), fun _ _ e => nomatch e⟩
theorem num : NumInj E.o := fun _ _ _ _ e => by injection e with e; omega
theorem enc : ∀ a b, E.enc a = E.enc b → a = b := fun _ _ e => by injection e with e; injection e
theorem nk (D : List (KC E)) : NK D := fun a _ b _ e => by
  cases a <;> cases b <;> simp_all [KC.Same, h, Term.ofList, Int.natCast_inj]
def G (l : List Rule) (M : Bool := false) : Cls Term := ⟨.adv 0, 2, 2, 2, 1, M, del l⟩
variable (l : List Rule) (x : Run E)
def clean : Bool := x.c E ≤ 9 && x.accts.all (·.th < 9) && x.hist.all fun y => y.hd.m != x.b.m || y.hd.As == x.b.As
theorem clean_ok {l x M} (D) (c : clean x = true) : x.Bind E ∧ x.Clean E (G l M) D := by
  simp only [clean, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at c
  exact ⟨fun y m e => (c.2 y m).resolve_left fun n => n e, num, enc, ⟨Nat.two_pos, Nat.two_pos⟩, ⟨by omega, fun a m => by have := c.1.2 a m; omega⟩, nc _, nk _⟩
def abs (v : E.X) : Nat := Int.natAbs v
def forged : Bool := (range (x.c E)).any fun j => (range 2).any fun n => x.shut.any fun i =>
  (x.hist.all fun y => y.i != i || !y.called E (G l) || y.mu E (G l) != (x.ev j).mu E (G l) n) &&
  E.f (x.cand E (G l) j n i) - E.cY () (E.t i) == E.rep ((x.ev j).r n).1 && abs (x.cand E (G l) j n i) ≤ 1101
theorem forged_ok {l x} (f : x.Forged E (G l)) : forged l x = true := by
  obtain ⟨j, a, n, b, i, c, d, _, _, e, g⟩ := f
  simp only [forged, any_eq_true, mem_range, Bool.and_eq_true, all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨j, a, n, b, i, c, ⟨fun y m => ?_, e⟩, by simpa [abs] using g trivial (0 : Int) rfl⟩
  by_cases p : y.i = i
  · cases q : y.called E (G l)
    · exact .inl (.inr rfl)
    · exact .inr (d y m p q)
  · exact .inl (.inl p)
instance (G a m lo hi) : Decidable (x.Met E G a m lo hi) := inferInstanceAs (Decidable (_ ≤ _))
def approved (j : Nat) (a : Acct Term) : Bool := ({ x with hist := [] } : Run E).Met E (G l) a x.b.m 0 0 ||
  x.hist.any fun y => y.lo ≤ j && j < y.lo + y.cells.length && x.Met E (G l) a x.b.m y.lo (y.lo + y.cells.length)
theorem approved_ok {l x j a} (f : x.Approved E (G l) j a) : approved l x j a = true := by
  obtain ⟨lo, hi, p, q, m⟩ := f
  simp only [approved, Bool.or_eq_true, any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases e : ∃ y ∈ x.hist, y.log E = (a.au E (G l), x.b.m, lo, hi)
  · obtain ⟨y, my, e⟩ := e
    simp only [Pz.log, Prod.mk.injEq] at e
    exact .inr ⟨y, my, by rw [e.2.2.2, e.2.2.1]; exact ⟨⟨p, q⟩, m⟩⟩
  · refine .inl (Nat.le_trans m (Nat.le_of_eq (congrArg length (filter_congr fun k _ => ?_))))
    congr 1
    simp only [Run.pressed, any_nil, any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    exact fun y my _ g => e ⟨y, my, g⟩
def holds (j : Nat) (p : Open Term) (a : Acct Term) (bl : Term) : Bool :=
  j < x.c E && !(x.ev j).other && x.b.As.getD j (z E) == p.word E && hs E (owC (a.au E (G l)) bl) ∈ p.os
def accept : Bool := (range (x.c E)).all fun j => S E (G l) x.ch (x.b.f E (G l) j) (x.b.g E (G l) j) (x.ev j)
theorem accept_ok {l x} (c : accept l x = true) : x.Accept E (G l) := fun j m => all_eq_true.1 c j (mem_range.2 m)
/-- a run, a cell, its opening, the robbed account -/
structure Theft where
  hist : List (Pz E)
  b : Head Term
  ev : List (Ev E)
  e0 : Ev E
  j : Nat
  p : Open Term
  a : Acct Term
def Theft.run (t : Theft) : Run E := ⟨t.hist, [(1 : Nat), (2 : Nat), (3 : Nat)], [t.a], t.b, fun j => t.ev.getD j t.e0, fun _ _ => some ()⟩
theorem holds_ok {l} {t : Theft} (c : holds l t.run t.j t.p t.a (.adv 1) = true) : t.run.Holds E (G l) t.j t.p t.a (.adv 1) := by
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at c
  exact ⟨c.1.1.1, c.1.1.2, .head _, c.1.2, c.2⟩
def Theft.wins (t : Theft) : Bool := clean t.run && accept l t.run && holds l t.run t.j t.p t.a (.adv 1) &&
  !forged l t.run && !approved l t.run t.j t.a
theorem not_auth {l} (t : Theft) (c : t.wins l = true) : ¬ Auth (del l) := fun A => by
  simp only [Theft.wins, Bool.and_eq_true, Bool.not_eq_true'] at c
  rcases A _ E (G l) t.run _ _ _ _ rfl (clean_ok (l := l) (M := false) [] c.1.1.1.1).1 (clean_ok _ c.1.1.1.1).2 (accept_ok c.1.1.1.2) (holds_ok c.1.1.2) with f | f
  · simp [forged_ok f] at c
  · simp [approved_ok f] at c
/-- row n of cell 0 opens key 1 on a (vk, n) at which it was not called -/
def Theft.moved (t : Theft) (n : Nat) : Bool := clean t.run && accept l t.run && !forged l t.run && 0 < t.run.c E && n < 2 &&
  ((t.run.ev 0).l.row n).ak E (G l) == ak E (G l) (1 : Nat) && t.hist.all fun y => y.vk E (G l) != (t.run.ev 0).vk n || y.n != n
theorem not_ids {l} (t : Theft) (n) (c : t.moved l n = true) : ¬ Ids (del l) := fun A => by
  simp only [Theft.moved, Bool.and_eq_true, Bool.not_eq_true', all_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := c
  rcases A _ E (G l) t.run rfl (clean_ok (l := l) (M := false) [] c1).1 (clean_ok _ c1).2 (accept_ok c2) with f | f
  · simp [forged_ok f] at c3
  · obtain ⟨y, m, _, _, a, b, _⟩ := f 0 c4 n c5 _ (.head _) c6
    exact (c7 y m).elim (· a) (· b)
instance (G y y') : Decidable (Point E G y y') := inferInstanceAs (Decidable (_ ∧ _))
theorem not_one {l} (y y' : Pz E) (c : (y.called E (G l) && y'.called E (G l) && !decide (Point E (G l) y y') &&
    (y.r E (G l) == y'.r E (G l) || y.mu E (G l) == y'.mu E (G l)) &&
    (y.i, y.bd, y.theta, y.vk E (G l), y.mu E (G l)) != (y'.i, y'.bd, y'.theta, y'.vk E (G l), y'.mu E (G l))) = true) :
    ¬ One (del l) := fun A => by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, decide_eq_false_iff_not, beq_iff_eq] at c
  obtain ⟨a, b, _, _, _, _, _, d, e, f⟩ := (A _ E (G l) y y' rfl (nk _) (fun e => by injection e) c.1.1.1.1 c.1.1.1.2
    (.inr c.1.2)).resolve_left c.1.1.2
  exact c.2 (by rw [a, b, d, e, (f (.inl rfl)).1])
theorem not_nonce {l} (y y' : Pz E) (c : (y.called E (G l) && y'.called E (G l) && y.rho E (G l) == y'.rho E (G l) &&
    (y.bd, y.mu E (G l)) != (y'.bd, y'.mu E (G l))) = true) : ¬ Nonce (del l) := fun A => by
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at c
  obtain ⟨_, a, _, _, b⟩ := A _ E (G l) y y' rfl (nk _) (fun e => by injection e) c.1.1.1 c.1.1.2 c.1.2
  exact c.2 (by rw [a, b])
end EitherOrderSigning.Toy
