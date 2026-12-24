import Base.ResThm
/-! Tests of the model of computation on small systems. The kernel evaluates the values, and the other proofs unfold the definitions. -/
namespace Comp.Tests
open Skel Skel.Prog
variable {Q A : Type}

/-- Make the calls in turn and return the answers. -/
def script : List Q → Prog Q A (List A)
  | [] => .ret []
  | q :: l => .ask q fun a => (script l).map (a :: ·)
/-- The answers of S to the calls, with their weights. -/
def answers (S : Sys Q A) (qs : List Q) : List (List A × Rat) := ((script qs).out S).atoms

/-- true with probability 1/3, false with probability 1/2, and nothing otherwise. -/
def part : Dist Bool := ⟨[(true, 1 / 3), (false, 1 / 2)], by decide +kernel, by decide +kernel⟩
def null : Dist Bool := ⟨[(true, 0)], by decide +kernel, by decide +kernel⟩

theorem dist_values : part.E (if · then 5 else 7) = 31 / 6 ∧ part.mass = 5 / 6 ∧ part.Pr id = 1 / 3 ∧ part.Pr not = 1 / 2 ∧
    (Dist.pure 4).atoms = [(4, 1)] ∧ (Dist.zero : Dist Nat).atoms = [] ∧ (Dist.unif [1, 2, 2]).atoms = [(1, 1 / 3), (2, 1 / 3), (2, 1 / 3)] ∧
    (part.bind fun b => if b then part else .pure b).atoms = [(true, 1 / 9), (false, 1 / 6), (false, 1 / 2)] ∧
    (part.map not).atoms = [(false, 1 / 3), (true, 1 / 2)] ∧
    (iid part 2).atoms = [([true, true], 1 / 9), ([true, false], 1 / 6), ([false, true], 1 / 6), ([false, false], 1 / 4)] ∧
    ((prodF (fun j => .unif [j, j + 5]) (fun _ => 9) [0, 2]).map fun e => [e 0, e 1, e 2]).atoms =
      [([0, 9, 2], 1 / 4), ([0, 9, 7], 1 / 4), ([5, 9, 2], 1 / 4), ([5, 9, 7], 1 / 4)] := by
  decide +kernel

theorem dist_relations : (part.Supp true ∧ ¬ null.Supp true ∧ ¬ (Dist.pure true).Supp false) ∧
    (null.Eqv .zero ∧ ¬ part.Eqv (part.map not) ∧ ¬ part.Eqv .zero ∧ ¬ Dist.zero.Eqv part) ∧
    (Test ind ∧ ¬ Test (fun b : Bool => if b then 3 / 2 else 0) ∧ ¬ Test fun b : Bool => if b then -1 / 2 else 1) ∧
    Close 0 part part ∧ Close 0 .zero part ∧ Close (1 / 2) part (.pure true) ∧ ¬ Close (1 / 3) part (.pure true) ∧
      Close (2 / 3) (.pure true) part ∧ ¬ Close (1 / 2) (.pure true) part := by
  have t : ∀ f : Bool → Bool, Test fun b => ind (f b) := fun f b => by
    show 0 ≤ ind (f b) ∧ ind (f b) ≤ 1
    generalize f b = c; revert c; decide +kernel
  refine ⟨⟨⟨1 / 3, by decide +kernel⟩, ?_, ?_⟩, ⟨fun f => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨t id, fun h => ?_, fun h => ?_⟩,
    fun g _ => ?_, fun g h => ?_, fun g h => ?_, fun h => ?_, fun g h => ?_, fun h => ?_⟩
  · rintro ⟨w, m, h⟩; cases List.mem_singleton.1 m; exact absurd h (by decide +kernel)
  · rintro ⟨w, m, h⟩; cases List.mem_singleton.1 m
  · simp only [Dist.E, null, Dist.zero, lsum]; grind
  · exact absurd (h ind) (by decide +kernel)
  · exact absurd (h ind) (by decide +kernel)
  · exact absurd (h ind) (by decide +kernel)
  · exact absurd (h true) (by decide +kernel)
  · exact absurd (h true) (by decide +kernel)
  · grind
  · have := h true; have := h false; simp only [Dist.E, part, Dist.zero, lsum]; grind
  · have := h true; have := h false; simp only [Dist.E, part, Dist.pure, lsum]; grind
  · exact absurd (h _ (t not)) (by decide +kernel)
  · have := h true; have := h false; simp only [Dist.E, part, Dist.pure, lsum]; grind
  · exact absurd (h _ (t id)) (by decide +kernel)

def add : Step Nat Nat Nat := fun s h => .pure (s, s + h)
/-- A counter that starts at 1 or 2. An honest call adds to it and returns the old value, and the adversary's call multiplies. -/
def count : Res Nat Nat Nat Nat := ⟨Nat, .unif [1, 2], add, fun s a => .pure (s + 100, s * a)⟩
/-- It answers honest calls, and stops at a call of the adversary with probability 1/2. -/
def shaky : Res Nat Nat Nat Nat := ⟨Nat, .pure 7, fun s h => .pure (s, h), fun s a => (part.bind fun b => if b then .zero else .pure ()).map fun _ => (s, a)⟩
/-- A protocol and a simulator that count their activations and call the resource twice. -/
def twice (t q : Nat) : Prog Nat Nat (Nat × Nat) := .ask q fun a => .ask (q + 1) fun b => .ret (1000 * t + 10 * a + b, t + 1)
def proto : Proto Nat Nat Nat Nat Nat Nat := ⟨Nat, 1, twice, fun t n => (call n).map fun b => (t + b, 2 * t)⟩
def simu : Simu Nat Nat Nat Nat := ⟨Nat, 3, twice⟩
def simu' : Simu Nat Nat Nat Nat := ⟨Nat, 5, fun t a => (call (a + t)).map fun c => (c + t, t + 1)⟩

theorem programs :
    answers ⟨_, .pure [], lazy [3, 4]⟩ [0, 1, 0] = [([3, 3, 3], 1 / 4), ([3, 4, 3], 1 / 4), ([4, 3, 4], 1 / 4), ([4, 4, 4], 1 / 4)] ∧
    look [(1, 5), (2, 6), (1, 7)] 1 = some 5 ∧ look [(1, 5), (2, 6)] 2 = some 6 ∧ look [(1, 5)] 3 = none ∧
    (((Prog.coin part fun b => .ask (if b then 1 else 2) .ret).bind fun a => .ask 0 fun b => .ret (a, b)).run add 4).atoms =
      [(((4, 5), 5), 1 / 3), (((4, 6), 6), 1 / 2)] ∧
    (((Prog.coin part fun b => .ask (if b then 1 else 2) fun a => .ask 0 fun b => .ret (a, b)).via twice 1).run add 0).atoms =
      [((((1001, 2033), 3), 4), 1 / 3), ((((1002, 2055), 3), 6), 1 / 2)] ∧
    (((call 1).bind fun _ => Prog.fail : Prog Nat Nat Nat).run add 0).atoms = [] := by
  decide +kernel

theorem resources :
    answers count.sys [.inl 3, .inr 2, .inl 0] = [([.inl 1, .inr 104, .inl 8], 1 / 2), ([.inl 2, .inr 105, .inl 10], 1 / 2)] ∧
    answers (proto.on count).sys [.inl 1, .inr (.inl 5), .inr (.inr 2), .inl 0] =
      [([.inl 1012, .inr (.inl 6), .inr (.inr 109), .inl 4198], 1 / 2), ([.inl 1023, .inr (.inl 7), .inr (.inr 110), .inl 4220], 1 / 2)] ∧
    answers (simu.on count).sys [.inr 2, .inl 1, .inr 1] =
      [([.inr 4112, .inl 6, .inr 5177], 1 / 2), ([.inr 4124, .inl 12, .inr 5243], 1 / 2)] ∧
    answers (count.par shaky).sys [.inl (.inl 3), .inl (.inr 4), .inr (.inr 5), .inr (.inl 2), .inl (.inr 0), .inl (.inl 0)] =
      [([.inl (.inl 1), .inl (.inr 7), .inr (.inr 4), .inr (.inl 104), .inl (.inr 5), .inl (.inl 8)], 1 / 4),
       ([.inl (.inl 2), .inl (.inr 7), .inr (.inr 4), .inr (.inl 105), .inl (.inr 5), .inl (.inl 10)], 1 / 4)] := by
  decide +kernel

/-- Moving a simulator, a protocol or a resource into the distinguisher, or composing simulators, leaves the answers as they are. -/
theorem simulators :
    let two : List (Nat ⊕ Nat) := [.inr 2, .inl 1, .inr 1, .inl 0]
    let four : List ((Nat ⊕ Nat) ⊕ Nat ⊕ Nat) := [.inr (.inl 2), .inr (.inr 3), .inl (.inl 1), .inl (.inr 4), .inr (.inr 5), .inr (.inl 3)]
    let three : List (Nat ⊕ Nat ⊕ Nat) := [.inl 1, .inr (.inl 5), .inr (.inr 2), .inr (.inr 3), .inl 0, .inr (.inl 1)]
    answers ((Simu.id _ _).on count).sys two = answers count.sys two ∧
    answers ((simu.comp simu').on count).sys two = answers (simu.on (simu'.on count)).sys two ∧
    answers ((simu.left _ _).on (count.par shaky)).sys four = answers ((simu.on count).par shaky).sys four ∧
    answers ((simu.right _ _).on (shaky.par count)).sys four = answers (shaky.par (simu.on count)).sys four ∧
    ((simu.absorb (script two)).out count.sys).atoms = answers (simu.on count).sys two ∧
    ((proto.absorb (script three)).out count.sys).atoms = answers (proto.on count).sys three ∧
    ((absorbRes shaky (script four)).out count.sys).atoms = answers (count.par shaky).sys four ∧
    ((absorbRes' shaky (script four)).out count.sys).atoms = answers (shaky.par count).sys four := by
  intro _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel +revert

/-- Realization fails if the ideal system stops more often, answers honest calls otherwise or has a simulator that answers otherwise. -/
theorem realizes_sides : ¬ Realizes (1 / 3) ⟨Nat, .pure 7, add, add⟩ (Simu.id _ _) shaky ∧
    ¬ Realizes (1 / 2) shaky (Simu.id _ _) count ∧ ¬ Realizes (1 / 3) shaky simu shaky ∧ Le 0 count count := by
  have t : ∀ {α : Type} (f : α → Bool), Test fun b => ind (f b) := fun f b => by
    show 0 ≤ ind (f b) ∧ ind (f b) ≤ 1
    generalize f b = c; revert c; decide +kernel
  refine ⟨fun h => absurd (h _ (script [.inr 0]) _ (t fun _ => true)) (by decide +kernel),
    fun h => absurd (h _ (script [.inl 0]) _ (t (· == [.inl 7]))) (by decide +kernel),
    fun h => absurd (h _ (script [.inr 0]) _ (t (· == [.inr 7]))) (by decide +kernel), fun _ _ _ _ => by grind⟩

theorem budgets :
    let T : Prog Nat Bool Unit := .ask 2 fun a => .coin part fun b => if a && b then .ask 3 fun _ => .ret () else .ret ()
    (Budget id T 5 ∧ ¬ Budget id T 4 ∧ ¬ Budget id T 1 ∧ Budget id (.coin null fun _ => T) 0) ∧
      simu.Cost (fun a => 2 * a + 1) id ∧ ¬ simu.Cost (fun a => 2 * a) id := by
  have s : part.Supp true := ⟨1 / 3, by decide +kernel⟩
  refine ⟨⟨⟨by decide, fun a b _ => ?_⟩, fun h => ?_, fun h => ?_, fun b h => ?_⟩, fun t a => ?_, fun h => ?_⟩
  · cases a <;> cases b <;> simp [Budget]
  · exact absurd (h.2 true true s).1 (by decide)
  · exact absurd h.1 (by decide)
  · obtain ⟨w, m, h⟩ := h; cases List.mem_singleton.1 m; exact absurd h (by decide +kernel)
  · simp only [simu, twice, Budget, id]; exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
  · exact absurd ((h (0 : Nat) 0).2 0).1 (by decide)

/-- A resource that stops once the adversary's calls add up to more than 3, and answers h with h + 1. -/
def capped : Res Nat Nat Nat Nat := ⟨Nat, .pure 0, fun s h => .pure (h + 1, s), fun s a => if s + a ≤ 3 then .pure (0, s + a) else .zero⟩

theorem liveness :
    let T : Prog Nat Nat Nat := .ask 2 fun a => .coin (.pure 1) fun b => .ret (a + b)
    (Tot (· = 2) (fun q a => a = q + 1) T (· = 4) ∧ ¬ Tot (· = 3) (fun q a => a = q + 1) T (· = 4) ∧ ¬ Tot (· = 2) (fun q a => a ≤ q + 1) T (· = 4) ∧
      ¬ Tot (Q := Nat) (X := Nat) (· = 2) (· = ·) (.coin part fun _ => .ret 0) fun _ => True) ∧
    (sides (· = ·) (· < ·) (.inl 1 : Nat ⊕ Nat) (.inl 1 : Nat ⊕ Nat) ∧ sides (· = ·) (· < ·) (.inr 1 : Nat ⊕ Nat) (.inr 2 : Nat ⊕ Nat) ∧
      ¬ sides (· = ·) (· < ·) (.inl 1 : Nat ⊕ Nat) (.inl 2 : Nat ⊕ Nat) ∧ ¬ sides (· = ·) (· < ·) (.inr 1 : Nat ⊕ Nat) (.inr 1 : Nat ⊕ Nat) ∧
      ¬ sides (· = ·) (· = ·) (.inl 1 : Nat ⊕ Nat) (.inr 1 : Nat ⊕ Nat)) ∧
    Live capped (fun _ => True) (fun h b => b = h + 1) (fun _ => True) id 3 ∧ ¬ Live capped (fun _ => True) (fun _ _ => True) (fun _ => True) id 4 ∧
      ¬ Live capped (fun _ => True) (fun _ _ => True) (· = 2) (· - 1) 2 ∧ ¬ Live capped (· = 0) (fun h b => b = h) (fun _ => False) id 0 ∧
      ¬ Live ⟨Bool, part, fun s (h : Nat) => .pure (h, s), fun s (a : Nat) => .pure (a, s)⟩ (fun _ => False) (fun _ _ => True) (fun _ => False) id 0 ∧
      ¬ Live ⟨Nat, .pure 0, fun s (h : Nat) => if s = 0 then .pure (h, 1) else .zero, add⟩ (fun _ => True) (fun _ _ => True) (fun _ => False) id 0 := by
  have s : ∀ {α : Type} (x : α), (Dist.pure x).Supp x := fun x => ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  have s' : ∀ {α : Type} {x y : α}, (Dist.pure x).Supp y → y = x := fun ⟨_, m, _⟩ => (Prod.mk.inj (List.mem_singleton.1 m)).1
  have m : ∀ {α : Type} (x : α), (Dist.pure x).mass = 1 := fun x => by simp only [Dist.mass, Dist.E, Dist.pure, lsum]; grind
  refine ⟨⟨⟨rfl, fun a e => ⟨m _, fun b h => by rw [e, s' h]; rfl⟩⟩, fun h => absurd h.1 (by decide), fun h => ?_, fun h => absurd h.1 (by decide +kernel)⟩,
    by simp [sides], ⟨fun (t : Nat) n => t + n ≤ 3, fun (_ : Nat) _ _ _ _ => by omega, m _, fun _ h => by rw [s' h]; decide,
      fun _ _ _ i _ => ⟨m _, fun r h => by rw [s' h]; exact ⟨i, rfl⟩⟩, fun n (t : Nat) a i _ (c : a ≤ n) => ?_⟩,
    fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => absurd h.mass (by decide +kernel), fun ⟨_, h⟩ => ?_⟩
  · exact absurd (show 0 + 1 = 4 from (h.2 0 (by decide)).2 1 (s _)) (by decide)
  · simp only [capped, if_pos (show t + a ≤ 3 by omega)]; exact ⟨m _, fun r h => by rw [s' h]; show t + a + (n - a) ≤ 3; omega⟩
  · exact absurd (h.adv 4 _ 4 (h.init _ (s _)) trivial (by decide)).1 (by decide +kernel)
  · exact absurd (h.adv 1 _ 2 ((h.adv 2 _ 2 (h.init _ (s _)) rfl (by decide)).2 _ (s _)) rfl (by decide)).1 (by decide +kernel)
  · exact absurd ((h.hon 0 _ 0 (h.init _ (s _)) rfl).2 _ (s _)).2 (by decide)
  · exact absurd (h.hon 0 _ 0 ((h.hon 0 _ 0 (h.init _ (s _)) trivial).2 _ (s _)).1 trivial).1 (by decide +kernel)

end Comp.Tests
