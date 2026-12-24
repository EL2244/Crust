import Graupel.Turns.Keys.Proof.Tokens.BarredRun
import Graupel.Turns.Whole.Proof.BarredOpeners
/-! # After key generation, Graupel with tokens: the game with masks drawn first, as a caller of the box for openers -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Barred
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Mask Name Only only_call only_mapM)
open Graupel.Turns.Whole.Barred (Cells Here Aim oracles ownCell kind)
open Graupel.Turns.Whole.Barred.Hidden hiding caller few_caller
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {C : Finset Party} {α : Type}

/-- The calls of the box, with the strings read at the listed points. -/
def listed (l : List Mask) : (c : Crew.Sealed.Call (box F Z C)) → Up F Z C (c.Reply _)
  | .other (.inr (.inl z)) => up (routed l (.inr (.inl z)))
  | c => call c
variable (F Z C)
/-- The moves of the caller of the game without stages. -/
abbrev moves := Whole.hosting F Z (Whole.Barred.Hidden.answer F Z C) fun r x s _ => act F Z C r (kind x) s
def boxed : (x : Move (Whole.scheme F Z)) → Conf F Z × Hid × Bool × List Mask → Up F Z C (x.Reply × Conf F Z × Hid × Bool × List Mask)
  | .oracle (.inr q), (g, u, false, l) => (·, g, u, false, q :: l) <$> up (ownCell (.base q))
  | x, (g, u, b, l) => (fun r => (r.1, r.2.1, r.2.2, b, l)) <$> (moves F Z C x (g, u)).via (listed l)
def blank : Hid := ⟨fun _ _ => ∅, [], [], fun _ _ => False⟩
def marked (g : Conf F Z) (u : Hid × Bool × List Mask) : Hid × Bool × List Mask :=
  let l := u.2.2.filter fun q => decide (Hits F C g.state q)
  ({ u.1 with touched := l.map fun q => (q.session, q.attempt) }, true, l)
/-- The caller plays all three stages. It runs a dealer of its own and does not read the first value of the box. -/
def caller (o : Origin) (aim : Aim F Z α) (A : Caller F Z o α) : Crew.Sealed.Caller (box F Z C) := fun _ =>
  play ((dealt F Z C).begun C (fun z => up (oracles z)) (blank, false, []))
    ((dealt F Z C).hosted o (boxed F Z C) (noting F Z Opens) (marked F Z C))
    (ended false fun a s => up (Whole.Barred.verdict F Z aim a s.1.2.1.log)) A
variable {F Z C}

/-! ## The count of asks and tests -/
theorem few_listed (l) (c : Crew.Sealed.Call (box F Z C)) : Few (listed l c) (1 * c.counts.toNat) := by
  unfold listed; split
  · next z =>
    refine few_up ?_
    rcases z with _ | _ | _ <;> simp only [routed]
    on_goal 3 => cases List.find? ..
    all_goals exact calls_call _ (Nat.zero_le _)
  · exact calls_call _ (one_mul _).ge
theorem few_moves (x c) : Few (moves F Z C x c) (if x.isOracle then 1 else 2 ^ 13) := by
  obtain ⟨g, u⟩ := c
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Law.calls_map.2 (few_answer ..)
  · rw [moves, Whole.hosting_step]
    refine calls_ite (Law.calls_map.2 ?_) trivial
    cases e : Whole.input Z (g.state i : Whole.State E).secrets x
    exacts [trivial, few_act _ (fun _ => Whole.Barred.kind_noSign) ..]
  · trivial
  · exact x.elim
theorem few_boxed (x c) : Few (boxed F Z C x c) (if x.isOracle then 1 else 2 ^ 13) := by
  unfold boxed; split
  · exact Law.calls_map.2 (few_up (calls_one _))
  · exact Law.calls_map.2 (Law.calls_mono (calls_via (few_moves ..) (few_listed _)) (one_mul _).le)
theorem few_caller {o} (aim : Aim F Z α) {A : Caller F Z o α} {qH M} (h : Bounded o A qH M) (ω) :
    Few (caller F Z C o aim A ω) (qH + 2 ^ 13 * M) := by
  refine calls_le (n := 0) ?_ (fun _ => calls_le (m := 0) (calls_serve (k := 1) (k' := 2 ^ 13) ?_ (h _).1 (h _).2 _) ?_ le_rfl) (by omega)
  · exact Law.calls_map.2 fun _ _ _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  · rintro ((x | d) | c) s <;> simp only [staged]
    · exact calls_ite (Law.calls_map.2 (Law.calls_map.2 (few_boxed ..))) trivial
    · trivial
    · exact calls_ite (fun _ _ => trivial) trivial
  · rintro ⟨a, t, _ | b, s⟩
    exacts [trivial, Law.calls_map.2 (few_up (Law.calls_map.2 (calls_via (k := 0) (Common.calls_none _) fun _ => calls_call _ le_rfl)))]

/-! ## The box at a fixed table -/
/-- The table of the box as it is read through the listed points. -/
def shifted (l : List Mask) (g : (c : Crew.Sealed.Cell (box F Z C)) → c.Ans _) : (c : Crew.Sealed.Cell (box F Z C)) → c.Ans _
  | .other (.inr (.inl z)) => rerouted l (pull g) (.inr (.inl z))
  | c => g c
variable {g : (c : Crew.Sealed.Cell (box F Z C)) → c.Ans _} {guard : Bool} {ω : (box F Z C).Ω} {l : List Mask}
theorem fixed_routed (p : Here α) : fixed (pull g) (p.via (routed l)) = fixed (pull (shifted l g)) p := by
  refine (fixed_via _ (noDraw_routed l) p).trans (congrArg (fixed · p) (funext fun c => ?_))
  rcases c with (z | c) | z | n
  · cases z <;> rfl
  all_goals rfl
theorem quiet_routed (z) : Quiet (routed l (.inr (.inl z))) := by
  rcases z with _ | _ | _ <;> simp only [routed]
  on_goal 3 => cases List.find? ..
  all_goals exact quiet_own _
theorem run_listed (p : Up F Z C α) (b) : run g guard ω (p.via (listed l)) b = run (shifted l g) guard ω p b := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun y => ih y b)
  | ask x k ih =>
    refine (run_bind ..).trans (Eq.trans ?_ (run_bind (call x) k).symm)
    refine congrArg₂ PMF.bind ?_ (funext fun y => ih y.1 y.2)
    have look (x) : Only (fun c => g c = shifted l g c) (Crew.Sealed.look (box F Z C) ω x) :=
      Only.map (only_mapM (fun _ => Only.map (only_call (by rfl))) _)
    rcases x with (c | z | n) | n | x | ⟨y, x⟩ | ⟨y, x⟩
    · rfl
    · exact (quiet_routed z).right
    · rfl
    · rfl
    · refine only_same (Only.bind (p := Crew.Sealed.host (box F Z C) false guard ω (.eval x) b) (Only.map ((look x).bind ?_)) ?_) fun _ => id
      · rintro (_ | _) <;> exact only_call (by rfl)
      · exact fun _ => trivial
    · rfl
    · refine only_same (Only.bind (p := Crew.Sealed.host (box F Z C) false guard ω (.test y x) b) (Only.map ?_) ?_) fun _ => id
      · split_ifs; exacts [trivial, (look x).map]
      · exact fun _ => trivial
end Graupel.Turns.Keys.WithTokens.Barred
