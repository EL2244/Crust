import SpongeEnd.Clock
import SpongeEnd.Place
import Sponge.Core
import MoulinBinary.End
import AdaptiveBinary.Controls
import ByRun.Controls
/-! Controls of the games over the permutation. No theorem uses them. -/
namespace Threshold.Moulin.Perm.Control
open Skel Skel.Dist Lang Processor Sponge Moulin.Control
open E2E (Y bytesOf)

theorem perms_mass : (perms pinned).E (fun _ => 1) = 1 := start_mass (.inr rfl)
section
variable {ι C R : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (at_ : ι → Nat) (W : Num → Com)
/-- The commands l, then calls of the permutation both ways. -/
def calls : List C → AdvP C R
  | [] => .ask (.inr (true, fun _ => 0)) fun _ => .ask (.inr (false, fun _ => 0)) fun _ => .ret ([], [], [])
  | c :: l => .ask (.inl c) fun _ => calls l
theorem calls_cost (f : C → Nat) : ∀ l : List C, (calls (R := R) l).Budget (onCmd f) (l.map f).sum
  | [] => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩
  | c :: l => ⟨Nat.le_add_right .., fun _ => (calls_cost f l).mono (by simp [onCmd])⟩
theorem calls_perm : ∀ l : List C, (calls (R := R) l).Budget isPerm 2 ∧ Ends (·.2.1.length ≤ 0) (calls (R := R) l)
  | [] => ⟨⟨Nat.le_succ 1, fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩⟩, fun _ _ => Nat.le_refl 0⟩
  | _ :: l => ⟨⟨Nat.zero_le _, fun _ => (calls_perm l).1⟩, fun _ => (calls_perm l).2⟩
/-- A query to an oracle is outside. -/
theorem binds (p x k z l) : ¬ Keeps (R := R) B code (fun f _ => f) (.ask (.inl (.xof p, x)) k) z l ∧
    ∀ k, ¬ Keeps (R := R) B code Adaptive.cost (.ask (.inl (.base (.xof p, x))) k) z l :=
  ⟨fun a => absurd a.2.2.2.2.1.1 (by simp [onCmd, Cmd.isXof]), fun _ a => absurd a.2.2.2.2.1.1 (by simp [onCmd, Adaptive.cost, Cmd.isXof])⟩
theorem off_timed : untimed (off B code) = offT B code := by
  funext ⟨c, x⟩
  rcases c with _ | c
  · rfl
  · cases c <;> rfl
/-- m = 1 is allowed, and m puts g / m in the place of g. -/
theorem per_one (h : ∀ d, (W d).Fit) (φ x D m z l ν) : Stays W 1 ∧ z.per 1 = z ∧ (Under φ x D m z l ν ↔ Under φ x D 1 (z.per m) l ν) :=
  ⟨stays_one h, by rw [Size.per, Nat.div_one], by unfold Under; rw [Nat.div_one]; rfl⟩

/-- The same commands in the game with adaptive corruption. -/
def risen {L : Type} : AdvP C Ans → AdvP (Adaptive C) (Ans ⊕ L)
  | .ret o => .ret o
  | .ask (.inl c) k => .ask (.inl (.base c)) fun | .inl (.inl a) => risen (k (.inl a)) | _ => Prog.fail
  | .ask (.inr p) k => .ask (.inr p) fun | .inr y => risen (k (.inr y)) | _ => Prog.fail
  | .coin d k => .coin d fun b => risen (k b)
/-- Without adaptive corruption, the game is the static one. -/
theorem no_corruption (A : AdvP (CmdOn ι) Ans) : falling B code at_ W (risen A) = fixed B code at_ W A := by
  unfold falling fixed Sponge.wins
  generalize perms pinned = d
  refine E_congr _ fun π => ?_
  dsimp only
  have h := owned_start (W := W) (σ := Store)
  generalize start Store = w at h
  unfold Pr
  induction A generalizing w with
  | ret o => rfl
  | coin d k ih => simp only [risen, Prog.via, Prog.bind, Prog.run, E_bind]; exact E_congr _ fun b => ih b w h
  | ask q k ih =>
    cases q with
    | inr p => rw [risen]; exact ih (.inr (answer π p)) w h
    | inl c =>
      have e : adaptive (fun c : CmdOn ι => some c.1) (fun W s c => step0 (machineP B code at_ π c.2) W s c.1) (W, w, ()) (.base c) =
          (step (machineP B code at_ π c.2) W w c.1).map fun r => (.inl r.1, W, r.2, ()) := late_base _ h c.1
      simp only [risen, Prog.via, e, Orc.map_bind', Orc.bind_bind]
      rw [Prog.E_run_bind, Prog.E_run_bind]
      exact bind_rets (β := Unit) _ (owned_step _ h c.1) (fun r u => ih _ _ u) ()
end

/-- Under calling programs that exist, a party makes its key on each binary, a party is corrupted, the clock ticks, and the premises hold. -/
theorem met : ∃ H : Bool → Caller Entry, let B := moulin JCode.entry; let c := fun i => (Cmd.make (0, i.toNat), i, H i)
    Keeps (R := Ans) B JCode.entry (fun f _ => f) (calls [c false, c true]) ⟨2, 2, 2, 0, 0, 0⟩ 0 ∧
    Keeps (R := Ans ⊕ Loot Store) B JCode.entry Adaptive.cost (calls [.base (c false), .base (c true), .corrupt (0, 0)]) ⟨2, 3, 2, 0, 0, 0⟩ 0 ∧
    Keeps (R := Ans ⊕ Loot Store) B JCode.entry (fun f => Adaptive.cost (untimed f))
      (calls [.base (.base (c true).1, (c true).2), .base (.tick 1, (c false).2), .corrupt (0, 0)]) ⟨2, 2, 1, 0, 0, 0⟩ 0 := by
  have a := fun i => (On.carried i).2.2.1.choose_spec
  refine ⟨fun i => (On.carried i).2.2.1.choose, ?_, ?_, ?_⟩
  all_goals exact ⟨by decide, by decide, (calls_perm _).1, (calls_cost ..).mono (by simp [Adaptive.cost, untimed, off, unfit, a]), calls_cost .., calls_cost ..,
    calls_cost .., calls_cost .., calls_cost .., calls_cost .., (calls_perm _).2⟩

/-- At a place k that is not the entry, a call whose bytes do not decode faults. -/
theorem stuck {c : Processor.Call} {s ins} (k π) (r : c.Ready s ins) (he : c.entry < c.I.bytes.length) (hd : ∀ m a, (c.T.fetch m).code a = none)
    (hk : k ≠ c.entry) : c.runOn k π s = [.fault] := by
  have st := r.start
  have far : ∀ a ∈ c.P.back :: c.P.caller.drop 1, a ≠ s.rip.toNat := fun a ha h => by
    have := r.outside.2 a ha
    simp only [apart] at *; omega
  have no : (c.P.caller.drop 1).idxOf? s.rip.toNat = none :=
    List.idxOf?_eq_none_iff.2 fun m => far _ (List.mem_cons_of_mem _ m) rfl
  refine Call.Ends.result (.stuck (fun h => far _ List.mem_cons_self h.symm) ?_)
  simp only [Call.moveOn, no, if_neg (show ¬s.rip.toNat = c.P.code + k by omega), Call.step, Machine.Target.step, hd]; rfl
/-- The binaries, on a processor that decodes nothing. -/
def dead (i : Bool) : Binary Entry := { moulin JCode.entry i with T := { (moulin JCode.entry i).T with fetch := fun _ => ⟨fun _ => none, fun _ => 0⟩ } }
theorem entry_in (i : Bool) : ((dead i).entry .make).1 < (dead i).I.bytes.length ∧ moulinK i ≠ ((dead i).entry .make).1 := by
  refine ⟨?_, by cases i <;> decide +kernel⟩
  cases i <;> (unfold dead moulin written; dsimp only; rw [Small.length_unpack]; decide +kernel)
theorem two : ∀ {ys : List Y}, ys.length = 2 → (ys.flatMap bytesOf).length ≤ 2 ^ 32 ∧ ∀ x ∈ ys.flatMap bytesOf, x < 256
  | [_, _], _ => ⟨by simp [bytesOf], fun x hx => by
    obtain ⟨y, -, m⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    exact (y j).isLt⟩
theorem faults {i H} (h : H.Ok (moulin JCode.entry i) JCode.entry) (π) {ys : List Y} (hy : ys.length = 2) :
    (machineP dead JCode.entry moulinK π (i, H)).exec .make ([], []) ⟨[], [], [], ys.flatMap bytesOf⟩ = .ret [.fault] := by
  have r := h .make [[], [], [], [], [], ys.flatMap bytesOf] (by
    simp only [List.forall_mem_cons]
    exact ⟨by simp, by simp, by simp, by simp, by simp, two hy, nofun⟩) (JPf.entry_fits ..)
  exact congrArg (fun l => Prog.ret (settle _ l)) (stuck (c := H.call (dead i) JCode.entry .make _) _ π
    ⟨r.start, r.lens, r.image, r.io, r.arrays, r.regs, r.stack, r.back, r.ranges, r.outside⟩ (entry_in i).1 (fun _ _ => rfl) (entry_in i).2)
theorem wins_one {C R S : Type} {st : (Sponge.St → Sponge.St) → S → C → Orc (R × S)} {s : S} {fin : Forgery → S → Orc Bool} {c : C} {o}
    (h : ∀ π, ∃ f, st π s c = .coin (iid (.unif (MM.univ Y)) 2) f ∧ ∀ ys : List Y, ys.length = 2 → ∃ r, f ys = .ret r ∧ fin o r.2 = .ret true) :
    Sponge.wins pinned st s fin (.ask (.inl c) fun _ => .ret o) = 1 := by
  refine (E_congr _ (g := fun _ => 1) fun π => ?_).trans perms_mass
  obtain ⟨f, e, k⟩ := h π
  simp only [Prog.via, e, Prog.map, Prog.bind, Prog.run, Pr, E_bind]
  rw [E_congr_supp (g := fun _ => 1), E_const, Orc.iid_mass (mass_unif (E2E.PF.univ_ne (α := Y) (h := ⟨fun _ => 0⟩))), Rat.one_mul]
  intro ys hys
  obtain ⟨r, a, b⟩ := k ys (iid_length _ _ hys)
  simp only [a, b, Prog.bind, Prog.run, E_pure, ind_true]
/-- A binary that does not run loses the three games. -/
theorem dead_loses {W p} (hp : Honest W p) (i K o) : ∃ H, H.Ok (moulin JCode.entry i) JCode.entry ∧
    fixed dead JCode.entry moulinK W (.ask (.inl (.make p, i, H)) fun _ => .ret o) = 1 ∧
    falling dead JCode.entry moulinK W (.ask (.inl (.base (.make p, i, H))) fun _ => .ret o) = 1 ∧
    ticking dead JCode.entry moulinK W K (.ask (.inl (.base (.base (.make p), i, H))) fun _ => .ret o) = 1 := by
  obtain ⟨H, h⟩ := (On.carried i).2.2.1
  have e : ∀ π, ∃ f, step (machineP dead JCode.entry moulinK π (i, H)) W (start _) (.make p) = .coin (iid (.unif (MM.univ Y)) 2) f ∧
      ∀ ys : List Y, ys.length = 2 → ∃ r, f ys = .ret r ∧ r.2.flag = true := fun π =>
    ⟨_, if_pos ⟨hp, rfl⟩, fun ys y => ⟨_, by erw [faults h π y]; rfl, rfl⟩⟩
  refine ⟨H, h, wins_one fun π => ?_, wins_one fun π => ?_, wins_one fun π => ?_⟩ <;> obtain ⟨f, a, b⟩ := e π
  · exact ⟨f, a, fun ys y => (b ys y).imp fun r z => ⟨z.1, if_pos z.2⟩⟩
  all_goals
    simp only [adaptive, Timed.cmd, Option.bind_some, World.actor, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, if_true, step0, stepT, a]
    refine ⟨_, rfl, fun ys y => ?_⟩
    obtain ⟨r, u, v⟩ := b ys y
    simp only [u, Prog.bind]
    exact ⟨_, rfl, if_pos v⟩
end Threshold.Moulin.Perm.Control
