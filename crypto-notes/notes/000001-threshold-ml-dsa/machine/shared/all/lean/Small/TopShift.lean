import Small.Ir
/-! Code that does not call the calling program depends neither on io nor on the commits. -/
namespace Small.Ir
open Threshold Threshold.Processor
open Lang

def St.at (s : St) (n : Nat) : St := { s with done := n }
def shift (n : Nat) (r : Events × Bool × St) : Events × Bool × St := (r.1, r.2.1, r.2.2.at n)
variable {n : Nat} {s : St}
theorem val_at (o : Opd) : o.val (s.at n) = o.val s := by cases o <;> rfl
theorem run_at (base fp : Nat) (i : Ins) : i.run base fp (s.at n) = (i.run base fp s).map fun r => (r.1.at n, r.2) := by
  cases i
  case vec op w d a b => cases b <;> rfl
  case mov | low | tab | dup => simp only [Ins.run, val_at]; rfl
  all_goals
    simp only [Ins.run, val_at]
    show (if _ then _ else _) = Option.map _ (if _ then _ else _)
    rw [apply_ite (Option.map _)]
    rfl
theorem andThen_at {x : Out} {f g : St → Out} (h : ∀ s, g (s.at n) = (f s).map (shift n)) :
    Out.andThen (x.map (shift n)) g = (x.andThen f).map (shift n) := by
  rcases x with _ | ⟨t, _ | _, s⟩
  · rfl
  · simp only [Option.map_some, shift, Out.andThen, h, Option.map_map]; rfl
  · rfl
theorem rounds_at {f g : St → Out} {p q : St → Bool} (h : ∀ s, g (s.at n) = (f s).map (shift n)) (h' : ∀ s, q (s.at n) = p s) (k : Nat) :
    ∀ s, rounds g q k (s.at n) = (rounds f p k s).map (shift n) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro s
    rw [rounds, rounds, h]
    refine andThen_at fun s => ?_
    rw [h', ih]
    split
    · rfl
    · split <;> rfl
theorem hook_at {E : Env} {io : Nat} {dur : Nat → Bool} (d : Dom) (k : Nat) (vs : List Nat) :
    hook { E with io := io, durable := dur } d k vs (s.at n) = (hook E d k vs s).map (shift n) := by
  simp only [hook, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
  rfl
theorem exec_at {E : Env} {io : Nat} {dur : Nat → Bool} (hP : ∀ f k, E.P f ≠ some (.out k)) {en en' : Fn → Nat → St → Out}
    (h : ∀ q fp s, en' q fp (s.at n) = (en q fp s).map (shift n)) (fp frame : Nat) (c : Code) :
    ∀ s, exec { E with io := io, durable := dur } en' fp frame c (s.at n) = (exec E en fp frame c s).map (shift n) := by
  induction c with
  | skip => exact fun _ => rfl
  | exit => exact fun _ => rfl
  | zero => exact fun _ => rfl
  | seq a b iha ihb => intro s; rw [exec, exec, iha]; exact andThen_at ihb
  | ins i => intro s; simp only [exec, run_at, Option.map_map]; rfl
  | ite c a b x y ihx ihy =>
    intro s
    simp only [exec, val_at, ihx, ihy]
    split
    · split <;> simp only [Option.map_map] <;> rfl
    · rfl
  | loop i hi step body ih =>
    intro s
    simp only [exec, val_at, show (s.at n).var = s.var from rfl]
    split
    · rw [rounds_at (f := fun s => (exec E en fp frame body s).andThen fun s =>
          if s.var i < 2 ^ 64 ∧ hi.val s < 2 ^ 64 then some ([], false, s) else none) (p := fun s => s.var i < hi.val s)
        (fun s => by
          rw [ih]
          refine andThen_at fun s => ?_
          simp only [val_at, show (s.at n).var = s.var from rfl]
          split <;> rfl) fun s => by simp only [val_at]; rfl]
      simp only [Option.map_map]; rfl
    · rfl
  | call f args dst =>
    intro s
    simp only [exec, val_at]
    cases e : E.P f with
    | none => rfl
    | some g =>
      cases g with
      | out k => exact absurd e (hP f k)
      | hook d k => simp only [hook_at]; split <;> rfl
      | proc q =>
        simp only
        split
        · have := h q (fp + frame) { s with var := bind q.ps (args.map (·.val s)) }
          rw [show ({ s.at n with var := bind q.ps (args.map (·.val s)) } : St) = St.at { s with var := bind q.ps (args.map (·.val s)) } n
            from rfl, this]
          rcases en q (fp + frame) _ with _ | ⟨t, _ | _, u⟩
          · rfl
          · simp only [Option.map_some, shift, val_at]; cases dst <;> rfl
          · rfl
        · rfl
theorem run_shift {E : Env} {io : Nat} {dur : Nat → Bool} (hP : ∀ f k, E.P f ≠ some (.out k)) (d : Nat) :
    ∀ q fp s, run { E with io := io, durable := dur } d q fp (s.at n) = (run E d q fp s).map (shift n) := by
  induction d with
  | zero => exact fun _ _ _ => rfl
  | succ d ih => exact fun q fp s => exec_at hP ih fp q.frame q.body s

end Small.Ir
