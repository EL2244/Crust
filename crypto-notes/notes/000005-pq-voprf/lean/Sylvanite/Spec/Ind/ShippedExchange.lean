import Sylvanite.Spec.Ind.Shipped
/-!
What follows for the clients of Spec/Ind/Shipped.lean. An object of one of two clients, with its jobs, is exchanged
behind the adversary's back, while all else goes on under the clients' own names. Not covered: a server that fails other
objects until a count reaches limit − burst, which links them; different clocks or faults of the store;
`stop`; more than one exchange at a time.
-/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Tok Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} (g : Config)

/-- `hide` takes effect once. `give` gives both users inputs for a hidden job, and `both` shows their outputs. -/
inductive Turned
  | wire (q : Wire) | hide (n n' v : ℕ) (jobs : List ℕ) | give (c : U64) (x x' : alloc.vec.Vec V) | both (c : U64)
abbrev Turned.Ans : Turned → Type
  | .wire q => Option q.Ans
  | .hide .. => Bool
  | .give .. => Unit
  | .both _ => Option (Shown × Shown)

/-- The clients, the object's name, its jobs, the period, and what other objects may still add to each count in it. -/
structure Window where
  (n n' v : ℕ)
  jobs : List ℕ
  period : ℕ
  budget : ℕ → ℕ

def Window.has (w : Window) (m : ℕ) : Prop := m = w.n ∨ m = w.n'
def jobs : Call → List ℕ | .Blind c .. | .Finalize c .. | .Cancel c => [c.val] | _ => []
def checks : Call → ℕ | .Finalize .. => 1 | _ => 0

/-- Both clients are in one period, the name is unused, the jobs are new with inputs of equal lengths, and both counts
are below limit − burst. -/
def Level (v : ℕ) (js : List ℕ) (x y : Peek) : Prop :=
  x.period = y.period ∧ (∀ z ∈ [x, y], z.count + g.burst.val < g.limit.val ∧
    z.names v = none ∧ (∀ c r t, z.job c ≠ .sent v r t) ∧ ∀ c ∈ js, z.job c = .fresh) ∧
  ∀ c ∈ js, x.lens c = y.lens c

open Classical in
noncomputable def turned (bit : Bool) : ∀ q : Turned, Option Window → M.Adv Wire Wire.Ans (q.Ans × Option Window)
  | .wire q, none => (some ·, none) <$> call (RG := Wire.Ans) q
  | .hide n n' v js, none => do
    let x ← call (RG := Wire.Ans) (.peek n)
    let y ← call (RG := Wire.Ans) (.peek n')
    pure <| if n ≠ n' ∧ Level g v js x y then
      (true, some ⟨n, n', v, js, x.period, fun m => g.limit.val - g.burst.val - 1 - (if m = n then x else y).count⟩) else (false, none)
  | .hide .., some w => pure (false, some w)
  | .give .., none => pure ((), none)
  | .give c x x', some w => if x.val.map (·.length) = x'.val.map (·.length) ∧ c.val ∈ w.jobs then do
      call (RG := Wire.Ans) (.tell w.n c x)
      (·, some w) <$> call (RG := Wire.Ans) (.tell w.n' c x')
    else pure ((), some w)
  | .both _, none => pure (none, none)
  | .both c, some w => do
    let x ← call (RG := Wire.Ans) (.peek w.n)
    let y ← call (RG := Wire.Ans) (.peek w.n')
    if c.val ∈ w.jobs ∧ ∃ r t, x.job c.val = .got r t () ∧ y.job c.val = .got r t () then do
      let a ← call (RG := Wire.Ans) (.step w.n (.collect c))
      (fun a' => (some (a, a'), some w)) <$> call (RG := Wire.Ans) (.step w.n' (.collect c))
    else pure (none, some w)
  | .wire q, some w =>
    let pass (q' : Wire) (w' := w) := (some ·, some w') <$> call (RG := Wire.Ans) (M := M) q'
    let other m := if bit then Equiv.swap w.n w.n' m else m
    match q with
    | .ask x => pass (.ask x)
    | .peek m => if w.has m then pure (none, some w) else pass (.peek m)
    | .tell m c x => if w.has m ∧ c.val ∈ w.jobs then pure (none, some w) else pass (.tell m c x)
    | .step m i => if ¬ w.has m then pass (.step m i) else match i with
      | .open u | .close u => pass (.step (if u = w.v then other m else m) i)
      | .on u c _ =>
        if u = w.v then if ∀ j ∈ jobs c, j ∈ w.jobs then pass (.step (other m) i) else pure (none, some w)
        else if (∀ j ∈ jobs c, j ∉ w.jobs) ∧ checks c ≤ w.budget m then do
          let x ← call (RG := Wire.Ans) (.peek m)
          let o ← call (RG := Wire.Ans) (.step m i)
          (fun y => (some o, some { w with budget := Function.update w.budget m (w.budget m - (y.count - x.count)) })) <$>
            call (RG := Wire.Ans) (.peek m)
        else pure (none, some w)
      | .clock t => do
        let _ ← call (RG := Wire.Ans) (.step w.n i)
        pass (.step w.n' i) (if t.val / g.period.val ≤ w.period then w else
          { w with period := t.val / g.period.val, budget := fun _ => g.limit.val - g.burst.val - 1 })
      | .stop => pure (none, some w)
      | .collect c => if c.val ∈ w.jobs then pure (none, some w) else pass (.step m i)

noncomputable def exchanged {α} (bit : Bool) (A : M.Adv Turned Turned.Ans α) : M.Adv Wire Wire.Ans α :=
  Prod.fst <$> wrap (turned g bit) A none

/-- Outputs are not shown. -/
def unshown {α} (A : M.Adv Wire Wire.Ans α) : M.Adv Wire Wire.Ans α := Prod.fst <$> wrap (σ := Unit) (fun
  | .step _ (.collect _), _ => pure (unmade, ())
  | q, _ => (·, ()) <$> call (RG := Wire.Ans) q) A ()

/-- What an object has added to the count of period `p`. -/
def Link.added (k : Link) (p : ℕ) : ℕ := if k.era < p then 0 else k.due

/-- For every simulator. -/
structure Private (M : Model Q R) (D Leak : Type) : Prop where
  exchange : ∀ shows (one : D) (Y : Keeper M D Leak) (A : M.Adv Turned Turned.Ans Bool),
    Ideal.play shows one Y g (exchanged g false A) = Ideal.play shows one Y g (exchanged g true A)
  /-- Inputs show only their lengths if no outputs are shown. -/
  inputs : ∀ shows (one : D) (Y : Keeper M D Leak) (A : M.Adv Wire Wire.Ans Bool) (d d' : ℕ → Ideal g) s,
    (∀ n, (d n).peek = (d' n).peek ∧ (d n).link = (d' n).link) → Prod.fst <$> wrap (Ideal.world shows one Y) (unshown A) (d, s) =
      Prod.fst <$> wrap (Ideal.world shows one Y) (unshown A) (d', s)
  /-- After `stop` only the period and one of `limit + 1` counts remain. -/
  stop : ∀ shows (one : D) (Y : Keeper M D Leak) n (d : ℕ → Ideal g) s, Ideal.world shows one Y (.step n .stop) (d, s) =
    pure (done, Function.update d n { period := (d n).period, count := (d n).count }, s)
  /-- A call raises the count by what it adds to the object's share: one at most, only in Finalize, only if the response
  or the store fails, and only while the share is below `burst`. -/
  rises : ∀ (d : Ideal g) v k e goes ok c, d.link v = some (some k) → ∃ k' up,
    (d.act v k e goes ok c).link v = some (some k') ∧ (d.act v k e goes ok c).count.val = d.count + up ∧ up ≤ checks c ∧
    k'.added d.period = k.added d.period + up ∧
    (up ≠ 0 → k.added d.period < g.burst.val ∧ ¬ (ok ∧ e.first.saved ∧ e.second.wrote))

end Sylvanite.Ind.Shipped
