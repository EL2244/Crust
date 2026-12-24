import Sylvanite.Spec.Code.BridgeDefs
import Sylvanite.Gen.Bridge.Holder
/-! What code/bridge/src/holder.rs does. -/
open Aeneas Aeneas.Std sylvanite_bridge holder

namespace Sylvanite.Impl.Hold
open Bridge (le Buf Ends)
variable {S K St Sk E R : Type} (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R)

/-- The text of a record. -/
def text (period count : ℕ) : List U8 := le 8 period ++ le 8 count

/-- `x` is what the string says. -/
def Says (b : List U8) (x : Record) : Prop :=
  b = [] ∧ x.period.val = 0 ∧ x.count.val = 0 ∨ b = text x.period.val x.count.val

/-- The record as `begin` takes it: none if it was not read or is not a record. -/
def Read (record : Option Buf) : Option Record → Prop
  | some x => ∃ b, record = some b ∧ Says b.val x
  | none => ∀ b x, record = some b → ¬ Says b.val x

def opened (h : Holder K St) : ℕ := h.jobs.val.countP (·.isSome)
/-- The open job with number `c`. -/
def job (h : Holder K St) (c : U64) : Option (Job St) := (h.jobs.val.find? fun x => x.any (·.number = c)).join

structure WF (h : Holder K St) : Prop where
  period : 0 < h.period.val
  limit : h.burst.val ≤ h.limit.val ∧ h.limit.val ≤ 1024
  slots : h.jobs.length ≤ 64
  spent : h.spent.val ≤ h.burst.val
  jobs : ∀ j, some j ∈ h.jobs.val → h.key.isSome ∧ job h j.number = some j
  once : ((h.jobs.val.filterMap id).map (·.number)).Nodup
  check : ∀ c y b, h.wait = .Check c y b → job h c ≠ none
  wait : h.wait ≠ .Nothing → 0 < h.spent.val

/-- `h'` is `h` with job `c` set to `x`. -/
def Puts (h : Holder K St) (c : U64) (x : Option (Job St)) (h' : Holder K St) : Prop :=
  h' = { h with jobs := h'.jobs } ∧ (∀ d, job h' d = if d = c then x else job h d) ∧
    opened h' + (job h c).toList.length = opened h + x.toList.length

/-- The step ends with `r` and draws nothing. -/
def Ends' (r : Reply) (h : Holder K St) (rng : R) (s : Turn) (h' : Holder K St) (rng' : R) : Prop :=
  s = .End r ∧ h' = h ∧ rng' = rng

def Fit (s : sylvanite_core.scheme.Shape) (tag : Buf) (xs : alloc.vec.Vec Buf) : Prop :=
  xs.length = s.outputs.val ∧ (s.tagged ∨ tag.length = 0) ∧ tag.length < 65535 ∧ ∀ x ∈ xs.val, x.length < 65535

/-- Period and count at the time `t`. -/
def current (h : Holder K St) (x : Record) (t : U64) : ℕ × ℕ :=
  if x.period.val < t.val / h.period.val * h.period.val then (t.val / h.period.val * h.period.val, 0)
  else (x.period.val, x.count.val)

/-- `y` is the record at the time `t`, and `g` the object in its period. -/
def Renews (h : Holder K St) (x : Record) (t : U64) (y : Record) (g : Holder K St) : Prop :=
  (y.period.val, y.count.val) = current h x t ∧ g = if h.era < y.period then { h with era := y.period, spent := 0#u64 } else h

def Spent (h : Holder K St) (y : Record) : Prop := h.limit.val ≤ y.count.val ∨ h.burst.val ≤ h.spent.val

open Classical in
noncomputable def Starts (h : Holder K St) (y : Record) (c : U64) (t : Buf) (xs : alloc.vec.Vec Buf) (rng : R) :
    Turn → Holder K St → R → Prop :=
  if ¬ Fit h.shape t xs then Ends' (.Fail .Input) h rng
  else if h.key = none ∨ job h c ≠ none then Ends' (.Fail .Unknown) h rng
  else if Spent h y ∨ 64 ≤ opened h then Ends' (.Fail .Limit) h rng
  else fun s h' rng' => ∃ k z, h.key = some k ∧
    sylvanite_core.scheme.blind_with I J k xs t.deref rng = .ok (z, rng') ∧ match z with
    | .Ok p => s = .End (.Request p.1) ∧ Puts h c (some ⟨c, p.2⟩) h'
    | .Err _ => s = .End (.Fail .Blind) ∧ h' = h

open Classical in
noncomputable def Counts (h : Holder K St) (y : Record) (c : U64) (resp : Buf) (rng : R) : Turn → Holder K St → R → Prop :=
  if job h c = none then Ends' (.Fail .Unknown) h rng
  else if Spent h y then Ends' (.Fail .Limit) h rng
  else fun s h' rng' => ∃ (n : U64) (a b : Buf), n.val = h.spent.val + 1 ∧ a.val = text y.period.val (y.count.val + 1) ∧
    b.val = text y.period.val y.count.val ∧ s = .Save a ∧ h' = { h with spent := n, wait := .Check c resp b } ∧ rng' = rng

open Classical in
/-- What `begin` does on an object that waits for nothing, given the results of the scheme's calls. -/
noncomputable def Begins (h : Holder K St) (rng : R) : Option Record → Call → Turn → Holder K St → R → Prop
  | _, .Validate pk => if h.key.isSome then Ends' .Done h rng
    else fun s h' rng' => ∃ y, I.validate h.code pk.deref h.key_ref.deref = .ok y ∧ match y with
      | .Ok k => if h.trusted then ∃ z, I.shorten h.code pk.deref = .ok z ∧ Ends' (.Key z) { h with key := some k } rng s h' rng'
        else Ends' .Done { h with key := some k } rng s h' rng'
      | .Err _ => Ends' (.Fail .Key) h rng s h' rng'
  | _, .Load sh => if h.trusted = false then Ends' (.Fail .Unknown) h rng
    else if h.key.isSome then Ends' .Done h rng
    else fun s h' rng' => ∃ y, I.from_short h.code sh.deref h.key_ref.deref = .ok y ∧ match y with
      | .Ok k => Ends' .Done { h with key := some k } rng s h' rng'
      | .Err _ => Ends' (.Fail .Key) h rng s h' rng'
  | _, .Cancel c => if job h c = none then Ends' (.Fail .Unknown) h rng
    else fun s h' rng' => s = .End .Done ∧ Puts h c none h' ∧ rng' = rng
  | none, .Blind .. | none, .Finalize .. => Ends' (.Fail .Store) h rng
  | some x, .Blind c t xs now => fun s h' rng' => ∃ y g, Renews h x now y g ∧ Starts I J g y c t xs rng s h' rng'
  | some x, .Finalize c resp now => fun s h' rng' => ∃ y g, Renews h x now y g ∧ Counts g y c resp rng s h' rng'

/-- The scheme's calls that `begin` may make return. -/
def Returns (h : Holder K St) (rng : R) : Call → Prop
  | .Validate pk => ∃ y, I.validate h.code pk.deref h.key_ref.deref = .ok y ∧ ∀ k, y = .Ok k → Ends (I.shorten h.code pk.deref)
  | .Load sh => Ends (I.from_short h.code sh.deref h.key_ref.deref)
  | .Blind _ t xs _ => ∀ k, h.key = some k → Ends (sylvanite_core.scheme.blind_with I J k xs t.deref rng)
  | _ => True

/-- What `resume` does. -/
def Resumes (h : Holder K St) (saved : Bool) (s : Turn) (h' : Holder K St) : Prop :=
  let h₀ := { h with wait := .Nothing }
  match h.wait, saved with
  | .Nothing, _ => s = .End (.Fail .Unknown) ∧ h' = h₀
  | .Refund y, false => s = .End (.Outputs y) ∧ h' = h₀
  | .Refund y, true => s = .End (.Outputs y) ∧ ∃ n : U64, n.val + 1 = h.spent.val ∧ h' = { h₀ with spent := n }
  | .Check .., false => s = .End (.Fail .Store) ∧ h' = h₀
  | .Check c resp b, true => ∃ j k y st g, job h c = some j ∧ h.key = some k ∧
      I.finalize k j.state resp.deref = .ok (y, st) ∧ Puts h₀ c none g ∧ match y with
      | .Ok out => s = .Save b ∧ h' = { g with wait := .Refund out }
      | .Err _ => s = .End (.Fail .Verify) ∧ h' = g

structure Ops : Prop where
  new : ∀ code limit burst period trusted list h, holder.new I code limit burst period trusted list = .ok (some h) →
    WF h ∧ h.code = code ∧ h.limit = limit ∧ h.burst = burst ∧ h.period = period ∧ h.trusted = trusted ∧
    list.val.head? = some h.key_ref ∧ sylvanite_core.scheme.shape code = .ok (some h.shape) ∧
    h.key = none ∧ h.era.val = 0 ∧ h.spent.val = 0 ∧ h.jobs.val = [] ∧ h.wait = .Nothing
  /-- When `new` succeeds. -/
  made : ∀ code limit burst period trusted (list : Slice Buf) s, sylvanite_core.scheme.shape code = .ok (some s) →
    limit.val ≤ 1024 → burst.val ≤ limit.val → 0 < period.val → list.val ≠ [] →
    ∃ h, holder.new I code limit burst period trusted list = .ok (some h)
  begin : ∀ h record c rng, WF h → h.wait = .Nothing → Returns I J h rng c → begin I J h record c rng ⦃ s h' rng' => WF h' ∧
    ∃ rec, Read record rec ∧ Begins I J h rng rec c s h' rng' ⦄
  busy : ∀ h record c rng, h.wait ≠ .Nothing → holder.begin I J h record c rng = .ok (.End (.Fail .Store), h, rng)
  resume : ∀ h saved, WF h →
    (∀ c resp b j k, h.wait = .Check c resp b → saved = true → job h c = some j → h.key = some k →
      Ends (I.finalize k j.state resp.deref)) →
    resume I h saved ⦃ s h' => WF h' ∧ Resumes I h saved s h' ⦄

/-- The objects that any calls, records, reports of writes and generators lead to. -/
inductive Reached : Holder K St → Prop
  | new {code limit burst period trusted list h} : holder.new I code limit burst period trusted list = .ok (some h) → Reached h
  | begin {h record c rng s h' rng'} : Reached h → holder.begin I J h record c rng = .ok (s, h', rng') → Reached h'
  | resume {h saved s h'} : Reached h → holder.resume I h saved = .ok (s, h') → Reached h'

/-- The reply tells whether a response passed. -/
def Verdict : Turn → Prop | .End (.Outputs _) | .End (.Fail .Verify) => True | _ => False

/-- Over all runs. `x` is the record as read. -/
structure Rules : Prop where
  /-- `begin` checks no response. It asks for one write only: the count, from below the limit, raised by one, in a
  period that is not earlier. The text kept for a success has the count as it was. -/
  raised : ∀ h record c rng s h' rng', Reached I J h → begin I J h record c rng = .ok (s, h', rng') → ¬ Verdict s ∧
    ∀ a, s = .Save a → ∃ x n resp now b, c = .Finalize n resp now ∧ Read record (some x) ∧ h'.wait = .Check n resp b ∧
      x.period.val ≤ (current h x now).1 ∧ (current h x now).2 < h.limit.val ∧
      a.val = text (current h x now).1 ((current h x now).2 + 1) ∧ b.val = text (current h x now).1 (current h x now).2
  /-- A response is checked only after that write was reported durable, and the count goes back only if it passed. -/
  checked : ∀ h saved s h', Reached I J h → resume I h saved = .ok (s, h') →
    (h'.jobs ≠ h.jobs ∨ s = .End (.Fail .Verify) → saved = true ∧ ∃ c resp b, h.wait = .Check c resp b) ∧
    (∀ a, s = .Save a → ∃ c resp out j k st, h.wait = .Check c resp a ∧ h'.wait = .Refund out ∧ job h c = some j ∧
      h.key = some k ∧ I.finalize k j.state resp.deref = .ok (.Ok out, st)) ∧
    ∀ out, s = .End (.Outputs out) → h.wait = .Refund out
  /-- The reference stays. The key is set once, by Validate, or by Load if the list is trusted, and only then is
  there a short form. -/
  listed : ∀ h, Reached I J h → (∀ saved s h', resume I h saved = .ok (s, h') → h'.key_ref = h.key_ref ∧ h'.key = h.key) ∧
    ∀ record c rng s h' rng', begin I J h record c rng = .ok (s, h', rng') → h'.key_ref = h.key_ref ∧
      (∀ z, s = .End (.Key z) → h.trusted = true) ∧ (h'.key ≠ h.key → h.key = none ∧ ∃ a k, h'.key = some k ∧
        (c = .Validate a ∧ I.validate h.code a.deref h.key_ref.deref = .ok (.Ok k) ∨
          c = .Load a ∧ h.trusted = true ∧ I.from_short h.code a.deref h.key_ref.deref = .ok (.Ok k)))
  /-- At most `burst` are spent. One comes back after a durable refund, and all in a later period. -/
  burst : ∀ h, Reached I J h → h.spent.val ≤ h.burst.val ∧
    (∀ record c rng s h' rng', begin I J h record c rng = .ok (s, h', rng') → h.era < h'.era ∨ h'.era = h.era ∧ h.spent ≤ h'.spent) ∧
    ∀ saved s h', resume I h saved = .ok (s, h') → h'.era = h.era ∧ (h'.spent ≠ h.spent →
      saved = true ∧ h'.spent.val + 1 = h.spent.val ∧ ∃ r, h.wait = .Refund r)

/-- What `SchemeEnds` leaves out: short forms, and keys loaded from them. -/
structure ShortEnds : Prop where
  make : ∀ c a b, Ends (I.shorten c a) ∧ Ends (I.from_short c a b)
  key : ∀ c sh ref k, I.from_short c sh ref = .ok (.Ok k) → Bridge.Few (I.blind_coins k) ∧ ∀ xs info coins,
    Ends (I.blind k xs info coins) ∧ ∀ req st resp, I.blind k xs info coins = .ok (.Ok (req, st)) →
      Ends (I.finalize k st resp)

/-- No call panics, whatever its arguments and whatever came before, if the generator returns. -/
def HolderEnds : Prop := (∀ r (n : Usize), n.val ≤ 2032 → Ends (J.draw r n)) →
  (∀ code limit burst period trusted list, Ends (holder.new I code limit burst period trusted list)) ∧ ∀ h, Reached I J h →
    (∀ record c rng, Ends (begin I J h record c rng)) ∧ ∀ saved, Ends (resume I h saved)

end Sylvanite.Impl.Hold
