import Lean
import Challenge
/-!
Fails unless the number `k` in the claim `_STACK` of each routine is the size of the frame in its
three other claims: each region of a claim that is placed by the stack pointer `sp` is
`(sp - k, k)` or the slot of the return address. Run by check.sh.
-/
open Lean Meta FrodoAsm

/-- `k` holds of each `call` of the statement under its quantifiers and hypotheses, with the forms
of `Spec/` unfolded. -/
partial def conclusion (e : Expr) (k : Expr → MetaM Bool) : MetaM Bool := do
  if e.isHeadBetaTarget then conclusion e.headBeta k
  else if let some (a, b) := e.and? then return (← conclusion a k) && (← conclusion b k)
  else if e.isForall then forallTelescope e fun _ b => conclusion b k
  else if e.isLet then conclusion (e.letBody!.instantiate1 e.letValue!) k
  else if e.isAppOf ``Exists then lambdaBoundedTelescope e.appArg! 1 fun _ b => conclusion b k
  else if e.isAppOf ``call then k e
  else conclusion (← unfoldDefinition e).headBeta k

def subterms (e : Expr) (p : Expr → Bool) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  e.forEach fun s => do if p s then found.modify (·.push s)
  found.get

/-- The entries of a list. -/
partial def entries (e : Expr) : MetaM (List Expr) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.cons 3 then return (← whnfD e.appFn!.appArg!) :: (← entries e.appArg!)
  else if e.isAppOfArity ``List.nil 1 then return [] else throwError "{e} is not a list"

/-- The claim is about `code` and has a frame of `k` bytes. -/
def framed (claim : Name) (code : Expr) (k : Nat) : MetaM Bool :=
  conclusion (mkConst claim) fun e => do
    let #[c, mc, _, sp, _, _, ws, _, post] := e.getAppArgs | return false
    let low ← mkAppM ``HSub.hSub #[sp, ← mkAppM ``BitVec.ofNat #[toExpr 64, toExpr k]]
    let lists := (← subterms post (·.isAppOfArity ``inbounds 3)).toList.flatMap fun s =>
      [s.appFn!.appArg!, s.appArg!]
    let mut frames := 0
    for r in ← (ws :: lists).flatMapM entries do
      unless r.containsFVar sp.fvarId! do continue
      let (base, size) := (r.appFn!.appArg!, r.appArg!)
      if (← isDefEq base low) && (← isDefEq size (toExpr k)) then frames := frames + 1
      else unless base == sp && (← isDefEq size (← mkAppM ``Convention.pop #[c])) do return false
    return (frames > 0 || k == 0) && mc == code

run_meta do
  let mut count : Nat := 0
  for (held, ci) in (← getEnv).constants.map₁.toList do
    let .str arch name := held | continue
    unless arch.getPrefix == `FrodoAsm.Challenge && name.endsWith "_STACK" do continue
    let some k := ci.value!.appArg!.nat? | throwError "{held} has no number"
    let code := ci.value!.appFn!.appArg!
    for kind in ["CORRECT", "SAFE", "CONTRACT"] do
      let claim := arch.str (name.replace "STACK" kind)
      unless ← framed claim code k do throwError "{claim} does not have the frame of {held}"
      -- The test refuses another size.
      if ← framed claim code (k + 16) then throwError "{claim} has two sizes of frame"
      count := count + 1
  if count == 0 then throwError "no claim"
  logInfo m!"{count} claims"
