import Fastp.Funs
import Fastp.Funs2
/-! Compares each definition as Aeneas's do elaborates it with what Lean's own do gives (Funs2, see elab.sh); five, named below, are left to cosim.sh. -/
open Lean Elab Command Meta Aeneas.Std

theorem push {α β} (c : Prop) [Decidable c] (a b : Result α) (k : α → Result β) : (ite c a b >>= k) = ite c (a >>= k) (b >>= k) := by split <;> rfl
theorem assoc {α β γ} (x : Result α) (f : α → Result β) (g : β → Result γ) : x >>= f >>= g = x >>= fun a => f a >>= g := bind_assoc x f g
theorem okb {α β} (x : α) (f : α → Result β) : Result.ok x >>= f = f x := pure_bind x f
theorem failb {α β} (e) (f : α → Result β) : Result.fail e >>= f = Result.fail e := by simp

def plain (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do
  let .const n _ := e.getAppFn | return .continue
  unless (← isMatcher n) || n == ``uncurry do return .continue
  let some v := (← getEnv).find? n | return .continue
  return .visit ((v.instantiateValueLevelParams! e.getAppFn.constLevels!).beta e.getAppArgs))
def norm (e : Expr) : MetaM Expr := do
  let th ← [``push, ``assoc, ``okb, ``failb].foldlM (fun (t : SimpTheorems) n => t.addConst n) {}
  return (← simp (← plain e) (← Simp.mkContext { maxSteps := 10000000 } #[th] (← getSimpCongrTheorems))).1.expr

elab "#compare" : command => liftTermElabM do
  let env ← getEnv
  let top (n : Name) := (`fastq).isPrefixOf n && !n.isInternalDetail && (env.find? n).any (· matches .defnInfo _)
  let other (n : Name) := n.replacePrefix `fastq `fastp
  let all := env.constants.fold (init := #[]) fun l n _ => if top n then l.push n else l
  let bad ← all.filterM fun q => do
    let (some a, some b) := (env.find? q, env.find? (other q)) | return true
    let v := a.value!.replace fun | .const n l => if top n then some (.const (other n) l) else none | _ => none
    let same (t) (f : Expr → MetaM Expr) := tryCatchRuntimeEx (withCurrHeartbeats <| withTransparency t do isDefEq (← f v) (← f b.value!)) fun _ => pure false
    return !(← same .instances plain <||> same .instances norm <||> same .default plain)
  logInfo s!"{all.size} definitions, not shown equal: {bad.toList}"
  unless bad.all ([`fastq.ifma.pick, `fastq.field.Field.choose, `fastq.field.Field.sums, `fastq.field.Field.routed, `fastq.curve.Shape.new].contains ·) && all.size > 1400 do throwError "differ: {bad}"

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
#compare
