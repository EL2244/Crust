import LedgerRules.BuiltSlotLaws
import LedgerRules.PartlessNode
import Lean
/-! The split tag. A core without reads on the split slot hQuads IS the core on hQuad under the hash that returns ka(mk) for mk and calls fin for nf. Tags ka, fin and 1000 up are free. -/
namespace LedgerRules.ChainCircuits.SplitTagCore
open List
variable {W : Type}
def free (t : Nat) : Bool := t == DomainTagNumber.ka || t == DomainTagNumber.fin || Nat.ble 1000 t
/-- sp: split; φ: the hash on the free tags -/
def pat [DecidableEq W] (o : Ops W) (sp : Bool) (φ : Nat → List W → W) : Ops W := { o with H := fun t xs => (bif free t then φ t xs else
  bif sp && t == DomainTagNumber.mk then o.H DomainTagNumber.ka [o.H t xs] else bif sp && t == DomainTagNumber.nf then (match xs with | [m, z, j] => if z = o.num 0 then o.H DomainTagNumber.fin [m, j] else o.H t xs | _ => o.H t xs) else o.H t xs) }
def hS (sp : Bool) (P : Par) (two : Bool) (d m R : Nat) : Hist := { hQuad P two sp d m R with Nf := fun A mk j => finOf A P sp (kaOf A sp mk) j }
@[reducible] def nrmP (Q : Par) : Par := { Q with vt := .empty, off := fun _ => false }
open Lean in
partial def uses (env : Environment) (stop : Array Lean.Name) (c : Lean.Name) : StateM (NameMap Bool) Bool := do
  if stop.contains c then return true
  if let some b := (← get).find? c then return b
  modify (·.insert c false)
  let some (.defnInfo i) := env.find? c | return false
  if !(`LedgerRules.ChainCircuits).isPrefixOf c || [``hS, ``hQuad].contains c then return false
  let b ← i.value.getUsedConstants.anyM (uses env stop)
  modify (·.insert c b); return b
open Lean Meta Elab Tactic in
/-- unfolds the definitions that lead to the listed ones; the kernel checks the step -/
elab "open_all " l:ident* : tactic => do
  let g ← getMainGoal
  let stop ← l.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let env ← getEnv
  let r ← IO.mkRef ({} : NameMap Bool)
  let a ← Core.transform (← instantiateMVars (← g.getType)) (pre := fun e => do
    let e := e.headBeta
    let .const c us := e.getAppFn | return .continue e
    if stop.contains c then return .continue e
    let (b, s) := (uses env stop c).run (← r.get); r.set s
    unless b do return .continue e
    return .visit ((← instantiateValueLevelParams (← getConstInfo c) us).beta e.getAppArgs))
  replaceMainGoal [← g.replaceTargetDefEq (← zetaReduce a)]
open Lean Meta Elab Tactic in
/-- rewrites by head symbol; the kernel checks the step -/
elab "krw " e:term : tactic => withMainContext do
  let g ← getMainGoal; let e ← elabTerm e none
  let some (α, a, b) := (← instantiateMVars (← inferType e)).eq? | failure
  let t ← instantiateMVars (← g.getType)
  let mo ← withLocalDeclD `z α fun z => mkLambdaFVars #[z] (t.replace fun x =>
    if x.getAppFn == a.getAppFn && x.getAppNumArgs == a.getAppNumArgs && (x.find? (·.isConstOf ``pat)).isSome then some z else none)
  let k ← mkFreshExprSyntheticOpaqueMVar (mo.beta #[b])
  g.assign (mkAppN (mkConst ``Eq.subst [← getLevel α]) #[α, mo, b, a, ← mkEqSymm e, k])
  replaceMainGoal [k.mvarId!]
elab "krefl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, _, b) := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.eq? | failure
  g.assign (← Lean.Meta.mkEqRefl b)
variable [DecidableEq W] {o : Ops W} {sp : Bool} {φ} {d m R : Nat} {two : Bool} {Q : Par}
local notation "P" => nrmP Q
local notation "o'" => pat o sp φ
local notation "HU" => hQuad P two false d m R
local notation "HT" => hS sp P two d m R
def κ (o : Ops W) (sp : Bool) (p : Bool × W × U) : Bool × W × U := (p.1, kaOf (val o) sp p.2.1, p.2.2)
theorem fin (k j) : finOf (val o') P false k j = finOf (val o) P sp k j := by cases sp; rfl; exact if_pos rfl
theorem mk (a b c e) : mkOf (val o') P a b c e = kaOf (val o) sp (mkOf (val o) P a b c e) := by cases sp <;> rfl
theorem row (c r) : rowQuad (val o') P false d c r = rowQuad (val o) P sp d c r := by
  unfold rowQuad; rw [fin]; cases sp <;> exact congrArg₂ (· ++ ·) rfl (flatMap_congr fun l _ => by cases l <;> rfl)
theorem runs (hr) : ∀ rs lv pv k, runsQuad (val o') P false d hr lv pv k rs = runsQuad (val o) P sp d hr lv pv k rs
  | [], _, _, _ => rfl
  | _ :: rs, _, _, _ => by rw [runsQuad, runsQuad, row, runs hr rs]; rfl
theorem chk (hr x ps rs) : (HU).chk (val o') hr x (ps.map (κ o sp)) rs = (HT).chk (val o) hr x ps rs := by
  show chkQuad _ _ _ _ _ _ _ _ _ _ = chkQuad _ _ _ _ _ _ _ _ _ _
  unfold chkQuad innerQuad outerQuad; rw [runs, zip_map_left, flatMap_map]; rfl
theorem aux : chQuad o' two = chQuad o two ∧ mkRowQuad o' = mkRowQuad o ∧ sortW o' = sortW o := by cases sp <;> refine ⟨?_, ?_, ?_⟩ <;> krefl
theorem run {fs ka b j} : ∀ n go, runQuad o' P two false d m fs ka b j go n = runQuad o P two sp d m fs ka b j go n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => intro go; cases n with
    | zero => rw [runQuad, runQuad]
    | succ w => rw [runQuad, runQuad, ih _ (by unfold nxt; split <;> omega), fin, aux.1, (aux (two := two)).2.1, (aux (two := two)).2.2]; rfl
theorem pool {fs n} : ∀ ys, poolQuad o' P two false d m fs n (map (Prod.map (κ o sp) id) ys) = poolQuad o P two sp d m fs n ys
  | [] => rfl | y :: ys => by rw [map_cons, poolQuad, poolQuad, pool ys, run]; rfl
theorem bld (vs ps) : (HU).build o' vs (ps.map (κ o sp)) = (HT).build o vs ps := by
  have : ∀ n, portQuad o' two false n (ps.map (κ o sp)) = portQuad o two sp n ps := fun n => funext fun j => by unfold portQuad; rw [getElem?_map]; cases ps[j]? <;> rfl
  show buildQuad _ _ _ _ _ _ _ _ _ _ = buildQuad _ _ _ _ _ _ _ _ _ _
  unfold buildQuad; rw [this, zipIdx_map, pool, map_map]; rfl
theorem key (e) (p : Pos W U Bool) : p.key (val o') P e = κ o sp (p.key (val o) P e) := by cases sp <;> rfl
theorem nf : (HU).Nf (val o') = finOf (val o) P sp := funext fun _ => funext fun _ => fin ..
theorem dy : desc (val o') P = desc (val o) P ∧ Pos.y (val o') P = Pos.y (val o) P :=
  ⟨by funext b; cases b <;> cases sp <;> rfl, by funext r ⟨b, _, _, _, _, _, _, _, _, _, _⟩; cases b <;> cases sp <;> rfl⟩
theorem gs : Pos.g0 (val o') P HU = Pos.g0 (val o) P HT ∧ Pos.g1 (val o') P HU = Pos.g1 (val o) P HT := by
  constructor <;> open_all Pos.y <;> rw [nf, dy.2] <;> cases sp <;> krefl
theorem v : V (val o') P HU = V (val o) P HT := by
  funext x w; unfold V; refine congrArg₂ _ ?_ ?_
  · open_all Pos.g0 Pos.g1 Pos.y desc; rw [gs.1, gs.2, dy.1, dy.2]; cases sp <;> krefl
  · rw [← chk (φ := φ), map_map]; simp only [key]; rfl
theorem cell : Cell.link o' P = Cell.link o P ∧ Cell.pos o' P = Cell.pos o P := by
  constructor <;> open_all Pos.y desc <;> first | rw [dy.1] | rw [dy.2]
  all_goals cases sp <;> krefl
theorem wits (p : Plan W) (nk an fd vs sg) : p.wits o' P nk an fd ((HU).build o' vs) sg = p.wits o P nk an fd ((HT).build o vs) sg := by
  have : ∀ l : List (Pos W U Bool), ∀ e, (HU).build o' vs (l.map (·.key (val o') P e)) = (HT).build o vs (l.map (·.key (val o) P e)) := fun l e => by
    rw [← bld (φ := φ), map_map]; simp only [key]; rfl
  unfold Plan.wits; dsimp only; simp only [this]; rw [cell.1, cell.2]; cases sp <;> krefl
theorem rel : LedgerRules.ChainCircuits.R o' P HU box = LedgerRules.ChainCircuits.R o P HT box := by open_all V; rw [v]; cases sp <;> krefl
theorem body : Plan.body o' P HU = Plan.body o P HT := by open_all Pos.g0 Pos.g1; rw [gs.1, gs.2]; cases sp <;> krefl
theorem live {X} (a : Arch W X) (k) : a.live o' P HU (kaOf (val o) sp k) = a.live o P HT k := by unfold Arch.live; rw [nf]; rfl
theorem prv {X} : prove (X := X) o' P HU = prove o P HT := by
  funext a nk p sg fee n; unfold prove proveWith; simp only [wits, key, κ, live]; rw [rel, body]; cases sp <;> krefl
theorem sgn : sign o' P box = sign o P box := by open_all Cell.link desc; rw [cell.1, dy.1]; cases sp <;> krefl
theorem cls : Draft.close o' P box = Draft.close o P box := by open_all Cell.link; rw [cell.1]; cases sp <;> krefl
theorem mvs : moves o' P = moves o P := by open_all Pos.y; rw [dy.2]; cases sp <;> krefl
theorem acc {X} : accept (X := X) o' P HU = accept o P HT := by
  funext a k n; unfold accept PK.mkk; rw [mk, live]; cases sp <;> krefl
theorem drf {X} : (fun a : Arch W X => draft o' P (a.live o' P HU)) = fun a => draft o P (a.live o P HT) := by
  funext a; rw [← funext (live (φ := φ) a)]; generalize a.live o' P HU = z; cases sp <;> krefl
theorem app : apply o' P HU = apply o P HT := by cases sp <;> krefl
theorem arc : arch o' P HU = arch o P HT := by cases sp <;> krefl
theorem sto {X} : Arch.store (X := X) o' P HU = Arch.store o P HT := by cases sp <;> krefl
theorem core_eq [Stream] (em) : nodeB P HU em W o' = nodeB P HT em W o := by
  have e := congrArg (fun z : Arch W (Win W × Ch W) → _ => ({ nodeB P HU em W o' with part := fun ks _ ch q co =>
    ((z (arch o' P HU ch) ks ((ch.length - 1) / Par.E P) q (co 0)).bind fun d : Draft W => d.close o' P box (fun _ => 0) (.range d.acts.length)).map (·, (), ()) } : Core W)) (@drf W _ o sp φ d m R two Q _)
  refine Eq.trans e ?_
  open_all prove; krw @rel W _ o sp φ d m R two Q; krw @sgn W _ o sp φ Q; krw @cls W _ o sp φ Q; krw @mvs W _ o sp φ Q
  krw @prv W _ o sp φ d m R two Q (Win W × Ch W); krw @acc W _ o sp φ d m R two Q (Win W × Ch W); cases sp <;> krefl
end LedgerRules.ChainCircuits.SplitTagCore
#print axioms LedgerRules.ChainCircuits.SplitTagCore.core_eq
