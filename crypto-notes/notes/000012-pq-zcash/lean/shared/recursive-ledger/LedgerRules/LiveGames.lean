import LedgerRules.LiveGo
import LedgerRules.HonestPackSources
import LedgerRules.ReceiveGame
/-! The list of liveness games, the hash calls that their win conditions evaluate, and lemmas for the files that prove them. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)} {n : Node (core o P Hs low)} {t : Nat}
  {law : Law o P Hs}

def lively : List Game := [.spend, .burn, .receive, .survive, .roadblock, .reprove, .refork, .bump]
variable (E w G) in
/-- the calls that the win condition of g evaluates above node n -/
def gameC (S : SC o P Hs) (n : Node (core o P Hs low)) : Game → List (Safe.Call W)
  | .spend | .burn => w.credits.flatMap fun y => sweepC E w S n y.1 y.2.1
  | .receive => recvC E w S n
  | .survive | .roadblock => w.packL.flatMap fun k => chainC S ([k.1.pack] :: n.chain)
  | _ => w.planL.flatMap fun x => (range (x.1.req.cap + 1)).flatMap fun f => (range n.path.length).flatMap (stallC E w G S n x.2 x.1 f)
variable (E w G) in
def liveC (S : SC o P Hs) (g : Game) : List (Safe.Call W) :=
  runB S E w G ++ (wits w).flatMap (witC S) ++ w.nodes.flatMap fun n => gameC E w G S n g
/-- on words: Tmp fails only if a plan's throw-away seed, a hash value, is an account's seed -/
theorem tmp_of (c : Cx o P D) (ek : EnvOk o E) (i : Inv E w G) (k : ∀ a ∈ E.accts, auC o (E.seed a.1) ⊆ D)
    (h : ∀ r x, w.plan? r = some x → auC o (Plan.tmp x.plan) ⊆ D ∧ ∀ a ∈ E.accts, E.seed a.1 ≠ Plan.tmp x.plan) : Tmp E w :=
  fun r x g q a m e => by
    obtain ⟨_, _, _, _, _, _, _, _, B⟩ := ChainCircuits.plan_built c.ok i g
    rw [(B.au.resolve_left fun g => g.1 q).2.2.1, vkOf, ek.pub] at e
    have := (cons.inj (c.nc.args (k a m (.head _)) ((h r x g).1 (.head _)) e).2).1
    exact (h r x g).2 a m (cons.inj (c.nc.args (k a m (.tail _ (.head _))) ((h r x g).1 (.tail _ (.head _))) this).2).1
/-- on free terms a seed is no hash -/
theorem tmp_sym {lt accts roles} {low : Term → U} {w : World (core (symOps lt) P Hs low)} {G} (hP : P.Ok)
    (i : Inv (symEnv accts roles lt) w G) : Tmp (symEnv accts roles lt) w := fun _ x h q a _ e => by
  obtain ⟨_, _, _, _, _, _, _, _, B⟩ := plan_built hP i h
  obtain ⟨_, _, e1, y, e2⟩ := B.au.resolve_left fun g => g.1 q
  rw [e1, e2] at e
  cases e
variable {two : Bool} (hP : P.Ok) (hl : two = true → P.lag = 0)
theorem decl_hGap {R ho hn} : Decl (hGap_law o two hP R ho hn hl) :=
  let ⟨a, b, _, _, e⟩ := hGap_decl o two hP ho hn hl; ⟨a, b, fun x ps l c _ => e x ps l c, hP.room.2⟩
def callsL (P : Par) (two : Bool) (R : Nat) (g : Game) (W : Type) [DecidableEq W] (o : Ops W) (E : Env W)
    (ms : List (Move (design P two R W o))) : List (Safe.Call W) := match run E (World.start (design P two R W o)) ms with
  | none => []
  | some w => liveC E w (ghost E ms) (hGapsc o P two R) g
end LedgerRules.ChainCircuits
