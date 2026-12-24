import Freshet.Dealing.Proof.RealLazy.Rel
/-! # The real game and the lazy game, each with its deal in one order

Two games that differ from the real and the lazy game only in the order of reads and draws at an honest deal.

* The real game *ahead* (`aheadHost`) first reads the dealer's points in a fixed order (`prefetch`), and then deals.
* The *eager* game (`eagerHost`) reads the dealer's hidden points first, draws the rest of its coins, the commitments, the
  pads of listed openings and the roots of honest links as the real oracles would give them, and sends what the real
  dealer would send (`eagerSent`). At every fixed oracle its deal has the lazy game's law (`DealLaw`). -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-! ## Coins from their hidden part and the rest -/
/-- A dealer's coins apart from the seeds, the master and the rows' values at 0: the coefficients of the seeds and of the
openings, the extra values, the master's coefficients, the rows' coefficients of degree 1 to `f`, and the masks. -/
abbrev Rest (G : Setting) :=
  (Lot G → Fin G.f → Op) × (Lot G → Fin G.f → Op) × (Lot G → Fin G.f → Share G) × (Fin G.f → Op) ×
    (Fin G.V → Fin 4 → Fin G.f → G.F) × (Fin G.reps → Fq × (Fin G.f → Fq)) × (Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq))
/-- The law of the rest: uniform, part by part. -/
def restLaw (G : Setting) : PMF (Rest G) :=
  do pure (← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _)
/-- The coins with seeds `σ`, master `m`, rows' values `r0` at 0, and the rest `x`. -/
def merge (σ : Lot G → Op) (m : Op) (r0 : Fin G.V → Fin 4 → G.F) (x : Rest G) : Coins G :=
  ⟨fun a => (σ a, x.1 a), x.2.1, x.2.2.1, (m, x.2.2.2.1), fun v k => Fin.cons (r0 v k) (x.2.2.2.2.1 v k),
    x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩

/-! ## What the dealer sends -/
/-- The bodies and the listed openings, from the lots `y`, the commitments `o` and the pads `pl`. -/
def bodiesOf (A : Mat) (y : Lot G → G.Bits × Op) (o : Lot G → Dig × RangeKeys.Cover G.toSetting) (b : Lot G) :
    RangeKeys.Cover G.toSetting := RangeKeys.content (G := G.toSetting) A b (G.shape b (y b).1) + (o b).2
def listedOf (y : Lot G → G.Bits × Op) (pl : Lot G → Op) (b : Lot G) : Op := if b.val < G.ks then 0 else (y b).2 + pl b
/-- The reads at the end of a deal, at shared points alone: the roots of links to corrupt parties (those of honest links
are given, `rt`), the header digest and the weights. The result is what the dealer sends. -/
def finish (A : Mat) (κ : Fin G.U) (l : Party G) (c : Coins G) (salts : Party G → Fin 32 → Fin 256)
    (y : Lot G → G.Bits × Op) (o : Lot G → Dig × RangeKeys.Cover G.toSetting) (pl : Lot G → Op) (rt : Party G → Dig) :
    O G (Sent G) := do
  let roots ← each G.N fun j =>
    if j ∈ G.C then read (.root κ l j (salts j) (fullHold c y j) (c.maskAt j)) else pure (rt j)
  let hd ← read (.header κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl, []) roots)
  let w ← read (.weights κ l hd)
  pure ⟨fun b => (o b).1, bodiesOf A y o, listedOf y pl, roots, fun j => fullHold c y j, fun j => c.maskAt j, hd, w,
    fun j => (fullHold c y j).scores w (c.maskAt j)⟩
/-- The real dealer's reads, in order: coins, salts, lots, commitments, pads of listed openings, roots of honest links,
and the end. -/
def prefetch (A : Mat) (κ : Fin G.U) (l : Party G) : O G (Sent G) := do
  let c ← read (.coins κ l)
  let salts ← each G.N fun j => read (.salt κ l j)
  let y ← each G.Λ fun b => read (.draw (κ, l, b) (c.seed b).1)
  let o ← each G.Λ fun b => read (.commit (κ, l, b) (y b).2)
  let pl ← each G.Λ fun b => if b.val < G.ks then pure 0 else read (.list κ l c.master.1 b)
  let rt ← each G.N fun j => if j ∈ G.C then pure 0 else read (.root κ l j (salts j) (fullHold c y j) (c.maskAt j))
  finish A κ l c salts y o pl rt
/-- The eager dealer's coins: the hidden values from their points, and the rest drawn. -/
def eagerCoins (κ : Fin G.U) (l : Party G) : O G (Coins G) := do
  let c' ← read (.coins κ l)
  let σ ← each G.Λ fun b => read (.list κ l 0 b)
  let m ← (if h : 0 < G.Λ then read (.list κ l 1 ⟨0, h⟩) else sample (unif Op) : O G Op)
  let x ← sample (restLaw G)
  pure (merge σ m (fun v k => c'.rows v k 0) x)
/-- **What the eager dealer sends**: the real dealer's message, with the lots from their hidden points, and with the
commitments, the pads and the roots of honest links drawn. -/
def eagerSent (A : Mat) (κ : Fin G.U) (l : Party G) : O G (Sent G) := do
  let c ← eagerCoins κ l
  let salts ← each G.N fun j => read (.salt κ l j)
  let y ← each G.Λ fun b => read (.draw (κ, l, b) 0)
  let o ← sample (each G.Λ fun _ => unif (Dig × RangeKeys.Cover G.toSetting))
  let pl ← sample (each G.Λ fun b => if b.val < G.ks then PMF.pure 0 else unif Op)
  let rt ← sample (each G.N fun j => if j ∈ G.C then PMF.pure 0 else unif Dig)
  finish A κ l c salts y o pl rt
/-- The reply of a deal, from what was sent. -/
def outOf (snt : Sent G) : DealOut G :=
  ⟨snt.hd, snt.cm, snt.bodies, snt.listed, snt.roots, fun j => if h : j ∈ G.C then some (snt.held ⟨j, h⟩) else none,
    fun j => if h : j ∈ G.C then some (snt.masks ⟨j, h⟩) else none, snt.scores⟩
/-- The lazy game's state after dealer `l` sent `snt`. -/
def afterDeal (st : LState G) (κ : Fin G.U) (l : Party G) (snt : Sent G) : LState G :=
  { st with sent := update st.sent κ (update (st.sent κ) l (some snt)),
            s := { st.s with dealt := update st.s.dealt κ (update (st.s.dealt κ) l True) } }

/-! ## The hosts and the games -/
/-- The reads ahead of a move of the real game: those of an honest party's first deal. -/
def ahead (A : Mat) : Move G → State G → O G Unit
  | .ask κ l .deal, s => if l ∉ G.C ∧ ¬ s.dealt κ l then (fun _ => ()) <$> prefetch A κ l else pure ()
  | _, _ => pure ()
/-- The real game's host with its reads ahead. -/
def aheadHost (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (s : State G) : O G (x.Reply × State G) :=
  ahead a.2 x s >>= fun _ => (host a x s).via (below sk)
/-- The eager game's host. -/
def eagerHost (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Move G) → LState G → O G (x.Reply × LState G)
  | .ask κ l .deal, st => if l ∉ G.C ∧ ¬ st.s.dealt κ l then
      (fun snt => (some (outOf snt), afterDeal st κ l snt)) <$> eagerSent a.2 κ l
    else pure (none, st)
  | x, st => lHost a sk x st
/-- The eager game's host, with the trace. -/
def eagerHostT (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G × Trace G) :
    O G (x.Reply × LState G × Trace G) :=
  (fun r => (r.1, r.2, st.2 ++ [⟨x, r.1⟩])) <$> eagerHost a sk x st.1
/-- A run of the real game with its reads ahead. -/
def aheadPlay (a : Rho × Mat) (𝒜 : Adversary G) : O G (Ending G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via fun x => read (.h x); let pub := fun i => (k i).1
  let r ← (𝒜 (a, pub)).serve (aheadHost a fun i => (k i).2) .empty
  pure ⟨a, pub, r.1, ← passes a pub r.1, r.2⟩
/-- A run of the eager game, with its trace. -/
def eagerPlayT (a : Rho × Mat) (𝒜 : Adversary G) : O G (LEndingT G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via fun x => read (.h x); let pub := fun i => (k i).1
  let r ← (𝒜 (a, pub)).serve (eagerHostT a fun i => (k i).2) (.empty, [])
  pure ⟨⟨a, pub, r.1, ← passes a pub r.1, r.2.1.s⟩, r.2.2, r.2.1⟩
end Freshet.Dealing.RealLazy
