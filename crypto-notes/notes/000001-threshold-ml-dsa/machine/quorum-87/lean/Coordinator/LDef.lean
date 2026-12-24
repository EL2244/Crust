import Coordinator.Ledger
import Moulin.JFaceDef
/-! A process of the batch with the coordinator's record and the replay. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
noncomputable section
variable (o : Ops) (c : Lot) (B : Ledger) (P : SP)
def ledgerAt (xs : List Bytes) : Option Ledger := xs.foldl (fun b x => b.bind (note o c · x)) (some {})
def entryAt (n : Nat) : Entry := if n = 0 then .first else .step
/-- x is the record of y, the reply to round n + 1. -/
def Noted (n : Nat) (y x : Bytes) : Prop := if n = 0 then x = y else ∃ v u rc, ComOk v ∧ y = encC v ++ u ++ rc ∧
  x = encC v ++ .replicate 24 0 ++ rc ∧ rc.length = 64 * (if n < 18 then c.R.places else c.R.S).length
/-- The living process P of the task has sent message B.round, or is ready (21). -/
structure Follows : Prop where
  task : P.hd = c.hd ∧ P.name = some c.x.name ∧ c.hd.kind = .batch ∧ c.hd.kh = some c.x.key ∧ c.R.places.Pairwise (· < ·)
  inv : SInv c.U P
  live : P.dead = false ∧ P.t.dead P.i = false
  round : P.round = min B.round 20 ∧ 1 ≤ B.round ∧ (B.round = 1 ↔ P.rid = none) ∧ ∀ cs, P.cs = some cs → B.round = cs.length + 2
  ids : 2 ≤ B.round → P.rid = some B.rid ∧ P.th = B.ths B.round ∧ c.nonce B P.i = P.nonce
  w : ∀ a t, a < 32 → t < 2048 → let A := o.E.xa c.x.key.ρ; let cs := P.cs.getD ((P.t.tr P.i).map (·.com))
    (8 ≤ B.round → B.round ≤ 20 → B.w (2048 * a + t) = wpub A c.R cs a t) ∧ (B.round = 21 → B.ok = true ∧ B.w (2048 * a + t) = wFull A c.R cs P.wh a t)
/-- What a line from the start keeps: the pair keys of the stored share, and the secrets of the run. -/
structure Keeps (x : File) : Prop where
  pk : P.pk = x.pk ∧ ∀ j ∈ c.R.places, j ≠ P.i → Octs 64 (P.pk j)
  om : P.ω.1 = zeroOm.1 ∧ P.ω.2.1 = zeroOm.2.1 ∧ (P.round ≤ 2 → P.ω = zeroOm)
  run : ∀ rid, P.rid = some rid → P.rk.map (·.1) = c.R.places.filter (· ≠ P.i) ∧ (∀ y ∈ P.seeds ++ P.rk.map (·.2), Octs 64 y) ∧
    P.t.join P.i = some ⟨fun _ => true, fetch o c.R P.i rid P.pk P.rk, P.share⟩
/-- The sum x, or the tags, meet those of P on the hash y only if they are the true ones. -/
def CalmS (y : Y) (w : Bool) (G : List Place) (x : Bytes) : Prop :=
  (o.ro (.key x (.stream y P.i w))).take 64 = (o.ro (.key (sumKey o P y w G) (.stream y P.i w))).take 64 → x = sumKey o P y w G
def CalmT (y : Y) (w : Bool) (G : List Place) (tags : Bytes) : Prop := CalmS o P y w G (tagSum G.length tags) ∧ ∀ (u : Nat) j, G[u]? = some j →
  let t := derive o (P.pk j) (.vtag j P.i y w)
  (o.ro (.key (cut tags (64 * u) 64) (.thash y j P.i))).take 64 = (o.ro (.key t (.thash y j P.i))).take 64 → cut tags (64 * u) 64 = t
/-- The replay is that of P. -/
def Twin (Y : Rerun) : Prop := Y.i = P.i ∧ Y.seeds = P.seeds ∧ Y.rk = P.rk ∧ Y.ω = P.ω ∧ Y.tr = P.t.tr P.i
/-- As Line.bound and Line.core. -/
def boundOf (i : Place) : Nat := 192 * (c.R.places.length - 1 + c.seedNo i)
def coreOf (i : Place) (n : Nat) (a : Bytes) : Bytes := if n = 2 then a.take (a.length - boundOf c i) else
  (a.take (a.length - if n ∈ [3, 11, 17] then 32 * (c.R.S.filter (· ≠ i)).length else 0)).drop (64 * (c.R.places.length - 1))
end
end Threshold.Moulin.Out.L
