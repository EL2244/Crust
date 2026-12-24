import RobustTables.Proof.Ahead.Fixed
import RobustTables.Proof.Ahead.Diag

/-! # The real game on cells, with the salts of a lock from any source -/
noncomputable section
namespace RobustTables.Ahead.RealGame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) {τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ))

/-- The lock, for code `tb` that reads the tables, code `ks` that reads the keys and code `src` that gives the salts. -/
def lockBy {Z : Type} {Y : Z → Type} (tb : (z : X.Early) → Prog Z Y z.Val) (ks : Name → Prog Z Y X.Keys) (src : p.Party → Name → Prog Z Y Salt)
    (key : Key) (j : p.Party) (b : Name) (F : X.Front) (V : Vault p) : Prog Z Y (Option Dig × X.Front) :=
  if F.MayLock C j b then do
    let rows ← (X.leaves b j).mapM fun a => do
      let k ← ks a
      let m ← remake tb key.1.2 a j (claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask k j); let s ← src j a
      pure ((a, s, m), (← tb (.leaf a j s m) : Dig))
    let r : Dig ← tb (.root b j (rows.map (·.2)))
    pure (some r, { F.move j b .locked with formed := update F.formed j (rows.foldl (fun g x => update g x.1.1 x.1.2) (F.formed j)) })
  else pure (none, F)
/-- The real game on cells, with each salt read from its cell. -/
def salted (key : Key) : (x : Bytes ⊕ X.Move) → X.State × τ → Code X (Two (fun _ => Out) Firm.Move.Reply x × X.State × τ)
  | .inl z, s => (fun r => (r.1, s.1, r.2)) <$> sample (h z s.2)
  | .inr (.lock j b), s => (fun r => (r.1, (r.2, s.1.2), s.2)) <$> lockBy C C' table allKeys (fun j a => cell .salt (.salt j a)) key j b s.1.1 s.1.2.2
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> spread h false (move C C' Q key x s.1) s.2

/-- The salts may be read from cells, since a preparer locks once. -/
def Salts : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : X.Player α)
  (τ : Type) (h : (x : Bytes) → τ → PMF (Out × τ)) (t : τ), X.Fine C C' ε →
  lawWith h (closed ν (played C C' Q key A)) t = (drawn ν (A.serve (salted C C' Q h key) (({}, {}, {}), t))).map fun r => ((r.1, r.2.1), r.2.2)

end RobustTables.Ahead.RealGame
