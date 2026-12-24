import Base.Prog

namespace Comp
open Skel Skel.Prog

structure Res (H B A C : Type) : Type 1 where
  σ : Type
  init : Dist σ
  hon : Step σ H B
  adv : Step σ A C

/-- The code of the honest parties. hon answers a call from above, net answers an activation by the adversary (a delivered
message). Both call only the honest interface (H, B) of the resource below. -/
structure Proto (H' B' N D H B : Type) : Type 1 where
  τ : Type
  t0 : τ
  hon : τ → H' → Prog H B (B' × τ)
  net : τ → N → Prog H B (D × τ)

/-- A simulator answers the calls (A', C') through the adversary's interface (A, C) of the resource below. -/
structure Simu (A' C' A C : Type) : Type 1 where
  τ : Type
  t0 : τ
  step : τ → A' → Prog A C (C' × τ)

variable {H B A C H' B' N D A' C' A'' C'' H₂ B₂ A₂ C₂ α : Type}

@[reducible] def Res.sys (R : Res H B A C) : Sys (H ⊕ A) (B ⊕ C) where
  σ := R.σ
  init := R.init
  step s q := match q with
    | .inl h => (R.hon s h).map fun r => (.inl r.1, r.2)
    | .inr a => (R.adv s a).map fun r => (.inr r.1, r.2)

@[reducible] def Proto.on (π : Proto H' B' N D H B) (R : Res H B A C) : Res H' B' (N ⊕ A) (D ⊕ C) where
  σ := π.τ × R.σ
  init := R.init.map fun s => (π.t0, s)
  hon := wrap π.hon R.hon
  adv s q := match q with
    | .inl n => (wrap π.net R.hon s n).map fun r => (.inl r.1, r.2)
    | .inr a => (R.adv s.2 a).map fun r => (.inr r.1, (s.1, r.2))

@[reducible] def Simu.on (S : Simu A' C' A C) (R : Res H B A C) : Res H B A' C' where
  σ := S.τ × R.σ
  init := R.init.map fun s => (S.t0, s)
  hon s h := (R.hon s.2 h).map fun r => (r.1, (s.1, r.2))
  adv := wrap S.step R.adv

/-- Two resources side by side, with independent states. -/
@[reducible] def Res.par (R : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) : Res (H ⊕ H₂) (B ⊕ B₂) (A ⊕ A₂) (C ⊕ C₂) where
  σ := R.σ × Q.σ
  init := R.init.bind fun s => Q.init.map fun t => (s, t)
  hon s q := match q with
    | .inl h => (R.hon s.1 h).map fun r => (.inl r.1, (r.2, s.2))
    | .inr h => (Q.hon s.2 h).map fun r => (.inr r.1, (s.1, r.2))
  adv s q := match q with
    | .inl a => (R.adv s.1 a).map fun r => (.inl r.1, (r.2, s.2))
    | .inr a => (Q.adv s.2 a).map fun r => (.inr r.1, (s.1, r.2))

/-- R ≤δ R'. -/
def Le (δ : Rat) (R R' : Res H B A C) : Prop := SysClose δ R.sys R'.sys

/-- R realizes I with the simulator S and the error δ. -/
def Realizes (δ : Rat) (R : Res H B A' C') (S : Simu A' C' A C) (I : Res H B A C) : Prop := Le δ R (S.on I)

def inL {Q A Q₂ A₂ α : Type} : Prog Q A α → Prog (Q ⊕ Q₂) (A ⊕ A₂) α
  | .ret x => .ret x
  | .ask q k => .ask (.inl q) fun a => match a with | .inl y => inL (k y) | .inr _ => Prog.fail
  | .coin d k => .coin d fun b => inL (k b)
def inR {Q A Q₂ A₂ α : Type} : Prog Q₂ A₂ α → Prog (Q ⊕ Q₂) (A ⊕ A₂) α
  | .ret x => .ret x
  | .ask q k => .ask (.inr q) fun a => match a with | .inr y => inR (k y) | .inl _ => Prog.fail
  | .coin d k => .coin d fun b => inR (k b)
/-- One call. -/
def call {Q A : Type} (q : Q) : Prog Q A A := .ask q .ret

/-- Pass every call. -/
def Simu.id (A C : Type) : Simu A C A C := ⟨Unit, (), fun _ a => (call a).map fun c => (c, ())⟩
/-- S on the right summand, the left summand (N, D) passed on. -/
def Simu.right (S : Simu A' C' A C) (N D : Type) : Simu (N ⊕ A') (D ⊕ C') (N ⊕ A) (D ⊕ C) where
  τ := S.τ
  t0 := S.t0
  step t q := match q with
    | .inl n => (inL (call n)).map fun d => (.inl d, t)
    | .inr a => (inR (S.step t a)).map fun r => (.inr r.1, r.2)
/-- S on the left summand, the right summand passed on. -/
def Simu.left (S : Simu A' C' A C) (N D : Type) : Simu (A' ⊕ N) (C' ⊕ D) (A ⊕ N) (C ⊕ D) where
  τ := S.τ
  t0 := S.t0
  step t q := match q with
    | .inl a => (inL (S.step t a)).map fun r => (.inl r.1, r.2)
    | .inr n => (inR (call n)).map fun d => (.inr d, t)
/-- S on top of S₂. -/
def Simu.comp (S : Simu A'' C'' A' C') (S₂ : Simu A' C' A C) : Simu A'' C'' A C where
  τ := S.τ × S₂.τ
  t0 := (S.t0, S₂.t0)
  step t q := ((S.step t.1 q).via S₂.step t.2).map fun r => (r.1.1, (r.1.2, r.2))
/-- The distinguisher T with the simulator S inside. -/
def Simu.absorb (S : Simu A' C' A C) (T : Prog (H ⊕ A') (B ⊕ C') α) : Prog (H ⊕ A) (B ⊕ C) α :=
  (T.via (fun (t : S.τ) q => match q with
    | .inl h => (inL (call h)).map fun b => (.inl b, t)
    | .inr a => (inR (S.step t a)).map fun r => (.inr r.1, r.2)) S.t0).map Prod.fst

end Comp
