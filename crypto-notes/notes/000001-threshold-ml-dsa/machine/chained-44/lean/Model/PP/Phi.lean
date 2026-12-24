import Model.PE.CoreDefs
import Model.LC.Coin
/-! The coins of an ideal batch as one finite type. -/
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Index (wordU fineW)
open E2E.PE (Nw)

/-- Signs by coefficient of each part (the outer sign last), bits of kits, masks, ŝ and uniform values, shares and draws of rounders. -/
abbrev ΦB (K f : Nat) := ((Fin 32768 → Fin 12 → Bool) × (Fin 32768 → Fin 14 → Bool)) × (Fin 80 → Fin 356 → Bool) ×
  (Fin 80 → Fin 2 → Fin 16291530649) × ((Fin 2048 → Fin 16291530649) × (Fin 262144 → Fin 16291530649)) ×
  (Fin K → Fin f → Fin 2048 → Fin 16291530649) × (Fin K → Fin (f + 1) → Fin 2048 → Fin 21 → Fin (2 ^ 128))
/-- A part on the signs σ j e. -/
def partOf (p : Lighter.Part) (σ : Nat → Nat → Bool) : Nat → Int :=
  p.mixed (fun j => if j < p.n then sgn (σ j p.signs) else 0) fun j => if j < p.n then p.entry (σ j) else 0
def tab2 {n m : Nat} (v : Fin n → Fin m → Bool) (j e : Nat) : Bool := if h : j < n then ofFin (v ⟨j, h⟩) false e else false
def kitOf (β : Nat → Bool) (r : Nat → Nat) : KitDraw := ⟨wordU β, fun s => if s < 2 then fineW β s else 0, fun s => if s < 2 then r s else 0⟩
def drawB (K f : Nat) (φ : ΦB K f) : BatchDraw where
  sh n := (ofFin φ.2.2.2.1.1 0 n).val
  ex n := (ofFin φ.2.2.2.1.2 0 n).val
  x := (partOf rowL.p1 (tab2 φ.1.1), partOf rowL.p2 (tab2 φ.1.2))
  dt a n := if h : a < K ∧ n < 2048 then
      (fun i => if hi : i < f + 1 then ditherL f n fun k => Sig.gauss gaussM (ofFin (φ.2.2.2.2.2 ⟨a, h.1⟩ ⟨i, hi⟩ ⟨n, h.2⟩) 0 k).val else 0,
       fun i => if hi : i < f then (φ.2.2.2.2.1 ⟨a, h.1⟩ ⟨i, hi⟩ ⟨n, h.2⟩).val else 0)
    else (fun _ => 0, fun _ => 0)
  nonceKit a := if h : a < 80 then kitOf (tab2 φ.2.1 a) fun s => (ofFin (φ.2.2.1 ⟨a, h⟩) 0 s).val else ⟨0, fun _ => 0, fun _ => 0⟩
noncomputable def secB (R : Par) (ω : Om) (t : RunSt) (cs : List Common) (a : Sec) (φ : ΦB R.K R.f) : Sec :=
  newB R.f R.K (fun x => (R.cand cs x).isSome) R.inX (R.xkn ω t cs a) (R.ykn ω t cs a) (drawB R.K R.f φ)
noncomputable def nwB (R : Par) : Nw (ΦB R.K R.f × (Ix → FP)) := fun ω t cs a φ => (secB R ω t cs a φ.1, fun _ => 0, φ.2)
def StLawB : Prop := ∀ K f, 1 ≤ f → f ≤ 63 → Skel.Dist.Eqv ((unifT (ΦB K f)).map (drawB K f)) (batchDraw f K)
end E2E.PP
