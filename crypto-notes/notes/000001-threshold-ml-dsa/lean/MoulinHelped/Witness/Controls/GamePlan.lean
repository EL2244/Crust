import MoulinHelped.Witness.Controls.GameSpec
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open scoped ENNReal

def P0 : Plan := ⟨0, 0, 180224, 262144, 1, 180224,
  fun _ _ => .done ⟨fun _ => none, fun x k => if x = .keyMask ∧ k = 0 then cell true 0 else 0⟩⟩
def ρ0 {G : Setup} : Task G → Plan := fun _ => P0
def Fits0 : Prop := ∀ G : Setup, (∀ ρ, #(G.members ρ) ≤ 128) → Fitting (G := G) ρ0

def U4 (G : Setup) : Above G where
  σ := Option Fp × Bool
  takes _ _ _ := true
  enter e s := PMF.pure (.quiet, (if s.1.isNone ∧ e.transcript.task.receivers = ∅ then some (e.out .keyMask 0).1 else s.1, s.2))
  after x s := match x with
    | .ora z => (Ora.law z).map (·, s)
    | .look => PMF.pure (([], [], []), s)
    | .next .. => PMF.pure (.quiet, s)
    | .sign .. => PMF.pure (.quiet, s)
    | .fastSign .. => PMF.pure (.quiet, s)
    | .fastNext .. => PMF.pure (.quiet, s)
    | .peek .. => PMF.pure (.other, s)
  lose s := (s.1, true)
  Lost s := s.2 = true
def pay4 (G : Setup) : Pay (U4 G) Fp := fun a s => if s.2 = false ∧ s.1 = some a then 1 else 0
def Above4 : Prop := ∀ G : Setup, (U4 G).Ok (pay4 G)

def G4 : Setup := ⟨3, 1, 1, 0, 0, 0, {1, 2}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
def i4 : Party G4 := ⟨0, by decide⟩
def t4 : Task G4 := .keygen 0
def p0 : Private G4 := ⟨fun _ => none, 0, ∅⟩
def r1 : Broadcast G4 := { nonces := fun j => if j = i4 then .inl 0 else .inr 0 }
def entryOf : Response G4 → Vals | .sent b => b.entry i4 | _ => 0
def line (s : Response G4) : Broadcast G4 := { list := fun j => ((G4.point j : Twin) * (G4.point i4 : Twin)⁻¹) • entryOf s }
def lines : ℕ → Response G4 → Prog (Move G4) Move.Reply Fp
  | 0, _ => .ret 0
  | n + 1, s => .ask (.reply 0 (line s) p0) fun s' => lines n s'
def A4 : Prog (Move G4) Move.Reply Fp := .ask (.start i4 t4) fun _ => .ask (.reply 0 r1 p0) fun s => lines 9 s
def Admits4 : Prop := okC true G4 ∧ ¬ G4.Ok
end MoulinHelped.Ablation.Game
