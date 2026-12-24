import MoulinMajority.Counted.Combined
import MoulinMajority.Counted.Proof.Coordinator.Plan
import MoulinMajority.Counted.Proof.Forgery.Flat
open Cost MoulinMajority.Approvals MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Forgery
noncomputable section
namespace MoulinMajority.Counted.Combined
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (X)
open MoulinMajority.OnBytes (Play Question Aim End tested)
open MoulinMajority.Counted.Cheaters (noPlay noDuty gateBy probeL wiredPort)
variable {G : Setup} {α I' Q' α' : Type} {R' : Q' → Type} (z : ℕ → Search G) (k : Kit G)

def bytesOf (m n : ℕ) : Fin m → Fin 256 := fun i => .ofNat 256 (n / 256 ^ i.val)
def spread : (x : ByteMove G) → Prog (Forgery.Call G) Call.Reply x.Reply
  | .ora (.h y) => call (Call.h y) | .ora (.a rho) => call (Call.a rho)
  | .ora (.tie rid ω) => each 21 fun l => bytesOf 1280 <$> call (Call.g (label "tie") (tieBytes rid ω l))
  | .fn (.hash y) => call (Call.hash y) | .fn (.g w y) => bytesOf (2 ^ 25) <$> call (Call.g w y)
  | .fn (.prf key w y) => bytesOf (2 ^ 25) <$> call (Call.prf key w y)
  | .committee ρ d => call (Call.committee ρ d) | .outside s ct y i j u v => call (Call.outside s ct y i j u v)
  | .start j d => call (Call.start j d) | .reply c u v => call (Call.reply c u v) | .abort c => call (Call.abort c)
  | .sign c d => call (Call.sign c d) | .hedge y n => call (Call.hedge y n) | .refused c o => call (Call.refused c o)
@[reducible] def spreadL (G : Setup) (α : Type) :
    Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α (Party G → Bytes) (Call.Reply (G := G)) α :=
  ⟨Unit, Empty, Nothing, (·.elim), fun i => pure (i, ()), fun x s => (·, s) <$> (spread x).via fun y => call (Sum.inl y), fun a _ => pure a⟩
variable (n M : ℕ)
abbrev upper (f : LayerOutput G (End G) → α) :=
  ((limited' (Coordinator.staged k n) Play.isOra M noPlay).comp (limited' (gateBy k f) isOra (2 ^ 7 * (M + 2)) noDuty)).comp (spreadL G α)

abbrev probedChain (last : α → State G → X Bool) :=
  ((((limited' (probeL k α) ByteMove.isOra M noReal).comp (vault false (Party G → Bytes) (α × Bool))).comp
    (coreL (2 * M + 2) fun (o : α × Bool) s => (o.2 || ·) <$> last o.1 s)).comp (safeL k (2 * M + 2))).comp (manyL k (2 * M + 2))

@[reducible] def top (U : Layer (Party G → Bytes) (Play.Reply (G := G)) Aim I' R' α')
    (ans : U.σ → (x : Forgery.Call G) → Prog (Q' ⊕ U.Z) (Two R' U.V) x.Reply) : Layer (Party G → Bytes) (Reply (G := G)) Aim I' R' α' where
  σ := U.σ
  Z := U.Z
  V := U.V
  ν := U.ν
  first := U.first
  host
    | .inr (.inl w), s => U.host (.inl (.inl w)) s | .inr (.inr a), s => U.host (.inr (a.up z)) s
    | .inl (.committee ρ d), s => U.host (.inl (.inr (.committee ρ d))) s
    | .inl (.outside h ct y i j u v), s => U.host (.inl (.inr (.outside h ct y i j u v))) s
    | .inl (.start j d), s => U.host (.inl (.inr (.start j d))) s | .inl (.reply c u v), s => U.host (.inl (.inr (.reply c u v))) s
    | .inl (.abort c), s => U.host (.inl (.inr (.abort c))) s | .inl (.sign c d), s => U.host (.inl (.inr (.sign c d))) s
    | .inl (.hedge y m), s => U.host (.inl (.inr (.hedge y m))) s | .inl (.refused c o), s => U.host (.inl (.inr (.refused c o))) s
    | .inl (.h y), s => (·, s) <$> ans s (.h y) | .inl (.a y), s => (·, s) <$> ans s (.a y) | .inl (.hash y), s => (·, s) <$> ans s (.hash y)
    | .inl (.g w y), s => (·, s) <$> ans s (.g w y) | .inl (.prf key w y), s => (·, s) <$> ans s (.prf key w y)
  last := U.last
abbrev onTop (f : LayerOutput G (End G) → α) (F : Layer (Party G → Bytes) (Call.Reply (G := G)) α I' R' α') :=
  top z ((upper k n M f).comp F) fun s x => right (Prod.fst <$> F.host x s.2)
abbrev kemTop (last : LayerOutput G (End G) → State G → X Bool) :=
  onTop z k n M id (Forgery.flat (probedChain k (moves M) last) (clip k) fun _ => kemAns)
abbrev keyTop (κ : ℕ) := onTop z k n M (·.2.1.2) (keyFlat k (moves M) κ)
abbrev sisTop (κ : ℕ) := onTop z k n M (·.2.1.2) (sisFlat k (moves M) κ)

def callPort (β : ℕ) (φ : Fees) : Port (Forgery.Call G) Call.Reply where
  call x u := u = .inl (code x) ∧ (¬ x.isOra → (code x).size ≤ β)
  reply x := sized (if x.isOra then 2 ^ 29 else 2 ^ 38)
  fee x := if x.isOra then φ.ora + φ.sec * (code x).size +
    φ.show * ((code x).size / 1088 + if 2 < x.kind then 2 ^ 17 else 0) else φ.move
def SpreadCert (c : ℕ) : Prop := ∃ M : Reduction, M.size ≤ c ∧ ∀ E δ β φ u (α : Type) (r : _root_.Cost.Rep α),
  Cert' E δ M ByteMove.isOra (spreadL G α)
    (wiredPort β ⟨φ.move + 2 * β + 200, 0, φ.ora + 2 ^ 15 * φ.sec + (31 + 2 ^ 17) * φ.show + 2 ^ 36,
      φ.ora + (φ.sec + 2) * (big β + 8) + φ.show * ((big β + 8) / 1088) + 200⟩)
    (atop E (callPort β φ)) (fun _ => any) hostKeys r hostKeys r 16 (fun _ => u + 16) fun _ => u
end MoulinMajority.Counted.Combined
