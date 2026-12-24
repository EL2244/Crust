import Rime.BoundSessions.Proof.Game.Sessions.Plan
import Rime.BoundSessions.Statement.Claims
open Common.Hop
namespace Rime.BoundSessions.Model
export Rime.Model (Counts setting Keys Log Output Sound claim)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O β : Type} {Rep : O → Type}

abbrev Table (ρ : Row) (W : World ρ.n) := (z : Ora (signer ρ W)) → z.Ans
abbrev Low (ρ : Row) (W : World ρ.n) := BoundSessions.State (signer ρ W)
variable (g : Table ρ W)

def hostKey (seed : Key) : W.identity.VK := (W.identity.gen (g (.h (.identity seed)))).1
def Signed (seed : Key) (i : Fin ρ.n) : Run (setting ρ W) → Prop
  | .two _ _ vw₁ _ mine => W.identity.verify (hostKey g seed) (context "round")
      (g (.h (.round vw₁ 2 (number (G := setting ρ W) i) (g (.h (.entry (.two mine.1))))))).bytes mine.2
  | _ => True
structure Rel (s : State ρ W) (L : Links) (b : Low ρ W) : Prop where
  seed : b.seed = s.seed
  vk : b.vk = s.vk
  params : b.description = s.description
  away : b.away = []
  runs : b.runs = s.runs
  procs : b.signers = s.processes
  hosts : ∀ j ∉ W.C, s.vk j = some (hostKey g (s.seed j))
  named : ∀ p ∈ s.description, ∀ j ∉ W.C, s.vk j = some (p.keys j)
  seats : ∀ y ∈ s.runs, y.1 ∉ W.C
  signed : ∀ y ∈ s.runs, ∀ a ∈ y.2, Signed g (s.seed y.1) y.1 a
  kept : ∀ m, b.links (m, 0) = s.kept m
  logs : Logs s.log b.log
def Over (k : Counts) (s : State ρ W) : Prop := ¬ Within k False s

def low (γ : (o : O) → Rep o) : (c : (O ⊕ Send ρ W) ⊕ _root_.Empty) → Low ρ W → PMF (Two (Lower ρ W Rep) Nothing c × Low ρ W)
  | .inl (.inl o), b => .pure (γ o, b)
  | .inl (.inr y), b => fixed g (BoundSessions.answer y.call b)
  | .inr e, _ => e.elim
def Moves (k : Counts) (y : Move ρ W) : Prop := ∀ (O : Type) (Rep : O → Type) (γ : (o : O) → Rep o) s L b
    (F : y.Reply × State ρ W → ℝ≥0∞) (F' : (y.Reply × Links) × Low ρ W → ℝ≥0∞), Rel g s L b →
  (∀ r s L b, Rel g s L b → F (r, s) ≤ F' ((r, L), b)) → (∀ r s, Over k s → F (r, s) = 0) →
  avg (fixed g (answer strict y s)) F ≤ avg (lawWith (low g γ) (relay y L) b) F'
def Agree (u : Y (signer ρ W) (_root_.Rime.BoundSessions.Model.Message ρ W × β)) (l : Y (signer ρ W) (BoundSessions.Message (setting ρ W) × β)) : Prop :=
  (fixed g u.run).map (Option.map fun y => (some y.1, y.2)) = (fixed g l.run).map (Option.map fun y => (_root_.Rime.BoundSessions.Model.seen y.1, y.2))
def Steps (r : Reply (setting ρ W)) : Prop := ∀ p seed i a, p.keys i = hostKey g seed → Signed g seed i a →
  Agree g (round strict p seed i a r) (a.step p seed i r) ∧
  ∀ o ∈ (fixed g (round strict p seed i a r).run).support, ∀ y ∈ o, ∀ a' ∈ y.2, Signed g seed i a'

def Always (P : ∀ (ρ : Row) (W : World ρ.n), Table ρ W → Counts → Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) g k, Sound W → k.Under W → P ρ W g k
namespace Plan
def Round1 : Prop := Always fun _ _ g _ => ∀ p seed i, Agree g (round1 p seed i) (start p seed i) ∧
  ∀ o ∈ (fixed g (round1 p seed i).run).support, ∀ y ∈ o, Signed g seed i y.2
def Start : Prop := Always fun _ _ g k => ∀ j, Moves g k (.start j)
def Deliver : Prop := Always fun _ _ g k => ∀ m r, Moves g k (.deliver m r)
def Request : Prop := Always fun _ _ g k => ∀ m y, Moves g k (.request m y)
def Stays : Prop := Always fun _ _ g k => ∀ x y s, Over k s → ∀ r ∈ (fixed g (answer x y s)).support, Over k r.2
def Loses : Prop := Always fun _ _ g k => ∀ weak f s, Over k s → fixed g (final k False weak f s) true = 0
def Room : Prop := Always fun ρ W _ k => (∀ s : State ρ W, ¬ Over k s → Fits k s.log) ∧
  (∀ (s : State ρ W) j o, ¬ Over k { s with runs := s.runs ++ [(j, o)] } →
    s.runs.length < W.qRun ∧ (j = W.h → s.runs.countP (·.1 = j) < W.qG)) ∧
  ∀ (l l' : Log ρ W) gid, Logs l l' → (∀ n : Log ρ W, Fits k (n ++ l) → (room (G := setting ρ W) l' gid).offer) ∧
    (∀ (n : Log ρ W) j, (gid, j, Note.commit) ∈ n → Fits k (n ++ l) → (room (G := setting ρ W) l' gid).commit) ∧
    ∀ j S ct msg, Fits k ((gid, j, .bind S ct msg) :: l) → (room (G := setting ρ W) l' gid).bind ct
def Opening : Prop := Always fun ρ W g _ => ∀ c (F : Keys ρ W × State ρ W → ℝ≥0∞) (F' : Keys ρ W × Low ρ W → ℝ≥0∞),
  (∀ vk s b, Rel g s .first b → F (vk, s) ≤ F' (vk, b)) →
  avg (fixed g setup) F ≤ avg (fixed g (raise ((BoundSessions.game (signer ρ W) c).first ()))) F'
def Name : Prop := Always fun _ _ g k => ∀ p, Moves g k (.name p)
def Recover : Prop := Always fun _ _ g k => ∀ j r, Moves g k (.recover j r)
def Ack : Prop := Always fun _ _ g k => ∀ j gid, Moves g k (.ack j gid)
def Final : Prop := Always fun ρ W g k => ∀ weak (f : Output ρ W) n s L b, Rel g s L b →
  fixed g (final k False weak (f, n) s) true ≤
    fixed g (raise ((BoundSessions.game (signer ρ W) (claim weak)).last ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩ b)) true
def Every : Prop := Always fun _ _ g k => ∀ y, Moves g k y
def Sim : Prop := Opening → Every → Stays → Loses → Final → Same
theorem every_of (a : Name) (b : Start) (c : Deliver) (d : Recover) (e : Ack) (o : Request) :
    Every := fun ρ hρ W g k s u y => match y with
  | .name p => a ρ hρ W g k s u p
  | .start j => b ρ hρ W g k s u j
  | .deliver m r => c ρ hρ W g k s u m r
  | .recover j r => d ρ hρ W g k s u j r
  | .ack j gid => e ρ hρ W g k s u j gid
  | .request m y => o ρ hρ W g k s u m y
end Plan
end Rime.BoundSessions.Model
