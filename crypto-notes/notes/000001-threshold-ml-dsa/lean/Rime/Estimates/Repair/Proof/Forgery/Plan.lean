import Rime.Estimates.Repair.Statement.Forgery
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O β : Type} {Rep : O → Type}

abbrev Table (ρ : Row) (W : World ρ.n) := (z : Ora (signer ρ W)) → z.Ans
abbrev Low (ρ : Row) (W : World ρ.n) := Repair.State (signer ρ W)
abbrev Proc (ρ : Row) (W : World ρ.n) := Group (setting ρ W) × Held (setting ρ W)
variable (g : Table ρ W)

def Valued (P : Proc ρ W) (hd : Dig) (salt : Key) (v : Masked.Values ρ) : Prop :=
  fixed g ((Masked.values P.1 P.2.toShare hd salt).via (P.2.answer (T := signer ρ W))) = .pure v
structure Tied (P : Option (Proc ρ W)) (lk : ℕ → Masked.Link ρ W) (hd : Dig) (u : Option (Masked.Values ρ × Masked.Stage ρ W))
    (o : Option ℕ) : Prop where
  noted : u.isSome = o.isSome
  link : ∀ y ∈ u, ∀ l ∈ o, ∃ salt, (lk l).other = some ((hd, salt), y.2) ∧ ∃ a ∈ P, Valued g a hd salt y.1
structure Kept (P : Option (Proc ρ W)) (st : Store ρ W) (L : Links ρ.n) (lk : ℕ × ℕ → Masked.Link ρ W) (m : ℕ) (hd : Dig) :
    Prop where
  offered : st.offered hd = (L.offered (m, hd)).isSome
  offer : ∀ l ∈ L.offered (m, hd), P.isSome ∧ lk (m, l) = ⟨some hd, none⟩
  committed : Tied g P (lk ⟨m, ·⟩) hd ((st.committed hd).map (·, .committed)) (L.committed (m, hd))
  revealed : Tied g P (lk ⟨m, ·⟩) hd ((st.revealed hd).map fun y => (y.1, .revealed y.2)) (L.revealed (m, hd))
  flagged : Tied g P (lk ⟨m, ·⟩) hd ((st.flagged hd).map fun y => (y.1, .flagged y.2)) (L.flagged (m, hd))
abbrev offers (l : Log ρ W) : ℕ := l.countP (·.2.2 matches .offer)
structure Logs (l l' : Log ρ W) : Prop where
  same : l'.filter (fun y => !(y.2.2 matches .offer)) = l.filter fun y => !(y.2.2 matches .offer)
  twice : offers l' ≤ 2 * offers l
structure Rel (s : State ρ W) (L : Links ρ.n) (b : Low ρ W) : Prop where
  seed : b.seed = s.seed
  vk : b.vk = s.vk
  params : b.description = s.description
  away : b.away = []
  runs : b.runs = s.runs
  procs : b.signers = s.processes
  more : b.more = s.devices
  homes : b.homes = s.homes
  pairs : b.pairs = s.keys
  shown : b.shown = s.shown
  gifts : b.gifts = s.helped
  takes : b.takes = s.restores
  places : L.places = s.processes.map (·.2.i)
  free : ∀ m l, L.next ≤ l → b.links (m, l) = ⟨none, none⟩
  kept : ∀ m hd, Kept g s.processes[m]? (s.kept m) L b.links m hd
  logs : Logs s.log b.log
def Over (k : Counts) (s : State ρ W) : Prop := ¬ Within k False s

def low (k : Counts) (γ : (o : O) → Rep o) :
    (c : (O ⊕ Send ρ W) ⊕ _root_.Empty) → Low ρ W → PMF (Two (Lower ρ W Rep) Nothing c × Low ρ W)
  | .inl (.inl o), b => .pure (γ o, b)
  | .inl (.inr y), b => fixed g (Plain.answer (M := k.caps) y.call b)
  | .inr e, _ => e.elim
def Moves (k : Counts) (y : Move ρ W) : Prop := ∀ (O : Type) (Rep : O → Type) (γ : (o : O) → Rep o) s L b
    (F : y.Reply × State ρ W → ℝ≥0∞) (F' : (y.Reply × Links ρ.n) × Low ρ W → ℝ≥0∞), Rel g s L b →
  (∀ r s L b, Rel g s L b → F (r, s) ≤ F' ((r, L), b)) → (∀ r s, Over k s → F (r, s) = 0) →
  avg (fixed g (answer k.devices y s)) F ≤ avg (lawWith (low g k γ) (relay y L) b) F'
def Fits (k : Counts) (l : Log ρ W) : Prop := offers l ≤ k.qOff ∧ ∀ gid,
  (under (G := setting ρ W) l gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ρ W) l gid)) ≤ k.qS

def Always (P : ∀ (ρ : Row) (W : World ρ.n), Table ρ W → Counts → Prop) : Prop :=
  ∀ (ρ : Row) (W : World ρ.n) g k, k.Under W → P ρ W g k
namespace Plan
def Name : Prop := Always fun _ _ g k => ∀ p, Moves g k (.name p)
def Start : Prop := Always fun _ _ g k => ∀ j, Moves g k (.start j)
def Deliver : Prop := Always fun _ _ g k => ∀ m r, Moves g k (.deliver m r)
def Recover : Prop := Always fun _ _ g k => ∀ j r, Moves g k (.recover j r)
def Ack : Prop := Always fun _ _ g k => ∀ j gid, Moves g k (.ack j gid)
def Request : Prop := Always fun _ _ g k => ∀ m y, Moves g k (.request m y)
def Ask : Prop := Always fun _ _ g k => ∀ d r q, Moves g k (.requestRepair d r q)
def Help : Prop := Always fun _ _ g k => ∀ m q ek, Moves g k (.help m q ek)
def Restore : Prop := Always fun _ _ g k => ∀ d r q l, Moves g k (.restore d r q l)
def Reload : Prop := Always fun _ _ g k => ∀ d r q b, Moves g k (.recoverDevice d r q b)
def Stays : Prop := Always fun _ _ g k => ∀ d y s, Over k s → ∀ r ∈ (fixed g (answer d y s)).support, Over k r.2
def Loses : Prop := Always fun _ _ g k => ∀ c f s, Over k s → fixed g (final k False c f s) true = 0
def Room : Prop := Always fun ρ W _ k => (∀ s : State ρ W, ¬ Over k s → Fits k s.log) ∧
  (∀ (s : State ρ W) j o, ¬ Over k { s with runs := s.runs ++ [(j, o)] } →
    s.runs.length < W.qRun ∧ (j = W.h → s.runs.countP (·.1 = j) < W.qG)) ∧
  ∀ (l l' : Log ρ W) gid, Logs l l' → (∀ n : Log ρ W, Fits k (n ++ l) → (room (G := setting ρ W) l' gid).offer) ∧
    (∀ (n : Log ρ W) j, (gid, j, Note.commit) ∈ n → Fits k (n ++ l) → (room (G := setting ρ W) l' gid).commit) ∧
    ∀ j S ct msg, Fits k ((gid, j, .bind S ct msg) :: l) → (room (G := setting ρ W) l' gid).bind ct
def Logged : Prop := ∀ (ρ : Row) (W : World ρ.n) (l l' : Log ρ W), Logs l l' → (∀ n : Log ρ W, Logs (n ++ l) (n ++ l')) ∧
  ∀ (n : Log ρ W) gid j, 1 ≤ offers n → Logs (n ++ l) ((gid, j, .offer) :: (n ++ l'))
def Opening : Prop := Always fun ρ W g k => ∀ c (F : Keys ρ W × State ρ W → ℝ≥0∞) (F' : Keys ρ W × Low ρ W → ℝ≥0∞),
  (∀ vk s b, Rel g s (.first _) b → F (vk, s) ≤ F' (vk, b)) →
  avg (fixed g (setup k.devices)) F ≤ avg (fixed g (raise ((Repair.game (M := k.caps) (signer ρ W) c).first ()))) F'
def Final : Prop := Always fun ρ W g k => ∀ c f s L b, Rel g s L b →
  fixed g (final k False c f s) true ≤ fixed g (raise ((Repair.game (M := k.caps) (signer ρ W) c).last f b)) true
def Every : Prop := Always fun _ _ g k => ∀ y, Moves g k y
def Sim : Prop := Opening → Every → Stays → Loses → Final → Same
theorem every_of (a : Name) (b : Start) (c : Deliver) (d : Recover) (e : Ack) (o : Request) (f : Ask) (h : Help)
    (i : Restore) (j : Reload) : Every := fun ρ W g k u y => match y with
  | .name p => a ρ W g k u p
  | .start x => b ρ W g k u x
  | .deliver m r => c ρ W g k u m r
  | .recover x r => d ρ W g k u x r
  | .ack x gid => e ρ W g k u x gid
  | .request m y => o ρ W g k u m y
  | .requestRepair x r q => f ρ W g k u x r q
  | .help m q ek => h ρ W g k u m q ek
  | .restore x r q l => i ρ W g k u x r q l
  | .recoverDevice x r q y => j ρ W g k u x r q y
end Plan
end Rime.Estimates.Repair.Model
