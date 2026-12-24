import Rime.Mldsa87.Statement.Claims
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O β : Type} {Rep : O → Type}

abbrev Table (ρ : Row) (W : World ρ.n) := (z : Ora (signer ρ W)) → z.Ans
abbrev Low (ρ : Row) (W : World ρ.n) := Mldsa87.State (signer ρ W)
abbrev strict : Tests := ⟨true, true⟩
variable (g : Table ρ W)

def hostKey (seed : Key) : W.identity.VK := (W.identity.gen (g (.h (.identity seed)))).1
def Signed (seed : Key) (i : Fin ρ.n) : Run (setting ρ W) → Prop
  | .two _ _ vw₁ _ mine => W.identity.verify (hostKey g seed) (context "round")
      (g (.h (.round vw₁ 2 (number (G := setting ρ W) i) (g (.h (.entry (.two mine.1))))))).bytes mine.2
  | _ => True
def Valued (P : Group (setting ρ W) × Held (setting ρ W)) (hd : Dig) (salt : Key) (v : Masked.Values ρ) : Prop :=
  fixed g ((Masked.values P.1 P.2.toShare hd salt).via (P.2.answer (T := signer ρ W))) = .pure v
structure Kept (P : Option (Group (setting ρ W) × Held (setting ρ W))) (st : Store ρ W) (L : Links) (lk : ℕ × ℕ → Masked.Link ρ W)
    (m : ℕ) (hd : Dig) : Prop where
  offered : st.offered hd = (L.offered (m, hd)).isSome
  offer : ∀ l ∈ L.offered (m, hd), P.isSome ∧ lk (m, l) = ⟨some hd, none⟩
  committed : ∀ v ∈ st.committed hd, ∃ l ∈ L.committed (m, hd), ∃ salt,
    (lk (m, l)).other = some ((hd, salt), none) ∧ ∃ a ∈ P, Valued g a hd salt v
  uncommitted : st.committed hd = none → ∀ l ∈ L.committed (m, hd), ∀ salt, (lk (m, l)).other ≠ some ((hd, salt), none)
  revealed : ∀ y ∈ st.revealed hd, ∃ l ∈ L.revealed (m, hd), ∃ salt,
    (lk (m, l)).other = some ((hd, salt), some y.2) ∧ ∃ a ∈ P, Valued g a hd salt y.1
  unrevealed : st.revealed hd = none → ∀ l ∈ L.revealed (m, hd), ∀ salt c, (lk (m, l)).other ≠ some ((hd, salt), some c)
abbrev offers (l : Log ρ W) : ℕ := l.countP (·.2.2 matches .offer)
structure Logs (l l' : Log ρ W) : Prop where
  same : l'.filter (fun y => !(y.2.2 matches .offer)) = l.filter fun y => !(y.2.2 matches .offer)
  twice : offers l' ≤ 2 * offers l
structure Rel (s : State ρ W) (L : Links) (b : Low ρ W) : Prop where
  seed : b.seed = s.seed
  vk : b.vk = s.vk
  params : b.description = s.description
  away : b.away = []
  runs : b.runs = s.runs
  procs : b.signers = s.processes
  hosts : ∀ j ∉ W.C, s.vk j = some (hostKey g (s.seed j))
  named : ∀ p ∈ s.description, ∀ j ∉ W.C, s.vk j = some (p.keys j)
  parties : ∀ y ∈ s.runs, y.1 ∉ W.C
  signed : ∀ y ∈ s.runs, ∀ a ∈ y.2, Signed g (s.seed y.1) y.1 a
  free : ∀ m l, L.next ≤ l → b.links (m, l) = ⟨none, none⟩
  kept : ∀ m hd, Kept g s.processes[m]? (s.kept m) L b.links m hd
  logs : Logs s.log b.log
def Over (k : Counts) (s : State ρ W) : Prop := ¬ Within k False s
def Links.first : Links := ⟨0, fun _ => none, fun _ => none, fun _ => none⟩

def low (γ : (o : O) → Rep o) : (c : (O ⊕ Send ρ W) ⊕ _root_.Empty) → Low ρ W → PMF (Two (Lower ρ W Rep) Nothing c × Low ρ W)
  | .inl (.inl o), b => .pure (γ o, b)
  | .inl (.inr y), b => fixed g (Mldsa87.answer y.call b)
  | .inr e, _ => e.elim
def Moves (k : Counts) (y : Move ρ W) : Prop := ∀ (O : Type) (Rep : O → Type) (γ : (o : O) → Rep o) s L b
    (F : y.Reply × State ρ W → ℝ≥0∞) (F' : (y.Reply × Links) × Low ρ W → ℝ≥0∞), Rel g s L b →
  (∀ r s L b, Rel g s L b → F (r, s) ≤ F' ((r, L), b)) → (∀ r s, Over k s → F (r, s) = 0) →
  avg (fixed g (answer strict y s)) F ≤ avg (lawWith (low g γ) (relay y L) b) F'
def Agree (u : Y (signer ρ W) (Message ρ W × β)) (l : Y (signer ρ W) (Mldsa87.Message (setting ρ W) × β)) : Prop :=
  (fixed g u.run).map (Option.map fun y => (some y.1, y.2)) = (fixed g l.run).map (Option.map fun y => (seen y.1, y.2))
def Steps (r : Reply (setting ρ W)) : Prop := ∀ p seed i a, p.keys i = hostKey g seed → Signed g seed i a →
  Agree g (round strict p seed i a r) (a.step p seed i r) ∧
  ∀ o ∈ (fixed g (round strict p seed i a r).run).support, ∀ y ∈ o, ∀ a' ∈ y.2, Signed g seed i a'
def Fits (k : Counts) (l : Log ρ W) : Prop := offers l ≤ k.qOff ∧ ∀ gid,
  (under (G := setting ρ W) l gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ρ W) l gid)) ≤ k.qS

def Always (P : ∀ (ρ : Row) (W : World ρ.n), Table ρ W → Counts → Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) g k, Sound W → k.Under W → P ρ W g k
namespace Plan
def Round1 : Prop := Always fun _ _ g _ => ∀ p seed i, Agree g (round1 p seed i) (start p seed i) ∧
  ∀ o ∈ (fixed g (round1 p seed i).run).support, ∀ y ∈ o, Signed g seed i y.2
def Start : Prop := Always fun _ _ g k => ∀ j, Moves g k (.start j)
def Deliver : Prop := Always fun _ _ g k => ∀ m r, Moves g k (.deliver m r)
def Offer : Prop := Always fun _ _ g k => ∀ m, Moves g k (.request m .offer)
def Commit : Prop := Always fun _ _ g k => ∀ m hd salt, Moves g k (.request m (.commit hd salt))
def Reveal : Prop := Always fun _ _ g k => ∀ m hd S cms sum ctx msg, Moves g k (.request m (.reveal hd S cms sum ctx msg))
def Sign : Prop := Always fun _ _ g k => ∀ m hd sd, Moves g k (.request m (.sign hd sd))
def Stays : Prop := Always fun _ _ g k => ∀ x y s, Over k s → ∀ r ∈ (fixed g (answer x y s)).support, Over k r.2
def Loses : Prop := Always fun _ _ g k => ∀ weak f s, Over k s → fixed g (final k False weak f s) true = 0
def Room : Prop := Always fun ρ W _ k => (∀ s : State ρ W, ¬ Over k s → Fits k s.log) ∧
  (∀ (s : State ρ W) j o, ¬ Over k { s with runs := s.runs ++ [(j, o)] } →
    s.runs.length < W.qRun ∧ (j = W.h → s.runs.countP (·.1 = j) < W.qG)) ∧
  ∀ (l l' : Log ρ W) gid, Logs l l' → (∀ n : Log ρ W, Fits k (n ++ l) → (room (G := setting ρ W) l' gid).offer) ∧
    (∀ (n : Log ρ W) j, (gid, j, Note.commit) ∈ n → Fits k (n ++ l) → (room (G := setting ρ W) l' gid).commit) ∧
    ∀ j S ct msg, Fits k ((gid, j, .bind S ct msg) :: l) → (room (G := setting ρ W) l' gid).bind ct
def Logged : Prop := ∀ (ρ : Row) (W : World ρ.n) (l l' : Log ρ W), Logs l l' → (∀ n : Log ρ W, Logs (n ++ l) (n ++ l')) ∧
  (∀ (n : Log ρ W) gid j, 1 ≤ offers n → Logs (n ++ l) ((gid, j, .offer) :: (n ++ l'))) ∧
  ∀ gid j x, ¬ (x matches .offer) → ((j, x) ∈ under (G := setting ρ W) l' gid ↔ (j, x) ∈ under (G := setting ρ W) l gid)
def Opening : Prop := Always fun ρ W g _ => ∀ c (F : Keys ρ W × State ρ W → ℝ≥0∞) (F' : Keys ρ W × Low ρ W → ℝ≥0∞),
  (∀ vk s b, Rel g s .first b → F (vk, s) ≤ F' (vk, b)) →
  avg (fixed g setup) F ≤ avg (fixed g (raise ((Mldsa87.game (signer ρ W) c).first ()))) F'
def Name : Prop := Always fun _ _ g k => ∀ p, Moves g k (.name p)
def Recover : Prop := Always fun _ _ g k => ∀ j r, Moves g k (.recover j r)
def Ack : Prop := Always fun _ _ g k => ∀ j gid, Moves g k (.ack j gid)
def Final : Prop := Always fun ρ W g k => ∀ weak (f : Output ρ W) n s L b, Rel g s L b →
  fixed g (final k False weak (f, n) s) true ≤
    fixed g (raise ((Mldsa87.game (signer ρ W) (claim weak)).last ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩ b)) true
def Every : Prop := Always fun _ _ g k => ∀ y, Moves g k y
def Sim : Prop := Opening → Every → Stays → Loses → Final → Same
theorem every_of (a : Name) (b : Start) (c : Deliver) (d : Recover) (e : Ack) (o : Offer) (cm : Commit) (rv : Reveal)
    (sg : Sign) : Every := fun ρ hρ W g k s u y => match y with
  | .name p => a ρ hρ W g k s u p
  | .start j => b ρ hρ W g k s u j
  | .deliver m r => c ρ hρ W g k s u m r
  | .recover j r => d ρ hρ W g k s u j r
  | .ack j gid => e ρ hρ W g k s u j gid
  | .request m .offer => o ρ hρ W g k s u m
  | .request m (.commit hd salt) => cm ρ hρ W g k s u m hd salt
  | .request m (.reveal hd S cms sum ctx msg) => rv ρ hρ W g k s u m hd S cms sum ctx msg
  | .request m (.sign hd sd) => sg ρ hρ W g k s u m hd sd
end Plan
end Rime.Mldsa87.MaskedForm.Model
