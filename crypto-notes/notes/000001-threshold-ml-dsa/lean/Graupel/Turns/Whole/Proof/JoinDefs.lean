import Graupel.Proof.CommitTop
import Graupel.Proof.Gauss.Core.Base
import Graupel.Proof.UpJoinCommit
import Graupel.Proof.UpJoinHost
import Graupel.Proof.UpJoinOpen
import Graupel.Proof.UpJoinQuiet
import Graupel.Proof.UpJoinRun
import Graupel.Proof.UpJoinSend
import Graupel.Proof.UpMoreFive
import Graupel.Proof.UpMoreSign
import Graupel.Proof.UpSumLaw
import Graupel.Proof.WholeWideJoinCommit
import Graupel.Proof.WholeWideJoinEnds
import Graupel.Proof.WholeWideJoinHost
import Graupel.Proof.WholeWideJoinPass
import Graupel.Turns.Whole.Proof.SumBase
import Graupel.Turns.Whole.Proof.WidePlan
/-! Graupel with tokens, from ideal pads to stored shares: the values and the record of the two games that the hop joins. -/
open Common Graupel.Proof.Commit
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
export Graupel.Proof.Whole.Wide.Ground (Firm firm_opened never leaves_any leaves_fixed leaves_pure avg_and)
export Graupel.Proof.Up (Reads avg_under host_on kept_law law_side val_call val_lost val_yields val_route yields_side avg_shift
  hashOf streamsOf steerOf tauOf multOf yields_mult yields_streams yields_hash yields_steer fin_on first_on first_under val_via)
export Graupel.Proof.Up.Tokens (Ready val_ora val_more val_moment val_tell val_close serve_least serve_other val_respond)
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Top Caps Name)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters With Disks stored)
open Graupel.Turns (Token)
open Graupel.Turns.Whole (drop guard weight)
variable {E : Engine} {S : Up.Setup E} {C : Caps}

structure Ground (C : Caps) (S : Up.Setup E) where
  (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) (κ : Keys E) (e : E.sub.R)
abbrev Value (S : Up.Setup E) := With S (Vec 5 Fq)
structure World (C : Caps) (S : Up.Setup E) extends Late C S where
  (kept : Handle (seals C E) → Option (At S × Fixed S × (Dig × Rounded))) (asked : List (Input S))
  (memo : Input S → Graupel.Party → Option Pads) (t : Up.Tokens.Tries (Value S)) (read : List Draws) (lists : ℕ) (disks : Disks S)
def World.share (w : World C S) (U : Task) : Graupel.Party → S.Share := stored w.disks U.target fun _ => U.name
def World.Has (w : World C S) (U : Task) (k : Graupel.Party) (y : S.Share) : Prop := w.disks.disk U.target U.name k = some y
def Fixed.block (B : Fixed S) (i : Fin 56) : Option S.Block := if i ∈ B.asked then B.blocks (.ofNat 8 (i / 7)) else none
abbrev Fixed.hon (B : Fixed S) (R : Rosters S) : Finset Graupel.Party := B.task.hon R
def Input.i : Input S → Fin 56 | .w _ i | .l _ _ i _ | .lock _ _ _ i .. | .z _ _ _ i _ | .exact _ _ _ i => i
def Input.rank : Input S → ℕ | .w .. => 3 | .l .. => 5 | .lock .. => 6 | _ => 7
def Try.rank : Try S → ℕ
  | .new => 0 | .fixed .. => 1 | .marked .. => 2 | .opened .. => 3 | .steered .. => 4 | .told .. => 5 | .locked .. => 6 | .over => 7
def Run.size : Run S → ℕ | .sealed _ U _ => U.nb + 1 | _ => 0
def Memory.Holds (s : Memory S) (r : ℕ) (j : Graupel.Party) (B : Fixed S) : Prop := s.run r = .fixed j B ∨ ∃ x, s.run r = .ready j B x
def Memory.All (s : Memory S) (R : Rosters S) (B : Fixed S) (i : Fin 56) (n : ℕ) : Prop :=
  ∀ k ∈ B.hon R, ∃ r, s.Holds r k B ∧ n ≤ (s.tries r i).rank
def Memory.Logged (s : Memory S) (e : Graupel.Party × Content S) : Prop :=
  ∃ r, s.Holds r e.1 e.2.toFixed ∧ ∀ i ∈ e.2.tries, 2 ≤ (s.tries r i).rank

namespace Ground
variable (G : Ground C S)
abbrev T : Table E := added G.κ.table G.e
abbrev draws (c : Draws) : c.Ans := G.g (.inl c)
abbrev top (z : Sign.Top) : z.Ans E := G.g (.inr (.inl (.inl z)))
abbrev own (z : Commit.Own (seals C E)) : z.Ans := G.g (.inr (.inr z))
abbrev s1 : Vec 5 Fq := modq G.κ.k.s.1
def noise (a : At S) (m : ℕ) (k : SmudgeStep) {n : ℕ} (v : Graupel.Party → Fin n → ZQ) : Fin n → ℤ :=
  noisy S m k (v a.party) (G.draws (a.run, a.i, .noise k n))
def y (a : At S) (P : Finset Graupel.Party) (x : S.Share) : Pair := halves (G.noise a q .nonce (S.ofX P (fun _ => x) a.b (position a.i)))
def onW (a : At S) (P : Finset Graupel.Party) (x : S.Share) : Pads := (Common.image G.T.A (G.y a P x), 0)
def onL (a : At S) (W : Content S) (o : Pick) (x : S.Share) : Pads :=
  (0, G.noise a (2 ^ 8 * P4) .value (S.ofL W.task.set (fun _ => x) (a.ctL G.T o)) 0, 0)
def token (r : ℕ) (i : Fin 56) (n : ℕ) : Token n := G.draws (r, i, .token n)
def onLock (a : At S) (W : Content S) (o : Pick) (l' : Fin P4) (x : S.Share) : Pads := (0, 0,
  spread (G.noise a (2 ^ 11) .lock (ofLock S W.task.set (fun _ => x) (multOf G.top (W.rid G.N, a.i) o.1 l') (a.switched G.T o l')) ·) +
    carried W.task.set a.party (G.token a.run a.i #W.task.set), 0)
def onZ (a : At S) (W : Content S) (o : Pick) (x : S.Share) : Pads := let P := W.task.set; let g := guard W.task.exact #P
  (0, 0, 0, if W.task.exact then
    raisedAt 0 (modq (G.y a P x).1 + scale o.2 ((weight P a.party * away (G.R.bad W.task.target) a.party) • G.s1))
  else raisedAt g (modq (G.y a P x).1) + fineAt g (G.noise a (q * 2 ^ g.val) .response (S.ofZ P (fun _ => x) (S.ctZ G.T o.2))))
def look (ℓ : State (seals C E)) (st : Stem) (c : Dig) : Dig × Rounded :=
  if h : ∃ y h, ℓ.stage h = .opened st (c, y) then h.choose else G.own (.inr (st, c))
def seen (ℓ : State (seals C E)) (U : Task) (st : Graupel.Party → Stem) (L : Listed Dig) (k : Graupel.Party) : Dig × Rounded :=
  if k ∈ G.R.bad U.target then G.own (.inr (st k, (L k).getD 0)) else G.look ℓ (st k) ((L k).getD 0)
abbrev coin (U : Task) : Graupel.Party → Stem := .coin (G.N.hash (.task U))
def tau (ℓ : State (seals C E)) (U : Task) (L : Listed Dig) : Dig :=
  tauOf G.top (G.N.head (G.N.hash (.task U)) L ++ joined U.set.sort fun k => (G.seen ℓ U (G.coin U) L k).1)
def Steers (ℓ : State (seals C E)) (W : Content S) (i : Fin 56) (o : Option Pick) : Prop :=
  (∀ k ∈ W.hon G.R, Firm ℓ (.w (W.rid G.N) i k) (((W.reply i).2 k).getD 0)) ∧ steerOf G.top G.T.A W.mu
    (widen (drop #W.task.set) ((W.reply i).1 - ∑ k ∈ W.task.set, (G.seen ℓ W.task (.w (W.rid G.N) i) (W.reply i).2 k).2)) = o

variable (s : Memory S) (w : World C S)
def Shown (W : Content S) (a : At S) : Prop := W.block a.i = some a.b ∧ w.content W.toFixed a.i a.party = some W ∧
  ∃ u, w.sent (.w W.toFixed a.i) a.party = some (a.run, u)
def Responded (k : Graupel.Party) (r : ℕ) (y : S.Share) (v : Pads) (x : Input S) (W : Content S) (ρ : Seeds) (ls : Ls) (i : Fin 56) :
    Prop := ∃ b o, let a : At S := ⟨r, k, i, b, 0⟩
  Shown w W a ∧ G.Steers w.lots W i (some o) ∧ x = a.onZ G.T W ρ o ls ∧ v = G.onZ a W o y ∧ (w.sent (a.onL G.T W ρ o) k).isSome
def Formed (k : Graupel.Party) (r : ℕ) (y : S.Share) (v : Pads) : Input S → Prop
  | .w B i => ∃ b, B.block i = some b ∧ v = G.onW ⟨r, k, i, b, 0⟩ B.task.set y
  | x@(.l W ρ i _) => ∃ b o, let a : At S := ⟨r, k, i, b, 0⟩
      Shown w W a ∧ G.Steers w.lots W i (some o) ∧ x = a.onL G.T W ρ o ∧ v = G.onL a W o y
  | x@(.lock W ρ ls i ..) => ∃ b o l', let a : At S := ⟨r, k, i, b, 0⟩
      Shown w W a ∧ G.Steers w.lots W i (some o) ∧ ls i = some l' ∧ x = a.onLock G.T W ρ o ls l' ∧ v = G.onLock a W o l' y ∧
      (w.sent (a.onL G.T W ρ o) k).isSome
  | x@(.z W ρ ls i _) | x@(.exact W ρ ls i) => G.Responded w k r y v x W ρ ls i
def Sent (x : Input S) (k : Graupel.Party) (r : ℕ) (u : Pads) : Prop := x ∈ w.asked ∧ k ∈ x.hon G.R ∧ s.Holds r k x.batch ∧
  x.rank ≤ (s.tries r x.i).rank ∧ ∃ v, w.memo x k = some (u - v) ∧ ∃ y, w.Has x.batch.task k y ∧ G.Formed w k r y v x
def Full (W : Content S) (i : Fin 56) : Prop := ∀ k ∈ W.hon G.R, w.content W.toFixed i k = some W
def Matches (W : Content S) (i : Fin 56) (h : Up.Tokens.Kept (Value S)) : Prop := h.x.set = W.task.set ∧ h.x.τ = (W.rid G.N, i) ∧
  h.x.k = position i ∧ W.block i = some (S.eval G.T h.α) ∧ G.Steers w.lots W i (some (h.name, h.c)) ∧
  (∀ k ∈ W.hon G.R, ∃ u, w.sent (.w W.toFixed i) k = some (h.x.who k, u)) ∧
  h.y.1 = ∑ k ∈ W.hon G.R, modq (G.y ⟨h.x.who k, k, i, S.eval G.T h.α, 0⟩ W.task.set (h.y.2.2 k)).1 ∧
  h.y.2.1 = W.task.target ∧ (∀ k ∈ W.hon G.R, w.Has W.task k (h.y.2.2 k)) ∧ h.x.exact = W.task.exact ∧
  ∀ k ∈ W.hon G.R, h.tk k = G.token (h.x.who k) i #h.x.set
def Staged (W : Content S) (i : Fin 56) : Up.Tokens.Stage (Value S) → Prop
  | .new => False
  | .picked h => G.Matches w W i h ∧ ∀ ρ ct, ¬ ∀ k ∈ W.hon G.R, (w.sent (.l W ρ i ct) k).isSome
  | .told h => G.Matches w W i h ∧ s.All G.R W.toFixed i 5
  | .locked h => G.Matches w W i h ∧ s.All G.R W.toFixed i 6
  | .over => G.Steers w.lots W i none ∨ s.All G.R W.toFixed i 7
/-- The crew below holds the members' tokens, and the least member's accept is noted once it has sent a share of z. -/
def Crewed (W : Content S) (i : Fin 56) : Prop :=
  (∃ tk, w.t.crew (W.rid G.N, i) = some ⟨W.task.set, W.hon G.R, tk⟩ ∧
    ∀ k ∈ W.hon G.R, ∃ r u, w.sent (.w W.toFixed i) k = some (r, u) ∧ tk k = G.token r i #W.task.set) ∧
  ∀ k (a : At S) ρ o ls, a.i = i → IsLeast (W.hon G.R : Set Graupel.Party) k → (w.sent (a.onZ G.T W ρ o ls) k).isSome →
    (w.t.cleared (W.rid G.N, i)).isSome
end Ground
end Graupel.Proof.Two.Whole.Wide.Tokens
