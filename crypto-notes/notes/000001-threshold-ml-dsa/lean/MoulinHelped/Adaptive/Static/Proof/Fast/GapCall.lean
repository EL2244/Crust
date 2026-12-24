-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapCall`.
import Common.Hops.Proof.LawVia
import Quantum.Proof.BaseServe
import MoulinHelped.Adaptive.Static.Proof.Fast.GapSide
import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
open Common.Hop MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.Brief (Caller Box)
open scoped ENNReal
variable {G : Setup} {α : Type} (g : Oracles)

structure Flying (G : Setup) where
  (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (x : Vals) (s : State G)
def flying (c : ℕ) (a : OnlineRun G) (x : Vals) (p : PostCommit G Unit) (s : State G) : Flying G ⊕ State G := match p.head g with
  | .send f k => .inl ⟨c, a, f, k, x, s.called g a p⟩
  | _ => .inr (s.called g a p)
def briefOf (s : State G) (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) : Flying G ⊕ State G := match s.runs[c]? with
  | some a => match a.result with
    | some (some pool) => if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then
        flying g s.runs.length (a.short ts msg) x (fastSigning a.transcript.task a.party pool ts msg) (s.briefed c a pool ts msg) else .inr s
    | _ => .inr s
  | none => .inr s
def onwardOf (s : State G) (c : ℕ) (r : Broadcast G) (x : Vals) : Flying G ⊕ State G := match s.runs[c]?, s.fast.waits.lookup c with
  | some a, some k => flying g c (a.on r) x (k r 0) (s.onward c a r)
  | _, _ => .inr s
def landing (pad : Pad G) : Flying G ⊕ State G → PMF (Response G × State G)
  | .inl F => (fixed g (pad F.a F.f F.x F.s)).map fun r => r.2.flew F.c F.a F.f F.k r.1
  | .inr s => .pure (.quiet, s)
section
variable (wide : Bool → X Vals) (pad : Pad G) (s : State G)
theorem landing_flying {c : ℕ} {a : OnlineRun G} (x : Vals) (p : PostCommit G Unit) (h : s.runs[c]? = some a) :
    fixed g (State.fastSettle (plainHooks wide pad) c x p s) = landing g pad (flying g c a x p s) := by
  rw [fixed_brief g (fun _ => rfl) x p s h, flying]
  cases p.head g <;> rfl
theorem brief_lands (c ts msg x) :
    fixed g (State.answer (plainHooks wide pad) (.fastSign c ts msg x) s) = landing g pad (briefOf g s c ts msg x) := by
  rw [answer_brief, briefOf]
  rcases s.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.result with _ | _ | pool
  · rfl
  · rfl
  dsimp only
  split_ifs
  · exact landing_flying g wide pad _ _ _ (briefed_get ..)
  · rfl
theorem onward_lands (c r x) :
    fixed g (State.answer (plainHooks wide pad) (.fastNext c r x) s) = landing g pad (onwardOf g s c r x) := by
  rw [answer_onward, onwardOf]
  rcases h : s.runs[c]? with _ | a
  · rfl
  rcases s.fast.waits.lookup c with _ | k
  · rfl
  exact landing_flying g wide pad _ _ _ (onward_get h r)
end
def Flying.call (z : Bool) (F : Flying G) : Brief.Call G := callOf z F.a F.f F.x F.s
def Flying.heard (F : Flying G) (r : Option Vals) : Response G × State G := (marked F.a F.f r F.s).flew F.c F.a F.f F.k (r.getD 0)
def fixedPad (r : Option Vals) : Pad G := fun a f _ s => pure (r.getD 0, marked a f r s)
theorem landing_fixedPad (r : Option Vals) (F : Flying G) : landing g (fixedPad r) (.inl F) = .pure (F.heard r) := PMF.pure_map ..
theorem fits_fixedPad (r : Option Vals) : Pad.Fits g (fixedPad (G := G) r) := fun a f x s y hy => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  show s.Paid a f (marked a f r s)
  unfold marked
  split_ifs with h
  · exact ⟨_, _, _, some 0, fun _ => rfl, rfl⟩
  · exact ⟨_, _, _, none, fun e => absurd (.inr e) h, rfl⟩

abbrev St (G : Setup) := World G × State G × Bool
abbrev mute : Hooks G X := plainHooks (fun _ => drawWideMask) (fixedPad none)
variable (z : Bool) (aim : Aim G)
def lands : Flying G ⊕ State G → Brief.Caller G (Response G × State G)
  | .inl F => .ask (.inr (F.call z)) fun r => .ret (F.heard r)
  | .inr s => .ret (.quiet, s)
def late (s : State G) : (y : OnlineMove G) → Brief.Caller G (y.Reply × State G)
  | .fastSign c ts msg x => lands z (briefOf g s c ts msg x)
  | .fastNext c r x => lands z (onwardOf g s c r x)
  | y => sample (fixed g (State.answer mute y s))
def firstLaw (w : World G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (s : State G × Bool) : PMF (World G × State G × Bool) :=
  ((modeOn g mute aim).firstCommit w a κ s).map fun r => (w.with I r.1, r.2)
def enters {β : Type} (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (f : Response G → β) (y : St G) : PMF (β × St G) :=
  ((laterOn G g mute).enter (y.1.entryAt I a κ) y.2).map fun r => (f r.1, y.1, r.2)
def rest (w : World G) (s : State G × Bool) {x : Move G} : MoveOutcome x → Brief.Caller G (x.Reply × St G)
  | .said r w' => .ret (r, w', s)
  | .late y f => if s.2 then sample (((laterOn G g mute).after y s).map fun r => (f r.1, w, r.2))
      else (fun r => (f r.1, w, r.2, false)) <$> late g z s.1 y
  | .pass w' a κ f => a.transcript.sid.elim (.ret (f .quiet, w', s)) fun I =>
      if (w'.committed.lookup I).isSome then sample (enters g a κ I f (w', s))
      else if s.2 ∨ ¬ w'.Sound Task.plan a.transcript then sample ((firstLaw g aim w' a κ I s).bind (enters g a κ I f))
      else .ask (.inl w'.committed.length) fun _ => sample ((firstLaw g aim w' a κ I s).bind (enters g a κ I f))
def move (x : Move G) (y : St G) : Brief.Caller G (x.Reply × St G) := .draw (y.1.ahead y.2.1.takes x) (rest g z aim y.1 y.2)
def start : St G := (.empty, GameState.init.2, false)
def caller (A : Prog (Move G) Move.Reply α) : Brief.Caller G (α × St G) := A.serve (move g z aim) start
def payAt (pay : α → State G × Bool → ℝ≥0∞) (r : α × St G) : ℝ≥0∞ := pay r.1 r.2.2
def kernel (h : Brief.Host G) (x : Move G) (y : St G × Box G) : PMF (x.Reply × St G × Box G) :=
  (lawWith h (move g z aim x y.1) y.2).map fun r => (r.1.1, r.1.2, r.2)
theorem worth_caller (h : Brief.Host G) (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) :
    Brief.worth h (payAt pay) (caller g z aim A) = Hop.val (kernel g z aim h) (fun a y => pay a y.1.2) A (start, {}) := by
  unfold Brief.worth Hop.val caller
  rw [lawWith_serve, avg_map]; rfl
def restOn (h : Brief.Host G) (w : World G) (s : State G × Bool) (b : Box G) {x : Move G} (y : MoveOutcome x) : PMF (x.Reply × St G × Box G) :=
  (lawWith h (rest g z aim w s y) b).map fun r => (r.1.1, r.1.2, r.2)
theorem kernel_eq (h : Brief.Host G) (x : Move G) (w : World G) (s : State G × Bool) (b : Box G) :
    kernel g z aim h x ((w, s), b) = (w.ahead s.1.takes x).bind (restOn g z aim h w s b) := PMF.map_bind ..
theorem lawWith_sample {β : Type} (h : Brief.Host G) (p : PMF β) (b : Box G) : lawWith h (sample p : Brief.Caller G β) b = p.map (·, b) := rfl
end MoulinHelped.Adaptive.Gap
