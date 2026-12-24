import MoulinHelped.Adaptive.Proof.HeldBase
import MoulinHelped.Adaptive.Static.Proof.Simulation.All
/-! # Rounds of four in the game with a buffer: the plan

The game is written as a program that asks a box for each message of a round of four. The box goes from pads to uniform messages, then
takes over the MAC keys and masks, and then replaces them by uniform masks. The last step is exact as long as no MAC and no verdict
misses a false value. A flag marks the call at which this happens, and the game's state then shows the lie until the end. -/
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Queue
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open MoulinHelped.Adaptive.Brief (Caller Trail Ruled Hosts boxE boxL boxR boxI)
open MoulinHelped.Adaptive.Gap
open scoped ENNReal
variable {G : Setup} {α : Type} (g : Oracles)

/-! ## The box with a flag -/
/-- The call closes round 3 on a false w whose MAC gap vanishes. Or it closes round 4, either on a false w, or with no mask on the
responses although v is false or the attempt is rejected. -/
def Cheats (b : Brief.Box G) : Brief.Ask G → Prop
  | .inr c => c.holds (b.last c) ∧ b.Last c ∧ ∃ τ ∈ c.live, let x := Brief.elt #c.dg.task.signers τ 0 (b.guards c.no) + c.got τ
      Brief.stage c.step = 2 ∧ ¬ b.True c τ ∧ x.2 = 0 ∨ Brief.stage c.step = 3 ∧
        (¬ b.True c τ ∨ x.1 = 0 ∧ ¬ ((b.err c 1 (c.live.idxOf τ)).1 = 0 ∧ c.acc (Brief.Step.gvs c.step) τ = 1))
  | _ => False
/-- The box that holds the dealt values, with a flag for such calls. -/
def watched : Hosts G (Brief.Box G × Bool) := fun x z => (boxR x z.1).map fun r => (r.1, r.2, z.2 || decide (Cheats z.1 x))
/-- With no such call the dealt values are as good as uniform masks. -/
def Honest : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : Caller G α), Ruled Brief.Ok A [] →
  Hop.val watched (fun a z => if z.2 then 0 else pay a) A ({}, false) ≤ Brief.worth boxI pay A

/-! ## The game as a program over the box -/
/-- A move at the runs of honest parties, the release of an entry, or a move of a shadow. -/
inductive Kind (x : OnlineMove G)
  | plain (y : OnlineMove G) (f : y.Reply → x.Reply) | frees (i : ℕ) (r : Broadcast G) (f : Response G → x.Reply) | idle (r : x.Reply)
def kind : (x : OnlineMove G) → Kind x
  | .next c r p => if c % 4 = 0 then .plain (.next (c / 4) r p) id else if c % 4 = 1 then .frees (c / 4) r id else .idle .quiet
  | .sign c ts msg => if c % 2 = 0 then .plain (.sign (c / 2) ts msg) id else .idle .quiet
  | x => .plain x id
/-- Entry number i, if it still waits. -/
def due (h : Held G) (i : ℕ) : Option (Entry G) := if i ∈ h.used then none else h.buf[i]?
def queue (h : Held G) (e : Entry G) : Held G := { h with buf := h.buf ++ [e.trim] }
def freed (h : Held G) (i : ℕ) (s : State G) : Held G := { h with s := s, used := i :: h.used }
abbrev Stage (G : Setup) := World G × Held G
variable (z : Bool) (aim : Aim G)
/-- A move after the commit point. Shadows change nothing here, so they are left as they are. -/
def after (h : Held G) {x : OnlineMove G} : Kind x → Caller G (x.Reply × Held G)
  | .plain y f => (fun r => (f r.1, { h with s := r.2 })) <$> late g z h.s y
  | .frees i r f => (due h i).elim (.ret (f .quiet, h)) fun e =>
      sample ((fixed g (State.enter mute (e.rehead r) h.s)).map fun y => (f y.1, freed h i y.2))
  | .idle r => .ret (r, h)
def rest (w : World G) (h : Held G) {x : Move G} : MoveOutcome x → Caller G (x.Reply × Stage G)
  | .said r w' => .ret (r, w', h)
  | .late y f => if h.lost then sample ((fixed g (Held.answer mute pure y h)).map fun r => (f r.1, w, r.2))
      else (fun r => (f r.1, w, r.2)) <$> after g z h (kind y)
  | .pass w' a κ f => a.transcript.sid.elim (.ret (f .quiet, w', h)) fun I =>
      if (w'.committed.lookup I).isSome then .ret (f .quiet, w', queue h (w'.entryAt I a κ))
      else if h.lost ∨ ¬ w'.Sound Task.plan a.transcript then .ret (f .quiet, w', { h with lost := true })
      else .ask (.inl w'.committed.length) fun _ => sample ((adds aim w' a κ).map fun v =>
        (f .quiet, w'.with I v, queue h ((w'.with I v).entryAt I a κ)))
def move (x : Move G) (y : Stage G) : Caller G (x.Reply × Stage G) := .draw (y.1.ahead y.2.s.takes x) (rest g z aim y.1 y.2)
def caller (A : Prog (Move G) Move.Reply α) : Caller G (α × Stage G) := A.serve (move g z aim) (.empty, Held.init)
def payAt (pay : α → Held G → ℝ≥0∞) (r : α × Stage G) : ℝ≥0∞ := pay r.1 r.2.2
def kernel {σ : Type} (H : Hosts G σ) (x : Move G) (y : Stage G × σ) : PMF (x.Reply × Stage G × σ) :=
  (lawWith H (move g z aim x y.1) y.2).map fun r => (r.1.1, r.1.2, r.2)
theorem val_caller {σ : Type} (H : Hosts G σ) (fin : α × Stage G → σ → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (b : σ) :
    Hop.val H fin (caller g z aim A) b = Hop.val (kernel g z aim H) (fun a y => fin (a, y.1) y.2) A ((.empty, Held.init), b) := by
  unfold Hop.val caller
  rw [lawWith_serve, avg_map]; rfl
def restOn {σ : Type} (H : Hosts G σ) (w : World G) (h : Held G) (b : σ) {x : Move G} (y : MoveOutcome x) : PMF (x.Reply × Stage G × σ) :=
  (lawWith H (rest g z aim w h y) b).map fun r => (r.1.1, r.1.2, r.2)
theorem kernel_eq {σ : Type} (H : Hosts G σ) (x : Move G) (w : World G) (h : Held G) (b : σ) :
    kernel g z aim H x ((w, h), b) = (w.ahead h.s.takes x).bind (restOn g z aim H w h b) := PMF.map_bind ..

/-- The payoff is 0 after a loss, and reads no pad, no formed message and no shadow. -/
structure Blind (pay : α → Held G → ℝ≥0∞) : Prop where
  void : ∀ a h, h.lost = true → pay a h = 0
  seen : ∀ a h u, pay a { h with s := blank h.s, ghosts := u } = pay a h
def Factor : Prop := ∀ (G : Setup) g z (pad : Pad G) H aim (pay : Win → Held G → ℝ≥0∞) A, Acts g z pad H → Opens H → Blind pay →
  worth Task.plan (mode' Task.plan (heldOn G g (fun _ => drawWideMask) pad) true aim G.maxRuns) pay A Held.init =
    Brief.worth H (payAt pay) (caller g z aim A)
def Rules : Prop := ∀ (G : Setup) (α : Type) g (z : Bool) (aim : Aim G) (A : Prog (Move G) Move.Reply α), G.Ok → (z → Bare aim) →
  Ruled (Both G) (caller g z aim A) []
def Moves : Prop := ∀ (G : Setup) g (A : Prog (Move G) Move.Reply Win), G.Ok →
  Brief.worth boxL (payAt (truePay g)) (caller g false World.ideal A) ≤ Hop.val watched
    (fun a z => if z.2 then 0 else payAt (heldPay (wide := fun _ => drawWideMask) (pad := State.ideal) g) a) (caller g true (Aim.unguarded World.ideal) A) ({}, false)

/-! ## Entries that wait -/
variable (w : World G) (ds : List (Due G)) (q : Entries G)
/-- The entry e waits in one game, and e' in the other, where the first commits added q. -/
def Waits (e e' : Entry G) : Prop := ∃ (no : ℕ) (j : Party G) (d : Transcript G) (D : Due G) (x x' : SessionId G × (Party G → OutputShares)),
  ds[no]? = some D ∧ w.committed[no]? = some x ∧ q[no]? = some x' ∧
  e = Entry.trim ⟨j, d, no, w.of no, D.told, D.raw j + x.2 j⟩ ∧ e' = Entry.trim ⟨j, d, no, w.of no, D.told, D.raw j + x'.2 j⟩ ∧
  d.task = D.base.afterCommit.task ∧ d.past.tail = D.base.afterCommit.past ∧ j ∈ (d.task.parties ∪ d.task.receivers) \ G.corrupt ∧ w.Entered D.base j
/-- The buffers hold the same entries, and each run comes from a released entry. -/
structure Queued (h h' : Held G) : Prop where
  waits : List.Forall₂ (Waits w ds q) h.buf h'.buf
  used : h'.used = h.used
  apart : h.buf.Pairwise fun e e' => e.party = e'.party → e.runNo ≠ e'.runNo
  came : ∀ b ∈ h.s.runs, ∃ i ∈ h.used, ∃ e ∈ h.buf[i]?, e.party = b.party ∧ e.runNo = b.own.1

/-! ## A lie stays -/
/-- The step x goes out on the transcript d of round r + 1 past a false value. c gives the challenges, mk the masked key and tot the secrets. -/
def Lie (key : KeyInfo) (d : Transcript G) (r : ℕ) (x : Step) (c : ℕ → Option Shared.Gauss.Chal) (mk : ℕ → Moulin.Fp) (tot : OutputShares) : Prop :=
  let ts := (d.past.getD r {}).request.1; let w := (d.past.getD (r - 1) {}).sum
  ∃ τ ∈ ts, let lie := ∃ n < 1536, (w (1536 * ts.idxOf τ + n)).2 ≠ imaged (g (.a key.rho)) τ tot n
    let gap (v : ℕ → Option Moulin.Fp) := MacField.wide (macOf d.task τ tot) + MacField.element (d.past.headD {}).sum ((ts.filter (v · ≠ none)).idxOf τ)
    match x with
    | .accept v => r = 2 ∧ v τ ≠ none ∧ lie ∧ (gap v).2 = 0
    | .release v => r = 3 ∧ v τ ≠ none ∧ (lie ∨ (gap v).1 = 0 ∧ ¬ (v τ = some (testShare d.task mk ((c τ).getD 0) τ tot) ∧
        ∑ i ∈ range 120 with Admitted d.task.row ((v τ).getD 0) i, (tot (.noise τ) (1 + i)).1 = 1))
    | _ => False
def Fooled (s : State G) (cs : List (Crowd G)) : Prop := ∃ C : Crowd G, cs[C.no]? = some C ∧ ∃ S key K, C.t = .batch S key K ∧ ∃ a ∈ s.runs, a.own.1 = C.no ∧
  ∃ r ∈ Icc 2 3, ∃ d, C.Under d ∧ C.at d = 3 + r ∧ d.Pre a.transcript ∧ s.Marked a.party d ∧
    ∃ y ∈ a.log, ∃ y' ∈ a.log, ∃ c, y'.1.step = .testValue c ∧ Lie g key d r y.1.step c (C.pool g key).maskedKey C.tot
/-- The log of a run of j holds the step that j has formed on d. -/
def InLog (s : State G) (cs : List (Crowd G)) (j : Party G) (d : Transcript G) : Prop := ∃ C : Crowd G, cs[C.no]? = some C ∧ C.Under d ∧
  ∃ S key K, C.t = .batch S key K ∧ ∃ a ∈ s.runs, a.party = j ∧ a.own.1 = C.no ∧ d.Pre a.transcript ∧ ∃ y ∈ a.log, y.1 = C.briefSent g j d key
def Logged (s : State G) (cs : List (Crowd G)) : Prop := ∀ j d, s.Marked j d → InLog g s cs j d
/-- Runs go on, and marks stay. -/
structure Onward (s s' : State G) : Prop where
  runs : ∀ a ∈ s.runs, ∃ a' ∈ s'.runs, a'.party = a.party ∧ a'.own.1 = a.own.1 ∧ a.transcript.Pre a'.transcript ∧ a.log ⊆ a'.log
  marks : ∀ j d, s.Marked j d → s'.Marked j d
def Lasts : Prop := ∀ (G : Setup) g (s : State G) wide pad, Pad.Fits g pad →
  (∀ x, ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, Onward s r.2) ∧
  ∀ e, ∀ r ∈ (fixed g (State.enter (plainHooks wide pad) e s)).support, Onward s r.2
def Caught : Prop := ∀ (G : Setup) g (w : World G) s ds p γ b b' y F v, G.Ok → Well w g s ds → Tied g w s ds p γ b b' → Logged g s (w.crowds ds) →
  flightOf g s y = some F → Cheats b' (.inr ((F.less γ).call true)) → Fooled g (F.heard (some v)).2 (w.crowds ds)
def Shows : Prop := ∀ (G : Setup) g (w : World G) s ds, G.Ok → Well w g s ds → Fooled g s (w.crowds ds) → s.Lied g
variable {g}
theorem Fooled.onward {s s' : State G} {cs cs' : List (Crowd G)} (h : Fooled g s cs) (o : Onward s s') : Fooled g s' (cs ++ cs') := by
  obtain ⟨C, hC, S, key, K, ht, a, ha, na, r, hr, d, u, n, p, m, y, hy, y', hy', l⟩ := h
  obtain ⟨a', ha', pa, na', p', sub⟩ := o.runs a ha
  exact ⟨C, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1).trans hC, S, key, K, ht, a', ha', na'.trans na, r, hr, d, u, n,
    p.trans p', pa ▸ o.marks _ _ m, y, sub hy, y', sub hy', l⟩
theorem InLog.onward {s s' : State G} {cs cs' : List (Crowd G)} {j d} (h : InLog g s cs j d) (o : Onward s s') : InLog g s' (cs ++ cs') j d := by
  obtain ⟨C, hC, u, S, key, K, ht, a, ha, pj, na, p, y, hy, l⟩ := h
  obtain ⟨a', ha', pa, na', p', sub⟩ := o.runs a ha
  exact ⟨C, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1).trans hC, u, S, key, K, ht, a', ha', pa.trans pj, na'.trans na,
    p.trans p', y, sub hy, l⟩
theorem Onward.refl (s : State G) : Onward s s := ⟨fun a ha => ⟨a, ha, rfl, rfl, .refl _, fun _ => id⟩, fun _ _ => id⟩
variable (g) in
/-- Logs hold the steps that were formed, and the flag shows a lie. -/
def Watch (s : State G) (cs : List (Crowd G)) (fl : Bool) : Prop := Logged g s cs ∧ (fl = true → Fooled g s cs)
theorem Watch.onward {s s' : State G} {cs cs' : List (Crowd G)} {fl : Bool} (h : Watch g s cs fl) (o : Onward s s')
    (new : ∀ j d, s'.Marked j d → s.Marked j d ∨ InLog g s' (cs ++ cs') j d) : Watch g s' (cs ++ cs') fl :=
  ⟨fun j d m => (new j d m).elim (fun m => (h.1 j d m).onward o) id, fun e => (h.2 e).onward o⟩

/-! ## The step from its parts -/
theorem blind_lined : Blind fun o (h : Held G) => lined g o (h.s, h.lost) :=
  ⟨fun _ _ e => if_pos (.inl e), fun a h _ => (cuts G g).1.seen a _ _ _ (seen_blank h.s)⟩
theorem blind_held {wide pad} : Blind (heldPay (G := G) (wide := wide) (pad := pad) g) :=
  ⟨fun a h e => le_antisymm ((heldPay_le g a h).trans_eq (blind_lined.void a h e)) zero_le,
    fun a h u => if_congr (State.guessed_runs rfl rfl) rfl (blind_lined.seen a h u)⟩
theorem lied_blank (s : State G) : (blank s).Lied g ↔ s.Lied g := by
  have e : (blank s).fast.marks.map (·.1) = s.fast.marks.map (·.1) := by simp only [blank, List.map_map]; rfl
  unfold State.Lied
  rw [e]; rfl
theorem blind_true : Blind (truePay (G := G) g) := by
  refine ⟨fun a h e => le_antisymm ((truePay_le g a h).trans_eq (blind_held.void a h e)) zero_le, fun a h u => ?_⟩
  exact if_congr (lied_blank h.s) rfl (blind_held.seen a h u)
theorem briefsHeld_of (factor : Factor) (rules : Rules) (moves : Moves) (honest : Honest) : BriefsHeld := by
  intro G g A hG
  refine (factor G g false _ _ _ _ A (acts_padded g) opens_eager blind_true).trans_le (le_of_le_of_eq ?_
    (factor G g true _ _ _ _ A (acts_ideal g) (opens_lazy _) blind_held).symm)
  rw [Brief.pads G _ _ _ (rules G _ g false _ A hG nofun)]
  exact (moves G g A hG).trans (honest G _ _ _ (ruled_mono (fun _ _ => And.left) _ _ (rules G _ g true _ A hG fun _ => bare_unguarded _)))
end MoulinHelped.Adaptive.Queue
