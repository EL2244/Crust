import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Witness.Fast.ShortMoves
import MoulinHelped.Witness.OnBytes.RunBytesCore
import MoulinHelped.Witness.Runs.ReadyAll
open Common.Hop MoulinMajority MoulinHelped.ByteMove.Run.OnBytes MoulinHelped.Fast.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.ByteMove.Run.OnBytes (Sup sup_map sup_eq)
open MoulinHelped.Fast.Witness (shortRun afterW heardRun heard_at pickAt chOf muOf serve_spend')
variable {G : Setup} {o : Oracles}
attribute [local irreducible] pickOffset least

def sentAt (s : State G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) : State G :=
  let y := (f.body (additiveShares a.transcript.task a.party a.own.2)).sum + 0
  { s with runs := s.runs.set c { a with log := (f, { sum := f.shown y }) :: a.log }
           fast := { s.fast with marks := ((a.party, a.transcript), y) :: s.fast.marks, waits := (c, k) :: s.fast.waits } }
theorem bare_fly {s : State G} {c a f k} (hc : s.runs[c]? = some a) (hf : f.holds (s.last a)) :
    Sup o (State.fastSettle bared c 0 (.send f k) s) (.sent { sum := f.shown ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum + 0) }, sentAt s c a f k) := by
  simp only [State.fastSettle, hc, Option.elim, bared, State.bare, if_pos hf]
  exact OnBytes.sup_pure _
theorem bare_picks (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (r : Row) (A : Mat) (mu : Bytes)
    (wt : ℕ → Option Digits) (k : (ℕ → Option Pick) → PostCommit G Unit) :
    fixed o (State.fastSettle bared c 0 (.ask (.offsets r A mu wt) k) s) = fixed o (State.fastSettle bared c 0 (k (pickAt o r A mu wt)) s) := by
  simp only [State.fastSettle, hc, Option.elim_some, bared, realHooks, id]
  rw [fixed_bind]
  simp only [State.serve]
  have nd : NoDraw (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu)) :=
    noDraw_each fun τ => by
      cases wt τ with
      | none => exact noDraw_pure _
      | some w => exact show NoDraw (pickOffset r hash A mu w) from noDraw_steer' r A mu w
  rw [fixed_map, fixed_eval o nd, PMF.pure_map, PMF.pure_bind]
  rfl
theorem bare_open {w : World G} {s : State G} {c a pool msg} (hc : s.runs[c]? = some a) (hk : a.result = some (some pool)) (hi : pool.image 0 ≠ none)
    (hm : s.attemptsSpent + 1 ≤ G.maxAttempts) (kp : a.party ∈ a.transcript.task.signers) : let f := sentW (G := G) pool.A [0] (pool.on [0])
    Sup o ((StepCall.fastSign c [0] msg 0).answer (w, s)) (.sent { sum := f.shown ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum + 0) }, w,
      sentAt (Fast.Witness.opened o s c a pool [0] msg) s.runs.length (shortRun a [0] msg) f (afterW a.transcript.task a.party pool [0] (muOf o pool msg))) := by
  intro f
  have h0 : (Fast.Witness.opened o s c a pool [0] msg).runs[s.runs.length]? = some (shortRun a [0] msg) := by simp [Fast.Witness.opened, List.length_set]
  refine OnBytes.sup_map (fun r : Response G × State G => (r.1, w, r.2)) (a := (_, _)) ?_
  simp only [State.answer, hc, hk]
  rw [if_pos ⟨by simp, by simp, by simpa using hi, by split_ifs <;> simp <;> omega, kp⟩, short_eq]
  simp only [State.fastSettle, List.getElem?_append_right, List.length_set, le_refl, Nat.sub_self, List.getElem?_cons_zero,
    Option.elim_some, bared, realHooks, id]
  unfold Sup
  rw [fixed_bind, serve_spend' o, PMF.pure_bind]
  exact bare_fly h0 trivial
theorem bare_onward {w : World G} {s : State G} {c a k r f k'} (hc : s.runs[c]? = some a) (hk : s.fast.waits.lookup c = some k)
    (e : fixed o (State.fastSettle bared c 0 (k r 0) (Fast.Witness.heard s c a r)) = fixed o (State.fastSettle bared c 0 (.send f k') (Fast.Witness.heard s c a r)))
    (hf : f.holds ((Fast.Witness.heard s c a r).last (heardRun a r))) : Sup o ((StepCall.fastNext c r 0).answer (w, s))
      (.sent { sum := f.shown ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum + 0) }, w, sentAt (Fast.Witness.heard s c a r) c (heardRun a r) f k') := by
  refine OnBytes.sup_map (fun r : Response G × State G => (r.1, w, r.2)) (a := (_, _)) ?_
  simp only [State.answer, hc, hk]
  show _ ∈ (fixed o (State.fastSettle bared c 0 (k r 0) (Fast.Witness.heard s c a r))).support
  rw [e]; exact bare_fly (heard_at s c a hc r) hf
theorem peek_picks (s : State G) (a : OnlineRun G) (r : Row) (A : Mat) (mu : Bytes) (wt : ℕ → Option Digits) (k : (ℕ → Option Pick) → PostCommit G Unit) :
    fixed o (State.peek realHooks a s (.ask (.offsets r A mu wt) k)) = fixed o (State.peek realHooks a s (k (pickAt o r A mu wt))) := by
  simp only [State.peek, realHooks, id]
  rw [fixed_bind]
  simp only [State.serve]
  have nd : NoDraw (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu)) :=
    noDraw_each fun τ => by
      cases wt τ with
      | none => exact noDraw_pure _
      | some w => exact show NoDraw (pickOffset r hash A mu w) from noDraw_steer' r A mu w
  rw [fixed_map, fixed_eval o nd, PMF.pure_map, PMF.pure_bind]
  rfl
theorem bare_peek {w : World G} {s : State G} {c r y} (u : Sup o (State.answer realHooks (.peek c r) s) (y, s)) :
    Sup o ((StepCall.move (.online (.peek c r))).answer (w, s)) (y, w, s) :=
  OnBytes.sup_map (fun r : (Step × World G) × State G => (r.1.1, r.1.2, r.2)) (a := ((y, w), s)) (OnBytes.sup_bind u (OnBytes.sup_pure _))
theorem peek_any (z : GameState G) (c r) : ∃ y, Sup o ((StepCall.move (.online (.peek c r))).answer z) (y, z) :=
  ⟨z.2.peeked o c r, bare_peek (sup_eq (fixed_peek_of o (fun _ => rfl) ..))⟩
theorem peek_at {w : World G} {s : State G} {c a k r y} (hc : s.runs[c]? = some a) (hk : s.fast.waits.lookup c = some k)
    (e : fixed o (State.peek realHooks a s (k r 0)) = .pure y) : Sup o ((StepCall.move (.online (.peek c r))).answer (w, s)) (y, w, s) := by
  refine bare_peek ?_
  rw [answer_peek, hc, hk]
  exact OnBytes.sup_map (·, s) (sup_eq e)

structure Bv (o : Oracles) (t : Task Tri) (own : Sit → OutputShares) where
  (f : ℕ → Sit → Outgoing Tri OutputShares) (k : ℕ → Sit → Broadcast Tri → (Sit → Vals) → PostCommit Tri Unit) (B : ℕ → Sit → Message Tri) (r : ℕ → Broadcast Tri)
  (c₀ : ℕ → Option Shared.Gauss.Chal)
  body : ∀ n j, B n j = { sum := (f n j).shown (((f n j).body (additiveShares t j (own j))).sum + 0) }
  next : ∀ n < 3, ∀ j (s : State Tri) c a, s.runs[c]? = some a →
    fixed o (State.fastSettle bared c 0 (k n j (r n) 0) s) = fixed o (State.fastSettle bared c 0 (.send (f (n + 1) j) (k (n + 1) j)) s)
  holds : ∀ n < 3, ∀ j, (f (n + 1) j).holds (((f n j).body (additiveShares t j (own j))).sum + 0)
  gv : ∀ n ≤ 3, ∀ j, if n = 1 then (f n j).step = .testValue c₀ ∧ (List.range 32).countP (c₀ · ≠ none) = 1 else ∀ y, (f n j).step ≠ .testValue y
  first : ∀ j (s : State Tri) a (r' : Broadcast Tri), r'.sum = (r 0).sum → fixed o (State.peek realHooks a s (k 0 j r' 0)) = .pure (.testValue c₀)
variable {t : Task Tri} {own : Sit → OutputShares} (V : Bv o t own) (no : ℕ) (past : List (Broadcast Tri))
def Bv.upto : ℕ → List (Broadcast Tri) | 0 => past | n + 1 => V.r n :: Bv.upto n
def BRun (z : GameState Tri) (j : Sit) (e n : ℕ) : Prop := (∃ x ∈ z.2.runs[e]?, x.party = j ∧ x.own = (no, own j) ∧ x.transcript = ⟨t, V.upto past n⟩ ∧
    x.log.map (·.2) = ((List.range (n + 1)).map (V.B · j)).reverse ∧ x.log.head? = some (V.f n j, V.B n j)) ∧
  z.2.fast.waits.lookup e = some (V.k n j) ∧ z.2.fast.marks.lookup (j, ⟨t, V.upto past n⟩) = some (((V.f n j).body (additiveShares t j (own j))).sum + 0)
def BKeeps (j : Sit) (e : ℕ) (z z' : GameState Tri) : Prop := z'.1 = z.1 ∧ z'.2.stored = z.2.stored ∧ z'.2.reports = z.2.reports ∧
  (∀ e' ≠ e, z'.2.fast.waits.lookup e' = z.2.fast.waits.lookup e') ∧ ∀ i ≠ j, ∀ d, z'.2.fast.marks.lookup (i, d) = z.2.fast.marks.lookup (i, d)
variable {V no past}
theorem BRun.frame {z z' i j e e' n} (R : BRun V no past z i e' n) (k : BKeeps j e z z') (r : z'.2.runs[e']? = z.2.runs[e']?) (a : e' ≠ e) (b : i ≠ j) :
    BRun V no past z' i e' n := ⟨r ▸ R.1, (k.2.2.2.1 _ a).trans R.2.1, (k.2.2.2.2 _ b _).trans R.2.2⟩
theorem lookup_filter {β : Type} {c e : ℕ} (ne : e ≠ c) : ∀ l : List (ℕ × β), (l.filter (·.1 ≠ c)).lookup e = l.lookup e
  | [] => rfl
  | (a, b) :: l => by
    by_cases u : a = c
    · subst u; rw [List.filter_cons_of_neg (by simp), lookup_filter ne l, List.lookup_cons, beq_false_of_ne ne]
    · rw [List.filter_cons_of_pos (by simpa using u), List.lookup_cons, List.lookup_cons, lookup_filter ne l]
theorem brief_next {z j e n} (u : n < 3) (R : BRun V no past z j e n) : ∃ z', Sup o ((StepCall.fastNext e (V.r n) 0).answer z) (.sent (V.B (n + 1) j), z') ∧
    BKeeps j e z z' ∧ z'.2.runs.length = z.2.runs.length ∧ (∀ e' ≠ e, z'.2.runs[e']? = z.2.runs[e']?) ∧ BRun V no past z' j e (n + 1) := by
  obtain ⟨w, s⟩ := z
  obtain ⟨⟨x, hx, rfl, x2, x3, x4, -⟩, wt, mk⟩ := R
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have st := bare_onward (o := o) (w := w) (r := V.r n) hx wt (V.next n u x.party _ e _ (heard_at s e x hx _)) (by
    have : (Fast.Witness.heard s e x (V.r n)).last (heardRun x (V.r n)) = ((V.f n x.party).body (additiveShares t x.party (own x.party))).sum + 0 :=
      by show (s.fast.marks.lookup (x.party, x.transcript)).getD 0 = _; rw [x3]; exact congrArg (Option.getD · 0) mk
    exact this ▸ V.holds n u x.party)
  have bd : (⟨⟩ : Unit) = ⟨⟩ → V.B (n + 1) x.party =
      { sum := (V.f (n + 1) x.party).shown (((V.f (n + 1) x.party).body (additiveShares x.transcript.task x.party x.own.2)).sum + 0) } := fun _ => by rw [V.body, x2, x3]
  refine ⟨(w, sentAt (Fast.Witness.heard s e x (V.r n)) e (heardRun x (V.r n)) (V.f (n + 1) x.party) (V.k (n + 1) x.party)), by rw [bd rfl]; exact st, ⟨rfl, rfl, rfl, fun e' ne => ?_, fun i ne d => ?_⟩, by simp [sentAt, Fast.Witness.heard], fun e' ne => ?_,
    ⟨{ heardRun x (V.r n) with log := (V.f (n + 1) x.party, _) :: x.log }, List.getElem?_set_self (by simpa [Fast.Witness.heard] using lt), rfl, x2, by simp only [heardRun, x3]; rfl, ?_, congrArg (fun y => some (V.f (n + 1) x.party, y)) (bd rfl).symm⟩,
    by simp [sentAt], ?_⟩
  · simp only [sentAt, Fast.Witness.heard]; rw [List.lookup_cons, beq_false_of_ne ne]; exact lookup_filter ne _
  · simp only [sentAt, Fast.Witness.heard]; rw [List.lookup_cons, beq_false_of_ne (by simp [heardRun, ne])]
  · simp only [sentAt, Fast.Witness.heard]; rw [List.getElem?_set_ne ne.symm, List.getElem?_set_ne ne.symm]
  · rw [List.range_succ, List.map_append, List.reverse_append, ← x4]; exact congrArg (· :: _) (bd rfl).symm
  · simp only [sentAt, heardRun, x2, x3]; exact List.lookup_cons_self
end MoulinHelped.ByteMove.Run.Sign
