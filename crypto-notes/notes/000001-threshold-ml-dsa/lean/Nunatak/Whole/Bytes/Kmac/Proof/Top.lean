import Nunatak.Whole.Bytes.Kmac.Proof.Transfer
import Nunatak.Whole.Kmac.Proof.Top
/-! # The two solvers of key generation's byte game read one entry at each name -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Whole.Kmac (atRun isRecord Rds step_reads)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {L L' : ℕ} {H : Type} (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (c : Party) (expandA : Rho → Mat)

abbrev Rec (G : FieldQ) (L L' : ℕ) := Both L L' × KRec G
/-- The calls of a solver's game, with the oracles last. -/
def swap : (x : Keygen.Call G κ ⊕ H × Name) → Prog ((Empty ⊕ H × Name) ⊕ Keygen.Call G κ)
    (Two (Two (fun _ => Unit) fun _ => Rec G L L') Keygen.Call.Reply) (Two Keygen.Call.Reply (fun _ => Rec G L L') x)
  | .inl x => call (R := Two (Two (fun _ => Unit) fun _ => Rec G L L') Keygen.Call.Reply) (.inr x)
  | .inr y => call (R := Two (Two (fun _ => Unit) fun _ => Rec G L L') Keygen.Call.Reply) (.inl (.inr y))
/-- The program does not see the mask, and makes at most n calls at names of key generation. -/
def Ok {α : Type} (p : GProg G κ (H × Name) (fun _ => Rec G L L') α) (n : ℕ) : Prop :=
  (p.via swap).via (Wire.beside masking) = p.via swap ∧ (p.via swap).Calls (Sum.elim atRun fun _ => false) n
section Ok
variable {α β : Type} {p : GProg G κ (H × Name) (fun _ => Rec G L L') α} {a b n : ℕ}
theorem Ok.pure (x : α) : Ok (pure x : GProg G κ (H × Name) (fun _ => Rec G L L') α) n := ⟨rfl, trivial⟩
theorem Ok.mono (h : Ok p a) (l : a ≤ n) : Ok p n := ⟨h.1, h.2.mono l⟩
theorem Ok.bind {f : α → GProg G κ (H × Name) (fun _ => Rec G L L') β} (h : Ok p a) (hf : ∀ x, Ok (f x) b) (l : a + b ≤ n) :
    Ok (p >>= f) n := by
  refine ⟨?_, ?_⟩ <;> rw [via_bind]
  · rw [via_bind, h.1]; exact congrArg _ (funext fun x => (hf x).1)
  · exact h.2.bind_le (fun x => (hf x).2) l
theorem Ok.map (h : Ok p n) (f : α → β) : Ok (f <$> p) n := by
  rw [← bind_pure_comp]; exact h.bind (b := 0) (fun _ => .pure _) le_rfl
theorem Ok.serve {Q σ : Type} {R : Q → Type} {q : Prog Q R α} {o : Q → Bool}
    {h : (x : Q) → σ → GProg G κ (H × Name) (fun _ => Rec G L L') (R x × σ)} (hq : q.Calls o n)
    (hh : ∀ x s, Ok (h x s) (a * (o x).toNat)) (s : σ) : Ok (q.serve h s) (a * n) := by
  refine ⟨?_, ?_⟩ <;> rw [via_serve]
  · rw [via_serve]; exact congrArg (q.serve · s) (funext fun x => funext fun s => (hh x s).1)
  · exact hq.serve (fun x s => (hh x s).2) s
theorem Ok.lookup {N : Type} (T : N → Option (Rec G L L')) (x : N) :
    Ok (lookupRec T x : GProg G κ (H × Name) (fun _ => Rec G L L') _) n := by
  unfold lookupRec; split
  exacts [.pure _, ⟨rfl, fun _ => trivial⟩]
end Ok
/-- A source of records that is the function, a table, or one outer call at the name. -/
def Plain {J : Type} (src : Source G κ (Both L L') (H × Name) (fun _ => Rec G L L') J) : Prop :=
  src = .byF ∨ src = .random ∨ ∃ f : J → H, src = .outer fun j x => outerCall (f j, x)
section One
variable {m : Mode G κ (Both L L') (H × Name) fun _ => Rec G L L'} (hm : m.kem = .uniform ∧ Plain m.pair ∧ Plain m.vals)
include hm
theorem answer_ok (r i x T) : Ok (Keygen.answer prf c m r i x T) (1 * (isRecord x).toNat) := by
  obtain ⟨h1, h2, h3⟩ := hm
  cases x
  case oracle x => exact ⟨rfl, le_rfl, fun _ => trivial⟩
  case decaps j ct => simp only [Keygen.answer, h1]; split <;> exact ⟨rfl, trivial⟩
  case derive p ss s =>
    simp only [Keygen.answer]
    split
    swap; · exact ⟨rfl, trivial⟩
    rcases h2 with e | e | ⟨f, e⟩ <;> rw [e]
    · exact ⟨rfl, trivial⟩
    · exact ((Ok.lookup ..).map _).map _
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  case seed p k' s =>
    simp only [Keygen.answer]
    split
    swap; · exact ⟨rfl, trivial⟩
    rcases h3 with e | e | ⟨f, e⟩ <;> rw [e]
    · exact ⟨rfl, trivial⟩
    · exact ((Ok.lookup ..).map _).map _
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  all_goals exact ⟨rfl, trivial⟩
theorem linkAt_ok (st p x T) : Ok (Keygen.Wire.linkAt prf c m st p x T) 1 := by
  unfold Keygen.Wire.linkAt
  split
  swap; · exact .pure _
  rcases hm.2.2 with e | e | ⟨f, e⟩ <;> rw [e]
  · exact ⟨rfl, trivial⟩
  · exact ((Ok.lookup ..).map _).map _
  · exact ⟨rfl, le_rfl, fun _ => trivial⟩
omit hm in
theorem heads_reads (st : PState G κ) (r j) : (Keygen.Wire.headsFrom st r j).run.Calls isRecord 40 := by
  suffices Rds (Keygen.Wire.headsFrom st r j) 40 from this.calls
  unfold Keygen.Wire.headsFrom
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
theorem linkHost_ok (r i rd j w x T) :
    Ok (Keygen.Wire.linkHost Mac prf c m .byRecord r i rd j w x T) (40 * (true : Bool).toNat) := by
  cases x <;> simp only [Keygen.Wire.linkHost, ite_self]
  · exact ((linkAt_ok prf c hm ..).map _).mono (by decide)
  · exact ((linkAt_ok prf c hm ..).map _).mono (by decide)
  · exact Ok.serve (a := 1) (heads_reads ..) (fun x T => answer_ok prf c hm r i x T) T
omit hm in
theorem arrive_calls (ρ sid r j i x) : (Keygen.Wire.arrive (κ := κ) D nm ρ sid r j i x).Calls (fun _ => true) 3 := by
  cases x
  · trivial
  refine Prog.Calls.map ?_
  unfold Keygen.Wire.unwrap
  dsimp only
  split
  swap; · trivial
  refine ⟨by simp, fun _ => ?_⟩
  show Prog.Calls _ (match D.dec _ _ _ _ _ with | none => _ | some b => _) _
  split
  · trivial
  refine ⟨by simp, fun o => ?_⟩
  cases o
  · trivial
  · exact ⟨by simp, fun _ => trivial⟩
omit hm in
theorem travel_calls (sid o) : (Keygen.Wire.travel (κ := κ) D nm sid o).Calls (fun _ => true) 2 := by
  unfold Keygen.Wire.travel
  split
  · exact Prog.Calls.map ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
  · trivial
theorem deliver_ok (r i bad honest xs) : Ok (Keygen.Wire.deliver D nm Mac prf c expandA m .byRecord r i bad honest xs) 1000 := by
  have take (j T) := Ok.serve (arrive_calls (κ := κ) D nm (r.party i).roles (r.party i).sid ((r.party i).stage - 1) j i (xs j))
    (fun x T => linkHost_ok Mac prf c hm r i ((r.party i).stage - 1) j j x T) T
  have rcv : Ok (Keygen.Wire.receive D nm Mac prf c m .byRecord r i bad honest xs) 240 := by
    unfold Keygen.Wire.receive
    dsimp only
    split
    · exact .pure _
    · exact (take _ _).bind (b := 120) (fun _ => (take _ _).bind (b := 0) (fun _ => .pure _) le_rfl) le_rfl
  have snd (r rd out) : Ok (Keygen.Wire.send D nm Mac prf c m .byRecord r i rd out) 160 := by
    have put (j T) := Ok.serve (travel_calls D nm (r.party i).sid (out j)) (fun x T => linkHost_ok Mac prf c hm r i rd j i x T) T
    exact (put _ _).bind (b := 80) (fun _ => (put _ _).bind (b := 0) (fun _ => .pure _) le_rfl) le_rfl
  unfold Keygen.Wire.deliver
  refine rcv.bind (b := 660) (fun ⟨ib, r'⟩ => Ok.bind (a := 500) (b := 160) ?_ (fun ⟨o, r''⟩ => ?_) le_rfl) (by decide)
  · cases ib
    · exact .pure _
    · exact (Ok.serve (a := 1) (step_reads ..) (fun x T => answer_ok prf c hm r' i x T) _).map _
  · cases o
    exacts [.pure _, (snd ..).map _]
end One
variable {mode : ℕ → Mode G κ (Both L L') (H × Name) fun _ => Rec G L L'}
  (hm : ∀ k, (mode k).kem = .uniform ∧ Plain (mode k).pair ∧ Plain (mode k).vals)
include hm
theorem host_ok (x s) : Ok (Keygen.Wire.host D nm Mac prf c expandA mode (fun _ => .byRecord) x s)
    (1000 * (x matches .inr (.deliver ..)).toNat) := by
  rcases x with x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ _ _ => trivial⟩
  · simp only [Keygen.Wire.host]
    split
    · exact .pure _
    split
    exacts [.pure _, (deliver_ok D nm Mac prf c expandA (hm k) ..).map _]
  · exact ⟨rfl, trivial⟩
  · simp only [Keygen.Wire.host, Keygen.host]
    split
    · exact ⟨rfl, trivial⟩
    split
    · exact ⟨rfl, trivial⟩
    split
    swap; · exact ⟨rfl, trivial⟩
    rcases (hm k).2.2 with e | e | ⟨f, e⟩ <;> rw [e]
    · exact ⟨rfl, trivial⟩
    · exact (((Ok.lookup ..).map _).bind (a := 0) (b := 0) (fun _ => .pure _) le_rfl).map _
    · exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact ⟨rfl, trivial⟩
theorem solver_mask (A : Keygen.Wire.Adversary G κ (Raw L)) :
    (aside Keygen.Call.law ((Keygen.Wire.play D nm Mac prf c expandA mode (fun _ => .byRecord) A).via swap)).via masking =
    aside Keygen.Call.law ((Keygen.Wire.play D nm Mac prf c expandA mode (fun _ => .byRecord) A).via swap) := by
  rw [Wire.via_aside]
  simp only [Keygen.Wire.play, via_map, via_serve, fun x s => (host_ok D nm Mac prf c expandA hm x s).1]
theorem solver_calls {A : Keygen.Wire.Adversary G κ (Raw L)} {n : ℕ} (hA : A.Calls (fun x => x matches .inr (.deliver ..)) n) :
    (aside Keygen.Call.law ((Keygen.Wire.play D nm Mac prf c expandA mode (fun _ => .byRecord) A).via swap)).Calls atRun (1000 * n) := by
  refine aside_calls _ ?_
  rw [Keygen.Wire.play, via_map, via_serve]
  exact (hA.serve (fun x s => ((host_ok D nm Mac prf c expandA hm x s).2).mono
    (by rcases x with _ | _ | _ | _ | _ | _ <;> exact le_rfl)) _).map
omit hm
theorem shared_eq (A : Keygen.Wire.Adversary G κ (Raw L)) : Keygen.Wire.toPrfShared D nm Mac prf c expandA A = aside Keygen.Call.law
    ((Keygen.Wire.play D nm Mac prf c expandA (fun k => ⟨.uniform, .outer fun _ x => outerCall (k, x), .byF⟩)
      (fun _ => .byRecord) A).via swap) :=
  congrArg (fun k => aside Keygen.Call.law (Prog.via k _)) (funext fun x => by cases x <;> rfl)
theorem pair_eq (A : Keygen.Wire.Adversary G κ (Raw L)) : Keygen.Wire.toPrfPair D nm Mac prf c expandA A = aside Keygen.Call.law
    ((Keygen.Wire.play D nm Mac prf c expandA (fun k => ⟨.uniform, .random, .outer fun s x => outerCall ((k, s), x)⟩)
      (fun _ => .byRecord) A).via swap) :=
  congrArg (fun k => aside Keygen.Call.law (Prog.via k _)) (funext fun x => by cases x <;> rfl)
theorem blind : Blind := fun G κ L L' D nm Mac prf c expandA A => by
  rw [shared_eq, pair_eq]
  exact ⟨solver_mask D nm Mac prf c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩) A,
    solver_mask D nm Mac prf c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩) A⟩
theorem keyedTerms : Keyed := fun G κ L L' d D nm Mac K c expandA A n q hA => by
  have h1 := term_le d K (blind G κ L L' D nm Mac (joint L K (design L' d K)) c expandA A).1 (n := n) (by
    rw [shared_eq]; exact solver_calls D nm Mac _ c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩) hA)
  have h2 := term_le d K (blind G κ L L' D nm Mac (joint L K (design L' d K)) c expandA A).2 (n := n) (by
    rw [pair_eq]; exact solver_calls D nm Mac _ c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩) hA)
  have : (n : ℝ) / 2 ^ 306 = n / 2 ^ 307 + n / 2 ^ 307 := by
    rw [show (2 : ℝ) ^ 307 = 2 ^ 306 * 2 from pow_succ _ _]; generalize (2 : ℝ) ^ 306 = x; ring
  simp only [keygenLoss, kmacLoss]
  linarith
end Nunatak.Whole.Bytes.Kmac
