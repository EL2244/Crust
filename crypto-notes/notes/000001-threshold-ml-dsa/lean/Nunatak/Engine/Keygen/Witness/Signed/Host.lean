import Nunatak.Engine.Keygen.Statement.Signed
import Nunatak.Engine.Keygen.Witness.Bind
import Nunatak.Whole.Proof.Natural
/-! # The game with signed broadcasts under a signer that draws nothing -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed.Witness
open Classical Function Common Nunatak.Protocol Honest
open Keygen.Control (Steps Fine start fine_start result_map mean_update)
open Wire (pairUp)
open Wire.Witness (wired Ready wired_left)
open Bind (Sent helloOf OProg Draws draws started blank act got digestOf nextRun noteAfter hears third_facts peer_of)
open Bind.Witness (sentBy sentBy_at Wired Early Walks result_act result_got pair_inbox first_at)
open Nunatak.Whole (leaves_all leaves_bind leaves_map leaves_mono leaves_via leaves_serve)
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb α : Type} {L : ℕ}

theorem closed_pure {p : Prog Empty (fun _ => Unit) Prop} (h : NoDraw p) : p = pure (Leaves id p) := by
  cases p with
  | ret a => rfl
  | draw l k => cases h
  | ask e k => exact e.elim
theorem law_shut {Q : Type} {R : Q → Type} (E : Env Q R) {P : α → Prop} {p : Prog Empty (fun _ => Unit) α} (hp : Leaves P p)
    {f : α → Prog Q R Prop} {ε : ℝ≥0∞} (h : ∀ a, P a → E.law (f a) True ≤ ε) : E.law (shut p >>= f) True ≤ ε := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih =>
    have e : shut (Q := Q) (R := R) (.draw l k) >>= f = sample l >>= fun b => shut (k b) >>= f := rfl
    rw [e, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    exact mean_le _ fun b _ => (mean_ind_true ..).trans_le (ih b (hp b))
  | ask e k => exact e.elim

variable (c : Party) (code : Party → Said κ → Bytes) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ)
  (pk : Party → Γ.PK) (sg : Party → Bytes → Option Γ.Sig)
/-- The runs of the game. -/
abbrev Runs (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) (L : ℕ) := List (Run G κ Γ (Yb × Wire.Link L))
/-- The verdict of the check, for a verifier that draws nothing. -/
def Chk (own : Option Str64) (i : Party) (d : Str64) : Option (Said κ × Γ.Sig) → Prop
  | none => False
  | some m => own = some d ∧ m.1.1 = d ∧ Leaves id (Γ.verify (pk (third i c)) (code (third i c) m.1) m.2)
theorem check_eq (h : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) (own i d msg) :
    check c code pk own i d msg = pure (Chk c code pk own i d msg) := by
  rcases msg with _ | m
  · rfl
  · rw [check, closed_pure (h ..)]; rfl
/-- Signatures by a fixed function. -/
def answers : (x : Call G κ ⊕ Party × Bytes) → OProg G κ (Two Call.Reply (fun _ => Option Γ.Sig) x)
  | .inl x => call x
  | .inr y => pure (sg y.1 y.2)
theorem oracle_answers (p : OProg G κ α) : (p.via oracle : SProg G κ Γ α).via (answers sg) = p := by
  rw [via_via]
  exact (congrArg (p.via ·) (funext fun x => via_call ..)).trans (via_self p)
variable [Fintype Yb] [Nonempty Yb]
/-- The honest parties with these signatures. -/
def hostAt (x : Call G κ ⊕ Ask G κ Γ Yb) (s : Runs G κ Γ Yb L) : OProg G κ (Two Call.Reply Ask.Reply x × Runs G κ Γ Yb L) :=
  (host c code C nm Mac F expandA dg pk x s).via (answers sg)
variable (s : Runs G κ Γ Yb L) (r : Run G κ Γ (Yb × Wire.Link L)) (i : Party) (bad : Option (Msg G κ)) (peer : Option (Hello κ))
  (ik : Γ.PK) (d : Str64) (msg : Option (Said κ × Γ.Sig)) (xs : Party → Option Bytes)
/-- The check passes. -/
def Ok : Prop := (r.run.party i).stage = 2 ∧ Chk c code pk (r.note.digest i) i d msg
/-- The input of a delivery, and the step on it. -/
def moves : OProg G κ (Option (Sent G κ) × Option (Outbox G κ × PState G κ)) :=
  (if (r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2 then
      pure (given c (r.run.party i).stage i bad peer msg (Ok c code pk r i d msg))
    else if (r.run.party i).stage ≤ 2 then pure (some (inboxOf c r.run i bad false))
    else got c C nm Mac F (r.run.coins i) (r.run.party i) i xs) >>= act c C nm Mac F expandA (r.run.coins i) (r.run.party i) i
/-- The run that the note names. -/
def origin : Option ℕ := if Ok c code pk r i d msg then msg.bind fun m => source c s (third i c) m.1 else none
/-- The answer and the run after a delivery. -/
def ends (y : Option (Sent G κ) × Option (Outbox G κ × PState G κ)) (g : Option Str64) :
    Option (Sent G κ × Option (Str64 × Option Γ.Sig)) × Run G κ Γ (Yb × Wire.Link L) :=
  let src := origin c code pk s r i d msg
  let v := nextRun c (s.map Run.base) r.base i bad peer d src y.1 (r.run.after i (r.run.party i).stage y.2) g
  let σ := if (r.run.party i).stage = 1 then (said c v i).bind fun w => sg i (code i w) else none
  (y.1.map fun o => (o, g.map (·, σ)),
    ⟨v.run, v.note, if Ok c code pk r i d msg ∧ src = none then update r.note.forged i msg else r.note.forged,
      if (r.run.party i).stage = 1 then update r.note.head i (some (false, update pk c ik)) else r.note.head, r.note.abroad⟩)
theorem deliver_at (h : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) :
    (deliver c code C nm Mac F expandA dg pk s r i bad peer ik d msg xs).via (answers sg) =
      moves c code C nm Mac F expandA pk r i bad peer d msg xs >>= fun y => ends c code pk sg s r i bad peer ik d msg y <$>
        digestOf c (dg (false, update pk c ik)) i bad peer y.1 (r.run.party i).stage r.note.toNote := by
  unfold deliver moves ends origin
  dsimp only
  by_cases h₂ : (r.run.party i).stage = 2
  · have ok : Ok c code pk r i d msg = Chk c code pk (r.note.digest i) i d msg := propext ⟨And.right, fun x => ⟨h₂, x⟩⟩
    have h₁ : ¬ (r.run.party i).stage = 1 := by omega
    simp only [if_pos h₂, if_pos (Or.inr h₂ : (r.run.party i).stage = 1 ∨ _), if_neg h₁, check_eq c code pk h, shut, via_pure,
      pure_bind, Bind.take_eq, Bind.mark_eq, via_bind, oracle_answers, bind_map_left, ok, Option.map_map, comp_def]
    rfl
  have sig (w : Option (Said κ)) : (w.elim (pure none) fun w => outerCall (i, code i w) : SProg G κ Γ _).via (answers sg) =
      pure (w.bind fun w => sg i (code i w)) := by rcases w with _ | w <;> rfl
  have ok : Ok c code pk r i d msg = False := propext ⟨fun x => h₂ x.1, False.elim⟩
  by_cases h₁ : (r.run.party i).stage = 1
  · simp only [if_neg h₂, if_pos (Or.inl h₁ : _ ∨ (r.run.party i).stage = 2), if_pos h₁,
      pure_bind, Bind.take_eq, Bind.mark_eq, via_bind, oracle_answers, bind_map_left, ok, Option.map_map, comp_def, if_false,
      false_and, sig]
    rfl
  · simp only [if_neg h₂, if_neg (not_or.2 ⟨h₁, h₂⟩), if_neg h₁, via_pure,
      pure_bind, Bind.wire_eq, Bind.mark_eq, via_bind, oracle_answers, bind_map_left, ok, Option.map_map, comp_def, bind_assoc,
      if_false, false_and]
    exact congrArg _ (funext fun _ => rfl)
theorem host_deliver (h : ∀ pk m σ, NoDraw (Γ.verify pk m σ)) {k : ℕ} (e : s[k]? = some r) (live : ¬ (i = c ∨ (r.run.party i).done)) :
    hostAt c code C nm Mac F expandA dg pk sg (.inr (.deliver k i bad peer ik d msg xs)) s =
      moves c code C nm Mac F expandA pk r i bad peer d msg xs >>= fun y =>
        (fun g => let z := ends c code pk sg s r i bad peer ik d msg y g; (z.1, s.set k z.2)) <$>
          digestOf c (dg (false, update pk c ik)) i bad peer y.1 (r.run.party i).stage r.note.toNote := by
  simp only [hostAt, host, e, if_neg live, via_map, deliver_at c code C nm Mac F expandA dg pk sg s r i bad peer ik d msg xs h,
    map_bind, Functor.map_map]
theorem host_share (k : ℕ) : hostAt c code C nm Mac F expandA dg pk sg (.inr (.share k i)) s =
    pure (Bind.shareOf c (s.map Run.run) k i, s) := by
  have := Bind.host_eq (X := Party × Bytes) (RX := fun _ => Option Γ.Sig) c C nm Mac F expandA flat (.inr (.share k i)) (s.map Run.base)
  simp only [Bind.host, Bind.hostOn, List.map_map] at this
  simp only [hostAt, host, read, this]
  rfl
theorem serve_oracle (p : OProg G κ α) :
    (p.via (oracle (RX := Ask.Reply))).serve (hostAt c code C nm Mac F expandA dg pk sg) s = (·, s) <$> p := by
  rw [serve_via]
  simp only [oracle, serve_call, hostAt, host, via_map, via_call, answers, serve_still, via_self]
end Nunatak.Engine.Keygen.Signed.Witness
