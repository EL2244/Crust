import Gyre.Records.Late.Proof.StepSay
/-! # Steps that extend a transcript: sums, coin, pass and message -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

/-- Process `n` takes the event `e`, and its transcript gets the digest `d`. -/
def nextState (s : State κ) (n : ℕ) (x : Proc κ) (V : Seen κ) (e : Event p) (d : κ.Digest) : State κ :=
  { s with procs := s.procs.set n { x with seen := some { V with rest := V.rest ++ [e], V := d } } }

variable (F Γ H E) in
/-- What a move that extends a transcript does, given the test that the place must pass and the event. -/
def lateExtend (T : (x : In κ) → x.Out) (s : State κ) (n : ℕ) (ok : Proc κ → Seen κ → Plan Fq → Prop) (e : Seen κ → Event p)
    (pre : Seen κ → List (Entry κ)) (l : List (Entry κ)) : State κ × List (Entry κ) := match s.procs[n]? with
  | some x => match x.batch, x.halted, x.seen with
    | some _, false, some V => if ok x V (place Γ H E s x).1 then
        (nextState s n x V (e V) (digest F T (.next V.V (e V))), .datum (.next V.V (e V)) (digest F T (.next V.V (e V))) :: (pre V ++ l))
      else (s, l)
    | _, _, _ => (s, l)
  | none => (s, l)

def okSums (o : List Fq) : Proc κ → Seen κ → Plan Fq → Prop := fun _ _ c => ∃ v k, c = .sum v k ∧ o.length = v.length
theorem late_sums (hook : Hook κ Q R σ) (ω : Draws κ) (n : ℕ) (o : List Fq) (s : State κ) (z : σ) (T : (x : In κ) → x.Out)
    (l : List (Entry κ)) : (drive F Γ H E hook ω (.sums n o) s z).serve (resolveT F T) l =
      pure (([], (lateExtend F Γ H E T s n (okSums o) (fun _ => .sums o) (fun _ => []) l).1, z), (lateExtend F Γ H E T s n (okSums o) (fun _ => .sums o) (fun _ => []) l).2) := by
  unfold lateExtend
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      cases hh : x.halted <;> cases hV : x.seen <;> cases c <;>
        simp [drive, Move.proc, hx, hb, step, hp, hh, hV, okSums, hash, resolveT, nextState] <;> split_ifs <;> simp_all

def okAsk : Proc κ → Seen κ → Plan Fq → Prop := fun _ _ c => ∃ k, c = .ask k
theorem late_message (hook : Hook κ Q R σ) (ω : Draws κ) (n : ℕ) (m : Bytes) (s : State κ) (z : σ) (T : (x : In κ) → x.Out)
    (l : List (Entry κ)) : (drive F Γ H E hook ω (.message n m) s z).serve (resolveT F T) l =
      pure (([], (lateExtend F Γ H E T s n okAsk (fun _ => .message m) (fun _ => []) l).1, z),
        (lateExtend F Γ H E T s n okAsk (fun _ => .message m) (fun _ => []) l).2) := by
  unfold lateExtend
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      cases hh : x.halted <;> cases hV : x.seen <;> cases c <;> simp [drive, Move.proc, hx, hb, step, hp, hh, hV, okAsk, hash, nextState]
def okCoin : Proc κ → Seen κ → Plan Fq → Prop := fun _ _ c => ∃ k, c = .coin k
theorem late_coin (hook : Hook κ Q R σ) (ω : Draws κ) (n : ℕ) (s : State κ) (z : σ) (T : (x : In κ) → x.Out)
    (l : List (Entry κ)) : (drive F Γ H E hook ω (.coin n) s z).serve (resolveT F T) l =
      pure (([], (lateExtend F Γ H E T s n okCoin (fun V => .coin (T (.challenge V.V))) (fun V => [.read (.challenge V.V) (T (.challenge V.V))]) l).1, z),
        (lateExtend F Γ H E T s n okCoin (fun V => .coin (T (.challenge V.V))) (fun V => [.read (.challenge V.V) (T (.challenge V.V))]) l).2) := by
  unfold lateExtend
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      cases hh : x.halted <;> cases hV : x.seen <;> cases c <;> simp [drive, Move.proc, hx, hb, step, hp, hh, hV, okCoin, hash, look, nextState]
/-- A pass needs the process's own vouch and `T` valid vouches. -/
def okPass (s : State κ) : Proc κ → Seen κ → Plan Fq → Prop := fun x V c => (∃ k, c = .echo k) ∧
  Claim.vouch V.V ∈ x.said.map (·.1) ∧ ∃ b ∈ x.batch, x.job.com.T ≤ #{i | s.valid b.1 b.2 (.vouch V.V) i}
theorem late_pass (hook : Hook κ Q R σ) (ω : Draws κ) (n : ℕ) (s : State κ) (z : σ) (T : (x : In κ) → x.Out)
    (l : List (Entry κ)) : (drive F Γ H E hook ω (.pass n) s z).serve (resolveT F T) l =
      pure (([], (lateExtend F Γ H E T s n (okPass s) (fun _ => .echoed) (fun _ => []) l).1, z),
        (lateExtend F Γ H E T s n (okPass s) (fun _ => .echoed) (fun _ => []) l).2) := by
  unfold lateExtend
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      cases hh : x.halted <;> cases hV : x.seen <;> cases c <;> simp [drive, Move.proc, hx, hb, step, hp, hh, hV, okPass, hash, nextState] <;>
        split_ifs <;> simp_all

theorem nextState_blank (s : State κ) (n : ℕ) (x : Proc κ) (V : Seen κ) (e : Event p) (d : κ.Digest) :
    nextState s.blank n x.blank V e d = (nextState s n x V e d).blank := by
  simp [nextState, State.blank, List.map_set]; rfl
/-- The shadow extends its transcript as the process does. -/
theorem extend_blank (G : Γ.Good) (T T' : (x : In κ) → x.Out) (s : State κ) (n : ℕ) (ok ok' : Proc κ → Seen κ → Plan Fq → Prop)
    (e : Seen κ → Event p) (pre : Seen κ → List (Entry κ)) (l : List (Entry κ))
    (hok : ∀ x V, ok' x.blank V (place Γ H E s.blank x.blank).1 ↔ ok x V (place Γ H E s x).1) (hd : ∀ a, digest F T' a = digest F T a) :
    lateExtend F Γ H E T' s.blank n ok' e pre l =
      ((lateExtend F Γ H E T s n ok e pre l).1.blank, (lateExtend F Γ H E T s n ok e pre l).2) := by
  unfold lateExtend
  cases hx : s.procs[n]? with
  | none => simp [hx]
  | some x =>
    have hxb : s.blank.procs[n]? = some x.blank := by simp [hx]
    rw [hxb]
    simp only [blank_batch, blank_halted, blank_seen]
    cases x.batch <;> cases x.halted <;> cases hV : x.seen <;> try rfl
    rename_i b V
    by_cases h : ok x V (place Γ H E s x).1
    · dsimp only; rw [if_pos ((hok x V).2 h), if_pos h, hd, nextState_blank]
    · dsimp only; rw [if_neg (mt (hok x V).1 h), if_neg h]

variable {Q : Type} {R : Q → Type}
theorem engine_sums (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (o : List Fq) (s : Reshare.State p) (z : σ) :
    Reshare.answer Γ H E hook ω (.sums n o) (s, z) = engineStep (Γ := Γ) (H := H) (E := E) hook ω n (.sums n o) s z := by
  unfold engineStep; cases h : s.procs[n]? <;> simp only [Reshare.answer, Reshare.Move.proc, h]
theorem engine_coin (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (s : Reshare.State p) (z : σ) :
    Reshare.answer Γ H E hook ω (.coin n) (s, z) = engineStep (Γ := Γ) (H := H) (E := E) hook ω n (.coin n) s z := by
  unfold engineStep; cases h : s.procs[n]? <;> simp only [Reshare.answer, Reshare.Move.proc, h]
theorem engine_pass (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (s : Reshare.State p) (z : σ) :
    Reshare.answer Γ H E hook ω (.pass n) (s, z) = engineStep (Γ := Γ) (H := H) (E := E) hook ω n (.pass n) s z := by
  unfold engineStep; cases h : s.procs[n]? <;> simp only [Reshare.answer, Reshare.Move.proc, h]
theorem engine_message (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (m : Bytes) (s : Reshare.State p) (z : σ) :
    Reshare.answer Γ H E hook ω (.message n m) (s, z) = engineStep (Γ := Γ) (H := H) (E := E) hook ω n (.message n m) s z := by
  unfold engineStep; cases h : s.procs[n]? <;> simp only [Reshare.answer, Reshare.Move.proc, h]
/-- The state of `Gyre.Reshare` after process `n` takes the event `e`. -/
def engineNext (s : Reshare.State p) (n : ℕ) (x : Reshare.Proc p) (e : Event p) : Reshare.State p :=
  { s with procs := s.procs.set n { x with view := x.view ++ [e] } }
theorem engine_step_sums (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (o : List Fq) (x : Reshare.Proc p) (sid : Sid p)
    (s : Reshare.State p) (z : σ) :
    Reshare.step Γ H E hook ω n x sid (.sums n o) s z = if x.halted then pure ([], s, z) else
      match (Reshare.node Γ H E ω s sid x.party x.view).1 with
      | .sum v _ => pure ([], if o.length = v.length then engineNext s n x (.sums o) else s, z)
      | _ => pure ([], s, z) := by
  unfold Reshare.step; dsimp only
  rcases hn : Reshare.node Γ H E ω s sid x.party x.view with ⟨c, lk⟩
  cases c <;> cases hh : x.halted <;> simp [engineNext, hh]
theorem engine_step_message (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (m : Bytes) (x : Reshare.Proc p) (sid : Sid p)
    (s : Reshare.State p) (z : σ) :
    Reshare.step Γ H E hook ω n x sid (.message n m) s z = if x.halted then pure ([], s, z) else
      match (Reshare.node Γ H E ω s sid x.party x.view).1 with
      | .ask _ => pure ([], engineNext s n x (.message m), z)
      | _ => pure ([], s, z) := by
  unfold Reshare.step; dsimp only
  rcases hn : Reshare.node Γ H E ω s sid x.party x.view with ⟨c, lk⟩
  cases c <;> cases hh : x.halted <;> simp [engineNext, hh]
theorem engine_step_pass (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (x : Reshare.Proc p) (sid : Sid p)
    (s : Reshare.State p) (z : σ) :
    Reshare.step Γ H E hook ω n x sid (.pass n) s z = if x.halted then pure ([], s, z) else
      match (Reshare.node Γ H E ω s sid x.party x.view).1 with
      | .echo _ => pure ([], if (x.party, sid, .vouch x.view) ∈ s.said ∧ sid.1.com.T ≤ s.count sid (.vouch x.view) then
          engineNext s n x .echoed else s, z)
      | _ => pure ([], s, z) := by
  unfold Reshare.step; dsimp only
  rcases hn : Reshare.node Γ H E ω s sid x.party x.view with ⟨c, lk⟩
  cases c <;> cases hh : x.halted <;> simp [engineNext, hh]
theorem engine_step_coin (hook : Reshare.Hook p Q R σ) (ω : Coins p) (n : ℕ) (x : Reshare.Proc p) (sid : Sid p)
    (s : Reshare.State p) (z : σ) :
    Reshare.step Γ H E hook ω n x sid (.coin n) s z = if x.halted then pure ([], s, z) else
      match (Reshare.node Γ H E ω s sid x.party x.view).1 with
      | .coin _ => (fun r => ([], engineNext s n x (.coin r), z)) <$> Reshare.hashG (sid, .inr x.view)
      | _ => pure ([], s, z) := by
  unfold Reshare.step; dsimp only
  rcases hn : Reshare.node Γ H E ω s sid x.party x.view with ⟨c, lk⟩
  cases c <;> cases hh : x.halted <;> simp [engineNext, hh]
end Gyre.Records.Late
