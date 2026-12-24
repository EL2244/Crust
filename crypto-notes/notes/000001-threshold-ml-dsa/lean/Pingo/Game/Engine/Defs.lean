import Pingo.Statement.Engine
import Pingo.Engine.Proof.Eager
import Common.Tools.Coupled
/-! The environment of Theorem C that plays the whole game around the engine, and the notions that both links share. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal

/-! ## A record of draws and starts -/
section Watch
variable {G : Setting}
/-- The bytes drawn, the inputs on which a run started with their names, and a flag for a repeat or a clash. -/
structure Watch (G : Setting) where
  drawn : Set (G.Party × G.Nonce) := ∅
  names : Set (G.Name × G.Dg) := ∅
  bad : Prop := False
def Watch.note (w : Watch G) : (c : G.Call) → Call.Ans G c → Watch G
  | .draw i, some ν => { w with drawn := insert (i, ν) w.drawn, bad := w.bad ∨ (i, ν) ∈ w.drawn }
  | .start _ _ x, some a => { w with names := insert (x, a.1) w.names, bad := w.bad ∨ ∃ y, y ≠ x ∧ (y, a.1) ∈ w.names }
  | _, _ => w
/-- The layer that keeps the record. -/
def watch (c : G.Call) (w : Watch G) : Prog G.Call (Call.Ans G) (Call.Ans G c × Watch G) := (fun a => (a, w.note c a)) <$> call c
/-- A host with the record. -/
def watched {σ : Type} (h : (c : G.Call) → σ → PMF (Call.Ans G c × σ)) (c : G.Call) (u : Watch G × σ) :
    PMF (Call.Ans G c × Watch G × σ) := (h c u.2).map fun r => (r.1, u.1.note c r.1, r.2)
end Watch

/-! ## Programs whose calls and results meet conditions -/
/-- Each call meets `P` and each result meets `Z`, on all draws and answers. -/
def Within {Q α : Type} {R : Q → Type} (P : Q → Prop) (Z : α → Prop) : Prog Q R α → Prop
  | .ret a => Z a
  | .draw _ k => ∀ b, Within P Z (k b)
  | .ask x k => P x ∧ ∀ r, Within P Z (k r)

variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
/-- The call under the label pool on an input. -/
abbrev poolAt (x : Layout Γ × (Place Γ → Salt)) : Ora Γ := .other (.digest (.pool x.1 x.2))
/-- The name of the pool that a stage holds from its roots on. -/
def held : Stage Γ → Option Dig | .rooted x _ | .tossed x .. | .ready x .. => some x.pid | _ => none
/-- A call that names no pool, reads bits under the name `pid` alone, and leaves the functionality alone. -/
def Quiet (pid : Option Dig) : Ora Γ ⊕ Ask Γ → Prop
  | .inl z => ∀ x, z ≠ poolAt x
  | .inr (.read _ c) => ∀ p b k j l, c = .bit p b k j l → pid = some p
  | _ => False
/-- The test of step 1. -/
def Opens (i : Party Γ) (L : Layout Γ) : Prop := (∃ j, L.S j = i) ∧ 0 < L.blocks.val * L.size ∧ L.blocks.val * L.size ≤ 2 ^ 16
/-- The three steps that touch the engine: Name, Coins on a named run, and Roots on a run that has started. -/
def Special (s : State Γ) (i : Party Γ) (n : ℕ) : Command (types Γ) ⊕ In Γ → Prop
  | .inl (.other (some L)) => Opens i L
  | .inr (.coins _) => ∃ L j ν, s.desk.pool n = some ⟨L, j, .named ν⟩
  | .inr .roots => ∃ L j pid, s.desk.pool n = some ⟨L, j, .started pid⟩
  | _ => False
/-- The state with a new stage for run `n`. -/
def moved (s : State Γ) (n : ℕ) (L : Layout Γ) (j : Place Γ) (z : Stage Γ) : State Γ := { s with desk := s.desk.after n L j z }
/-- What any other step leaves. Other runs stay, and a command sends nothing. A run that holds no pool yet ends at a message that
names no block, and stays otherwise. A run that holds a pool ends or keeps its name. -/
structure After (s : State Γ) (n : ℕ) (x : Command (types Γ) ⊕ In Γ) (a : Option (Said Γ) × State Γ) : Prop where
  others : ∀ m, m ≠ n → a.2.desk.pool m = s.desk.pool m
  command : x.isLeft → a.1 = none
  empty : s.desk.pool n = none → a.2.desk.pool n = none
  stage : ∀ L j z, s.desk.pool n = some ⟨L, j, z⟩ → ∃ z', a.2.desk.pool n = some ⟨L, j, z'⟩ ∧
    if held z = none then z' = if ∃ y, x = .inr y ∧ y.block = none then .ended else z else z' = .ended ∨ held z' = held z
/-- The step Roots on the output `r` of the engine. -/
def rooting (s : State Γ) (n : ℕ) (L : Layout Γ) (j : Place Γ) (pid : Dig) (r : Coins × Dig) : Code Γ (Option (Said Γ) × State Γ) :=
  (fun a => (a.1.1, { s with desk := s.desk.after n L j a.1.2, vault := update s.vault n a.2 })) <$>
    (roots L j pid r.2 r.1).serve (Vault.serve s.pub.key.1.2 s.part L j) (s.vault n)

/-! ## Tapes -/
/-- The bits on the tapes, by slot. -/
def bitsAt (κ : Arith Γ) (T : Tapes Γ) (pid : Dig) (A : Finset (Party Γ)) : κ.bare.Bits :=
  fun a s l => T A (.bit pid a.1 a.2 (κ.seat a.1 s) l)
/-- A cell of the tape `T`, where the bits at active places come from `B`. -/
def cellOf (κ : Arith Γ) (T : Tapes Γ) (A : Finset (Party Γ)) (B : Dig → κ.bare.Bits) : (c : Cell Γ) → c.Ans
  | .bit pid b k p l => if h : ∃ s, κ.seat b s = p then B pid (b, k) h.choose l else T A (.bit pid b k p l)
  | c => T A c
/-- The tapes with the bits `B` at groups with no corrupt member. -/
def mixT (C : Finset (Party Γ)) (T : Tapes Γ) (B : Dig → Finset (Party Γ) → κ.bare.Bits) : Tapes Γ :=
  fun A => if Disjoint A C then cellOf κ T A (B · A) else T A
/-- The pages with the streams of `t` at groups with no corrupt member. -/
def mixS (C : Finset (Party Γ)) (S : κ.Pages) (t : (κ.setting C).Table) : κ.Pages := fun A g => if Disjoint A C then
  (⟨(t.draw g A).fair, (t.draw g A).mask, (t.draw g A).level, (t.draw g A).last⟩, t.blind g A, fun r => t.pad r g A, t.verdict g A)
  else S A g
/-- The fair bits as the functionality of `scheme` holds them. -/
def fairOf (ρ : Pingo.Engine.Proof.Fairs (κ.setting C)) : Fair Γ := fun pid b k => Pingo.Engine.coinBits (ρ pid (b, k))
/-- A view of honest code as a view of the setting with its corrupt parties. -/
def recast (C : Finset (Party Γ)) (v : κ.own.View) : (κ.setting C).View := ⟨v.pid, v.steps⟩

/-! ## The environment -/
/-- The table of the oracles of `scheme`. -/
abbrev Table (Γ : Family) := Tab (Ora.Ans (Γ := Γ))
/-- The distributions of the answers of the oracles of `scheme`. -/
abbrev laws (Γ : Family) : (z : Ora Γ) → PMF z.Ans := Folding.answers (unif Dig) (unif F) Other.law
abbrev Env' (κ : Arith Γ) (C : Finset (Party Γ)) := Prog (κ.setting C).Call (Call.Ans (κ.setting C))
/-- The state of the environment: the log, the states of the parties, its own oracles and the bytes of each run. -/
structure Front (κ : Arith Γ) where
  log : Log (whole κ)
  state : Party Γ → State Γ
  tab : Table Γ := fun _ => none
  nonce : Party Γ → ℕ → Salt := fun _ _ => 0
/-- A call of the engine's world. -/
def asks (c : (κ.setting C).Call) : Env' κ C (Call.Ans _ c) := call c
/-- How the calls of a step of `scheme` at party `i` are answered. -/
def inner (T : Tapes Γ) (i : Party Γ) (out : Option (Coins × Dig)) :
    (x : Ora Γ ⊕ Ask Γ) → Table Γ → Env' κ C (Two Ora.Ans Ask.Ans x × Table Γ)
  | .inl z, t => sample (ro (laws Γ) z t)
  | .inr (.read A (.bit pid b k p l)), t => if i ∈ A then
      (fun r => (cellOf κ T A (fun _ => r.getD default) (.bit pid b k p l), t)) <$> asks (.bits A pid) else pure (false, t)
  | .inr (.read A c), t => pure (if i ∈ A then T A c else default, t)
  | .inr (.result ..), t => pure (out, t)
  | .inr (.peek ..), t => pure (none, t)
  | .inr (.start ..), t | .inr (.pass ..), t => pure ((), t)
/-- What a step sends. -/
abbrev Says (κ : Arith Γ) := Option (Said Γ) × κ.Sent

namespace Front
variable (C) (T : Tapes Γ) (S : κ.Pages) (i : Party Γ) (n : ℕ) (s : Front κ)
def put (x : State Γ) : Front κ := { s with state := update s.state i x }
/-- A step of `scheme`. -/
def old (x : Command (types Γ) ⊕ In Γ) (out : Option (Coins × Dig)) : Env' κ C (Says κ × Front κ) :=
  (fun a => ((a.1.1, none), { s.put i a.1.2 with tab := a.2 })) <$> ((s.state i).step i n x).serve (inner T i out) s.tab
/-- A step of `whole`, where the engine's world draws the bytes and runs the engine. -/
def step : Command (types Γ) ⊕ Inbound κ → Env' κ C (Says κ × Front κ)
  | .inl (.other (some L)) => if h : Opens i L then (fun r => let ν := r.getD 0
      ((some (.fresh ν), none), { s.put i (moved (s.state i) n L h.1.choose (.named ν)) with
        nonce := update s.nonce i (update (s.nonce i) n ν) })) <$> asks (.draw i)
    else s.old C T i n (.inl (.other (some L))) none
  | .inl t => s.old C T i n (.inl t) none
  | .inr y => match y, (s.state i).desk.pool n with
    | .old (.coins list), some ⟨L, j, .named ν⟩ => (fun r => r.elim ((none, none), s.put i (moved (s.state i) n L j .ended)) fun a =>
        ((some .done, κ.sent a.2), s.put i (moved (s.state i) n L j (.started a.1)))) <$> asks (.start i ν (L, list))
    | .reply e, some ⟨_, _, .started _⟩ => do
      let o ← asks (.reply i (s.nonce i n) e)
      if κ.sent o = none then s.old C T i n (.inr .roots) none else pure ((none, κ.sent o), s)
    | .verdict y, some ⟨_, _, .started _⟩ => do
      asks (.verdict i (s.nonce i n) y)
      let r ← asks (.result i (s.nonce i n))
      s.old C T i n (.inr .roots) (r.map fun o => (curry o.1, o.2))
    | y, _ => s.old C T i n (.inr y.plain) none
/-- The oracles: names and the chain in the engine's world, and all others in the own table. -/
def oracle : (z : κ.Ora) → Env' κ C (κ.Ans z × Front κ)
  | .inl (.other (.digest (.pool L list))) => (·, s) <$> asks (.hash (.name (L, list)))
  | .inl z => (fun a => (a.1, { s with tab := a.2 })) <$> sample (ro (laws Γ) z s.tab)
  | .inr z => (·, s) <$> asks (.hash (.chain z.1 z.2.1 z.2.2))
/-- The answer to a move. -/
def move : (x : Move (whole κ)) → Front κ → Env' κ C (x.Reply × Front κ)
  | .oracle z, s => s.oracle C z
  | .corrupt _, s => pure (none, s)
  | .ideal c x, s => pure (if ∀ i ∈ c, i ∈ C then some (x.answer c (T, S)) else none, s)
  | .step i n x, s => if i ∉ C ∧ (x.isLeft → ∀ t, ¬ s.log.Started i n t) then
      (fun a => (some (a.1, []), { a.2 with log := s.log.add (.step i n x a.1 []) })) <$> s.step C T i n x
    else pure (none, s)
end Front

/-- The model of both claims. -/
abbrev model {O : Type} {RO : O → Type} (S : Scheme (types Γ) O RO) : Model S := .static fun _ => Γ.row.f
/-- The part of the winning condition that reads the log. -/
def Counts {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (w : Log S) (f : Forgery (types Γ)) : Prop :=
  (model S).Protects w (strictAt 4) f.origin ∧ (model S).New w w.Approved false 4 f
/-- The public values and the first states from a deal. -/
def dealt (a : Rho × Mat) (d : Pair × Γ.X × (Party Γ → Finset (Party Γ) → Part)) : Public Γ.X × (Party Γ → State Γ) :=
  let p : Public Γ.X := ⟨(a, image a.2 d.1), d.2.1⟩
  (p, fun i => ⟨p, d.2.2 i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩)
/-- The run of `A` on a deal, tapes and pages, once the streams are named, with the verdict on its forgery. -/
def played (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ))) (x : Public Γ.X × (Party Γ → State Γ))
    (T : Tapes Γ) (S : κ.Pages) : Env' κ C Prop := do
  let r ← (A (x.1, fun i => if i ∈ C then some { state := x.2 i } else none)).serve (Front.move C T S)
    { log := ⟨x.1, C.toList.map .corrupt⟩, state := x.2 }
  let ok ← sample (lawWith (ro (laws Γ)) ((scheme Γ).verify x.1 r.1.origin.key r.1.msg r.1.sig) r.2.tab)
  pure (ok.1 ∧ Counts r.2.log r.1)
/-- A run with its verdict, on a deal, tapes and pages. -/
abbrev Play (κ : Arith Γ) (C : Finset (Party Γ)) := Public Γ.X × (Party Γ → State Γ) → Tapes Γ → κ.Pages → Env' κ C Prop
/-- The environment around a run, with its result and its record. -/
def front (C : Finset (Party Γ)) (play : Play κ C) : Env' κ C (Prop × Watch (κ.setting C)) :=
  Prog.serve watch (do
    let a ← sample (unif (Rho × Mat)); let d ← sample Γ.deal; let T ← sample (unif (Tapes Γ)); let S ← sample (unif κ.Pages)
    asks (.fix (κ.table C S (bitsAt κ T)))
    play (dealt a d) T S) {}
end Pingo.Game.Engine
