import Refine.GraupelReshare.Statement.Game
import Graupel.Reshare.Last.Statement
/-! # The security game across resharing, with the last call of a move

The machines are those of Statement/Game, with one more call. A new party keeps the record that round 7 returns, and the
network may give it any bytes for NewStored::finish, at any time and as often as it likes. The call marks the share that
the machine holds, and the network learns whether it succeeded. A batch that starts after the mark signs the key file, and
a batch that started before does not. The record and the mark stay in memory: no call of graupel::mark or of
NewStored::sealed runs. The claim counts at the first online round. All other limits are those of Statement/Game and
Statement/Unforgeable, and the model is that of Graupel/Reshare/Last. -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function MeasureTheory
open Refine.Graupel.Deployment (vector)
namespace Deployment
variable (D : Deployment)

/-! ## The game -/
/-- A move of Statement/Game, or bytes for the last call at a seat. -/
abbrev Acts := D.Moves ⊕ Seat D.L × Bytes
/-- The reply to the bytes tells whether the call succeeded. -/
abbrev Acts.Reply : D.Acts → Type := Two Move.Reply fun _ => Bool
abbrev Marker := D.τ.Pub × (Seat D.L → Option D.Machine) → Prog D.Acts (Acts.Reply D) (Forgery D.τ)
/-- The state of Statement/Game, and the record that each machine keeps. -/
abbrev Marking (W : Tables) := Config (D.schemeWith (D.step W)) × (Seat D.L → Option graupel_reshare.NewStored)
/-- The record that round 7 returns on the input x in run r. -/
def storing (W : Tables) (r : ℕ) (x : Command D.τ ⊕ Sent) (m : D.Machine) : Option graupel_reshare.NewStored :=
  match x, m.runs r with
  | .inr (.bytes y), .listed st => (vector y).bind fun v => (some' fun z =>
      @graupel_reshare.NewListed.store (D.X W) st (D.load m.sign.table).ring m.standing v.deref = .ok (.Ok z)).map (·.2.1)
  | _, _ => none
def respond (W : Tables) : (x : D.Acts) → D.Marking W → Prog Oracles Oracles.Ans (Acts.Reply D x × D.Marking W)
  | .inl (.step s r x), g =>
      (fun y => (y.1, y.2, if y.1.isSome then (D.storing W r x (g.1.state s)).elim g.2 fun k => update g.2 s (some k) else g.2)) <$>
        (D.pass (D.step W) (.step s r x)).serve (D.modelWith (D.step W)).answer g.1
  | .inl x, g => (fun y => (y.1, y.2, g.2)) <$> (D.pass (D.step W) x).serve (D.modelWith (D.step W)).answer g.1
  | .inr (s, y), g => let m := g.1.state s
      pure (match g.2 s, m.sign.share, vector y with
        | some x, some k, some v => (some' fun z => graupel_reshare.NewStored.finish x k v.deref = .ok z).elim (false, g) fun z =>
            (decide (z.1 = .Ok ()), { g.1 with state := update g.1.state s { m with sign := { m.sign with share := some z.2 } } }, g.2)
        | _, _, _ => (false, g))
/-- The chance of a forgery on the crates' calls, when the oracles are the table W. -/
def forgeMarked (C : Finset (Seat D.L)) (A : D.Marker) (W : Tables) : ℝ := (Env.fixed W).Pr do
  let (pub, state, shared) ← (D.schemeWith (D.step W)).setup
  let r ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (D.respond W)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, fun _ => none)
  D.goal (D.step W) .opened r.1 r.2.1

/-! ## The reduction to the model's game -/
/-- The record of Statement/Game, the handle that was offered when each run started, the handle of the key from which a
stored share came, and the key file's M' of each marked share, of each run at its start and of each batch. -/
structure Notes where
  (w : D.Record) (origin : Seat D.L → ℕ → Digest) (came : Seat D.L → Digest) (form : Seat D.L → Option Bytes)
  (began : Seat D.L → ℕ → Bytes) (bound : Seat D.L → Digest → Bytes)
variable {D} in
/-- The key file's M' of the batch that a request names. -/
def Notes.file (u : D.Notes) (s : Seat D.L) (x : Command D.τ ⊕ Sent) : Bytes :=
  if s.1 = 0 then (u.w.sign s.1).file else match x.getLeft?.bind (D.signed u.w.pub.1.pk s) with
    | some (.sign ⟨_, _, _, .inr (rid, _)⟩) => u.bound s rid
    | _ => []
variable {D} in
def Record.filed (w : D.Record) (s : Seat D.L) (f : Bytes) : D.Record := w.signing s fun u => { u with file := f }
/-- The key file's M' at seat s, for a share with this handle and origin. -/
def formed (pub : D.τ.Pub) (s : Seat D.L) (handle origin : Digest) : Bytes :=
  255 :: List.ofFn (D.R (le 8 s.1.val ++ List.ofFn (D.names pub.2 s.1) ++ (List.ofFn handle ++ [.ofNat 256 (D.L.t s.1), .ofNat 256 (D.L.n s.1)] ++
    pub.1.pk.encode ++ bytes (D.load pub.1).hash.val) ++ List.ofFn origin))
abbrev Below (α : Type) := Prog (Last.Act (kem := D.M.kem) D.F) (Last.Act.Reply (kem := D.M.kem) D.F) α
/-- Answers each move by at most one move in the model's game. A step runs host, with the key file of the batch. -/
def hosting : (x : D.Acts) → D.Notes → D.Below (Acts.Reply D x × D.Notes)
  | .inl (.step s r x), u =>
      (fun y => let w := y.2.filed s (u.w.sign s.1).file; (y.1, { u with
        w := w
        origin := if x.isLeft ∧ y.1.isSome then update u.origin s (update (u.origin s) r (u.w.offered s)) else u.origin
        came := if ∃ z ∈ y.1, ∃ k, .key k ∈ z.2 then update u.came s (u.origin s r) else u.came
        began := if x.isLeft ∧ y.1.isSome then update u.began s (update (u.began s) r ((u.form s).getD [])) else u.began
        bound := update u.bound s (match (u.w.sign s.1).run s.2 r, (w.sign s.1).run s.2 r with
          | .opened _, .bound _ rid => update (u.bound s) rid (u.began s r)
          | _, _ => u.bound s) })) <$>
      (D.host (.step s r x) (u.w.filed s (u.file s x))).via fun z => call (Sum.inl z)
  | .inl x, u => (fun y => (y.1, { u with w := y.2 })) <$> (D.host x u.w).via fun z => call (Sum.inl z)
  | .inr (s, y), u => if ∀ b ∈ y.drop (y.length - 16), b = 0 then pure (false, u) else
      (some' fun t : Number → Option Key => On (fun k : Number => 128 ≤ k.val ∧ k.party.val < D.L.n s.1 ∧ k ≠ newNo s.2) t ∧ y = row (entries t)).elim
        (pure (false, u)) fun t => (fun (h : Option Digest) => (h.isSome, h.elim u fun h =>
          { u with form := update u.form s (some (D.formed u.w.pub s h (u.came s))) })) <$> call (Sum.inr (s, t))
/-- The adversary on the model's game. It runs A once. -/
def relayed (A : D.Marker) : Last.Caller (kem := D.M.kem) D.F (Forgery D.τ) := fun v => Prod.fst <$>
  (A (v.1, fun s => (v.2 s).map D.machine)).serve D.hosting
    ⟨⟨v.1, [], fun r => ⟨fun i => (v.2 (r, i)).isSome, [], fun _ _ => .idle, fun _ _ => none,
      if r = 0 then D.file (D.names v.1.2 0) 0 v.1.1 else []⟩, fun _ => 0, fun _ _ => none⟩, fun _ _ => 0, fun _ => 0, fun _ => none,
      fun _ _ => [], fun _ _ => []⟩
end Deployment

/-- The chance of a forgery lies below g, and the mean of g over tables keeps the bound of Graupel.Reshare.Last, at the
relayed adversary. -/
def UnforgeableMarked : Prop := ∀ (D : Deployment) (C : Finset (Seat D.L)) (ε : ℝ) (A : D.Marker) (qH M : ℕ),
  Fits C → 0 ≤ ε → D.E.Correct ε →
  (∀ v, (A v).Calls (Sum.elim Move.isOracle fun _ => false) qH ∧ (A v).Calls (!Sum.elim Move.isOracle (fun _ => false) ·) M) →
  let F := Last.leaking (kem := D.M.kem) D.F; let B := Last.teller (kem := D.M.kem) D.F C (D.relayed A)
  ∃ g : Tables → ℝ, Integrable g tables ∧ (∀ W, D.forgeMarked C A W ≤ g W) ∧
    ∫ W, g W ∂tables ≤ bound (calls qH M) ε (Last.outer (kem := D.M.kem) D.F C (D.relayed A)) (Reshare.machinery F C B) (Reshare.core F C B)
end Refine.GraupelReshare
