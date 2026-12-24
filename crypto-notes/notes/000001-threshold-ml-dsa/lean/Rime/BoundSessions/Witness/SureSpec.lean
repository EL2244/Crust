import Rime.BoundSessions.Statement.Claims
import Rime.BoundSessions.Witness.Base.SureSpec
import Rime.BoundSessions.Witness.Sessions.SureSpec
/-! # Bound sessions: honest runs on each table of the oracles, and controls

The claims run the game's own steps for honest parties in turn, at each table of the typed oracles and on each draw.
Ceremony shows that the locks come off, and Meeting that the gates come off and the tags pass. The claims do not bound
the chance of a stop or of a flag, and do not show that Combine finds hints or that Verify passes. The controls show
which values tags, gates, session identifiers and locks read. Kept and Placed state the departure from (V11): a
Reveal refused for its signer set, or a Commit refused for the place of its handle, leaves the state in place. -/
open Common Rime.BoundSessions.Masked
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting Released)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Honest
export Rime.Witness.Honest (Flagged Kind Signed)
end Rime.BoundSessions.Model.Honest
namespace Rime.BoundSessions.Model.Honest

end Rime.BoundSessions.Model.Honest
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common
export Rime.Witness.Honest (Kind Signed Flagged)
variable {ρ : Row} {W : World ρ.n} {α : Type}
/-- A run stops with true at a draw that fails, and with false at any other failure. -/
abbrev Run (ρ : Row) (W : World ρ.n) := ExceptT Bool (X (signer ρ W))
def must (stop : Bool) (p : Y (signer ρ W) α) : Run ρ W α := do (← ExceptT.lift p.run).elim (throw stop) pure
def known (o : Option α) : Run ρ W α := o.elim (throw false) pure

/-- The pieces that the dealers draw, with the key check for each party and signer set. -/
def drawn (rs : Fin ρ.n → Dig) (sid : Dig) : Y (signer ρ W) (PieceSet (setting ρ W) → Pair) := do
  let E ← (pieceSets _).mapM fun C => do piece (← H (.dealDraw (rs (← need (dealer C))) (.seed C))) sid C
  let E (C : PieceSet (setting ρ W)) : Pair := (E[(pieceSets _).idxOf C]?.map (·.2)).getD 0
  test (∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf E i S)); pure E
variable (x : Tests) (p : Description (setting ρ W)) (seed : Fin ρ.n → Key)
def turn (a : Fin ρ.n → Option (BoundSessions.Run (setting ρ W))) (r : Fin ρ.n → Reply (setting ρ W)) :
    Run ρ W (Fin ρ.n → _root_.Rime.BoundSessions.Model.Message ρ W × Option (BoundSessions.Run (setting ρ W))) :=
  each ρ.n fun i => do must false (round x p (seed i) i (← known (a i)) (r i))
/-- Key generation and Recover, with all parties honest and all messages passed on. -/
def ceremony : Run ρ W (_root_.Rime.BoundSessions.Model.Honest.Made ρ W) := do
  let o₁ ← each ρ.n fun i => must false (round1 p (seed i) i)
  let e₁ ← each ρ.n fun i => known (match (o₁ i).1 with | .one e => some e | _ => none)
  let o₂ ← turn x p seed (fun i => (o₁ i).2) fun _ => .one e₁
  let e₂ ← each ρ.n fun i => known (match (o₂ i).1 with | .two e => some e | _ => none)
  let vw₁ ← must false (do view (← H (.description p)) 1 fun j => .one (e₁ j))
  let E ← must true (do drawn (fun i => _root_.Rime.BoundSessions.Model.Honest.role (o₁ i).2) (← H (.rho vw₁ fun j => (e₂ j).1.coin)).2)
  let o₃ ← turn x p seed (fun i => (o₂ i).2) fun _ => .two e₂
  let e₃ ← each ρ.n fun i => known (match (o₃ i).1 with | .three e l => some (e, l) | _ => none)
  let o₄ ← turn x p seed (fun i => (o₃ i).2) fun i => .three (fun j => (e₃ j).1) fun j =>
    (e₃ j).2[(above (G := setting ρ W) j).idxOf i]?.getD ((W.kem.enc (e₂ j).1.ek 0).1, [])
  let e₄ ← each ρ.n fun i => known (match (o₄ i).1 with | .four e => some e | _ => none)
  let o₅ ← turn x p seed (fun i => (o₄ i).2) fun _ => .four e₄
  let e₅ ← each ρ.n fun i => known (match (o₅ i).1 with | .certification vw pub s => some ((vw, pub), s) | _ => none)
  must false (test (∀ i, (e₅ i).1 = (e₅ W.h).1))
  let r : RecoveryData (setting ρ W) := ⟨(e₅ W.h).1.1, (e₅ W.h).1.2, fun i => (e₅ i).2⟩
  pure ⟨E, ← each ρ.n fun i => must false (recover p (seed i) i r)⟩
/-- With primitives that work, key generation stops at a failed check of a piece or share, or all parties recover one
group with keys that agree. -/
def Ceremony : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Kind W → ∀ (τ : (z : Ora (signer ρ W)) → z.Ans) e p seed,
  (∀ i, p.keys i = (W.identity.gen (τ (.h (.identity (seed i))))).1) → ∀ o ∈ (fixed τ (ceremony ⟨false, e⟩ p seed).run).support,
  (o = .error true ∧ ¬ Witness.Controls.Passes W) ∨ ∃ m g, o = .ok m ∧ (∀ i, (m.got i).1 = g) ∧ g.A = τ (.a g.rho) ∧
    _root_.Rime.BoundSessions.Model.Honest.Agreed g m.E fun i => (m.got i).2

section
variable (g : Group (setting ρ W)) (a : Fin ρ.n → Held (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (salt : Fin ρ.n → Key)
def member (i : Fin ρ.n) (q : Masked.Z ρ W α) : Run ρ W α := ExceptT.lift (q.via ((a i).answer (T := signer ρ W)))
/-- A session. Each signer commits on the set and on the handles of all parties, and signs with the seeds that the gates
open and with the tags that the others made for it. -/
def meeting : Run ρ W (Signed ρ W) := do
  let o₁ ← each ρ.n fun i => member a i (session g (a i).toShare .offer .empty)
  let hd ← each ρ.n fun i => known (o₁ i).1
  let o₂ ← each ρ.n fun i => member (α := Back ρ W (Dig × Masked.Wraps ρ × Dig)) a i
    (session g (a i).toShare (.commit (hd i) (salt i) S hd) (o₁ i).2.1)
  must true (test (∀ i ∈ S.1, (o₂ i).2.2 ≠ [.commit]))
  must false (test (∀ i ∈ S.1, (o₂ i).1.isSome))
  let v (i : Fin ρ.n) : Masked.Values ρ := kept (o₂ i).2.1 (hd i)
  let c (i : Fin ρ.n) : Dig × Masked.Wraps ρ × Dig := (o₂ i).1.getD 0
  let o₃ ← each ρ.n fun i => member (α := Back ρ W (Seed × (Fin ρ.n → B 80))) a i
    (session g (a i).toShare (.reveal (hd i) S (fun j => (c j).1) (∑ j ∈ S.1, (c j).2.1) ctx msg) (o₂ i).2.1)
  must false (test (∀ i ∈ S.1, (o₃ i).1.isSome))
  let f (y : Bytes) : X (signer ρ W) Out := call (Ora.f y)
  let mu ← ExceptT.lift (digest f g.pk (format ctx msg))
  let pick ← ExceptT.lift (each ρ.K fun k => steer f g.A g.key ρ.hidden mu
    (openSum ρ.t (∑ i ∈ S.1, (cellOf (Common.image g.A (((v i).nonce k).getD 0))).wrap)))
  must true (test (∃ k, (pick k).isSome))
  let r (i : Fin ρ.n) : Seed × (Fin ρ.n → B 80) := (o₃ i).1.getD 0
  let o₄ ← each ρ.n fun i => member (α := Back ρ W (Fin ρ.K → Option (Vec 5 Fq))) a i
    (session g (a i).toShare (.sign (hd i) (ungated S r) fun j => ((r j).2 i).take 32) (o₃ i).2.1)
  must false (test (∀ i ∈ S.1, (o₄ i).1.isSome))
  pure ⟨v, pick, fun i => (o₄ i).1.getD fun _ => none,
    (List.finRange ρ.n).flatMap fun i => ((o₃ i).2.2 ++ (o₄ i).2.2).map (i, ·)⟩
end
/-- A session stops at a void nonce or when no attempt has a pick. Otherwise each signer answers, and for an attempt that
all flagged the masks cancel and the pick is released. -/
def Meeting : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) g E a S ctx msg salt, _root_.Rime.BoundSessions.Model.Honest.Agreed g E a →
  List.length ctx < 256 → ∀ o ∈ (fixed τ (meeting g a S ctx msg salt).run).support, o = .error true ∨ ∃ m, o = .ok m ∧
    ∀ k, Flagged S m k → ∃ y ∈ m.pick k, Released m.log y.point ∧ ∑ i ∈ S.1, (m.z i k).getD 0 =
      modq (∑ i ∈ S.1, (((m.v i).nonce k).getD 0).1) + scale y.c (modq (∑ C, (E C).1))
/-- At each row some table lets a session end with an attempt that all signers flagged. -/
def Met : Prop := ∀ ρ ∈ liveRows, ∃ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans), Kind W ∧ (∀ z, τ z ∈ z.law.support) ∧
  ∃ g E a, _root_.Rime.BoundSessions.Model.Honest.Agreed g E a ∧ ∀ S, ∃ m k, .ok m ∈ (fixed τ (meeting g a S [] [] 0).run).support ∧ Flagged S m k

def hand (τ : (z : Ora (signer ρ W)) → z.Ans) (a : Held (setting ρ W)) : (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans
  | .h x => τ (.s x) | .f y => τ (.f y) | .own u => W.prf.use a.rootKey u | .pair j u => W.prf.use (a.pairKeys j) u
def muOf (τ : (z : Ora (signer ρ W)) → z.Ans) (pk : PK) (m : Bytes) : Bytes := take 64 (τ (.f (take 64 (τ (.f pk.encode)) ++ m)))
/-- Sign refuses a tag that is not the one that the own pair key gives on the session identifier. -/
def Tagged : Prop := ∀ (ρ : Row) (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) g (a : Held (setting ρ W)) (s : Store ρ W) hd v c sd t
  j, s.revealed hd = some (v, c) → j ∈ c.S.1.erase a.i →
  t j ≠ (W.prf (a.pairKeys j) 4 (number j) c.ssid).cut 0 32 →
  ∀ o ∈ (fixed (hand τ a) (session g a.toShare (.sign hd sd t) s)).support,
    o = (none, { s with revealed := update s.revealed hd none }, [])
/-- Reveal refuses a signer set other than that of its Commit, and leaves its state in place. -/
def Kept : Prop := ∀ (ρ : Row) (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) g (a : Held (setting ρ W)) (s : Store ρ W) hd v S S' hds
  cms sum ctx msg, s.committed hd = some (v, S', hds) → S' ≠ S →
  ∀ o ∈ (fixed (hand τ a) (session g a.toShare (.reveal hd S cms sum ctx msg) s)).support, o = (none, s, [])
/-- Commit refuses if the own handle does not stand at the own place, and leaves its state in place. -/
def Placed : Prop := ∀ (ρ : Row) (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) g (a : Held (setting ρ W)) (s : Store ρ W) hd salt S
  (hds : Fin ρ.n → Dig), hds a.i ≠ hd →
  ∀ o ∈ (fixed (hand τ a) (session g a.toShare (.commit hd salt S hds) s)).support, o = (none, s, [])
/-- A Reveal that answers binds the session identifier with the handles of its Commit, and its tag and gate for a
co-signer are F under their pair key on that identifier. Lists of handles that differ on the set give two inputs of
the hash. -/
def Joined : Prop := ∀ (ρ : Row) (W : World ρ.n),
  (∀ (τ : (z : Ora (signer ρ W)) → z.Ans) g (a : Held (setting ρ W)) (s : Store ρ W) hd v S hds cms sum ctx msg,
    s.committed hd = some (v, S, hds) → ∀ o ∈ (fixed (hand τ a) (session g a.toShare (.reveal hd S cms sum ctx msg) s)).support,
    ∀ S' ct m, o.2.2 = [.bind S' ct m] →
      ct = τ (.s (.session g.gid (muOf τ g.pk (format ctx msg)) S (cms ·) sum (hds ·))) ∧
      ∃ sd t, o.1 = some (sd, t) ∧ ∀ j ∈ S.1.erase a.i, t j = (W.prf (a.pairKeys j) 4 (number a.i) ct).cut 0 80) ∧
  ∀ gid mu (S : SignerSet (setting ρ W)) cms sum (hds hds' : Fin ρ.n → Dig), (∃ j ∈ S.1, hds j ≠ hds' j) →
    (Point.session gid mu S cms sum (hds ·) : Masked.Point ρ W) ≠ .session gid mu S cms sum (hds' ·)
/-- The seed that a Reveal sends is the pad seed xor the gates under the pair keys at the co-signers' numbers, and the
same gates give the pad seed back. -/
def Gated : Prop := ∀ (ρ : Row) (W : World ρ.n),
  (∀ (τ : (z : Ora (signer ρ W)) → z.Ans) g (a : Held (setting ρ W)) (s : Store ρ W) hd v S hds cms sum ctx msg,
    s.committed hd = some (v, S, hds) → ∀ o ∈ (fixed (hand τ a) (session g a.toShare (.reveal hd S cms sum ctx msg) s)).support,
    ∀ S' ct m, o.2.2 = [.bind S' ct m] → ∃ t, o.1 = some
      (Masked.gated v.sd fun j => if j ∈ S.1.erase a.i then (W.prf (a.pairKeys j) 4 (number (G := setting ρ W) j) ct).cut 0 80 else 0, t)) ∧
  ∀ sd (t : Fin ρ.n → B 80), Masked.gated (Masked.gated sd t) t = sd
/-- A party above a dealer that lists another lock for it changes the opening that is read. -/
def Relocked : Prop := ∀ (ρ : Row) (W : World ρ.n) (e e' : Party (setting ρ W) → List Seed) (m l : Party (setting ρ W)), dealtBy m ≠ [] → m < l →
  (∀ j ≠ l, e' j = e j) → let k := (if dealtBy l = [] then 0 else 1) + (dealers l).idxOf m
  (e' l).getD k 0 ≠ (e l).getD k 0 → openingOf e' m ≠ openingOf e m
/-- Round 4 sends the opening xor the locks of the pairs above, then the locks of the pairs with the dealers below, each
the hash of the value of the pair and of view 3. -/
def Sent4 : Prop := ∀ (ρ : Row) (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) x p seed (i : Party (setting ρ W)) run rs vw₁ vw₂ e₁ rho sid upper mine e parcel l a,
  some (.four l, a) ∈ (fixed τ (round x p seed i (.three run rs vw₁ vw₂ e₁ rho sid upper mine) (.three e parcel)).run).support →
  let vw₃ := τ (.h (.view vw₂ 3 ((parties _).map fun j => τ (.h (.entry (.three (e j))))) []))
  let dk := (W.kem.gen (τ (.h (.draw run vw₁ .kem)))).2
  l = (if dealtBy i = [] then [] else [unlock (τ (.h (.dealDraw rs (.opening vw₂)))) ((above i).map fun j => τ (.h (.lock (upper j).2 vw₃)))]) ++
    (dealers i).map fun j => τ (.h (.lock (τ (.h (.pair (W.kem.dec dk (parcel j).1) vw₂ (number j) (number i) (parcel j).1))) vw₃))
/-- The state after round 3 keeps, for each party above, the value of the pair that the lock reads. -/
def Kept3 : Prop := ∀ (ρ : Row) (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) x p seed (i : Party (setting ρ W)) run rs vw₁ e₁ mine e m
    run' rs' vw₁' vw₂ e₁' rho sid upper mine',
  some (m, some (.three run' rs' vw₁' vw₂ e₁' rho sid upper mine')) ∈
    (fixed τ (round x p seed i (.two run rs vw₁ e₁ mine) (.two e)).run).support →
  vw₂ = τ (.h (.view vw₁ 2 ((parties _).map fun j => τ (.h (.entry (.two (e j).1)))) [])) ∧ ∀ j ∈ above i,
    let c := W.kem.enc (e j).1.ek (τ (.h (.draw run vw₂ (.m (number j) (e j).1.ek))))
    (upper j).2 = τ (.h (.pair c.2 vw₂ (number i) (number j) c.1))
/-- The controls together. -/
def Controls : Prop := Tagged ∧ Kept ∧ Placed ∧ Joined ∧ Gated ∧ Relocked ∧ Sent4 ∧ Kept3
/-- The claims together. -/
def Claims : Prop := Ceremony ∧ Meeting ∧ Met ∧ Controls
end Rime.BoundSessions.Model.Honest
