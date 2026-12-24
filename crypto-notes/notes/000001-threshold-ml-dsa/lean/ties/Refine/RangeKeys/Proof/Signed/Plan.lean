import Refine.RangeKeys.Witness.Signed
import Refine.RangeKeys.Proof.SoundCheck
import Refine.RangeKeys.Proof.Honest.Top
import Refine.RangeKeys.Proof.Honest.Noise
import Refine.RangeKeys.Proof.Honest.Blocks
/-! # The setting of a run of the game that signs, and the facts that join its rounds -/
noncomputable section
namespace Refine.RangeKeys.Signed
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first used)
open Refine.Nilas.Witness (firstRow vecOf)
open Witness (loud calls Reach start asks Calm τ0 Spread)
open Honest (Run runOf fill Published Plain back giving)

/-- Digests are marked by their labels, and each string of 4,627 bytes is a signature. -/
def marked : Oracles := { loud with verify := fun _ _ _ σ => decide (σ.length = 4627) }
def keyOf (i : Fin 4) : Bytes := .replicate 2592 (Fin.ofNat 256 (i.val + 1))
/-- Four parties, of which the last is corrupt and silent, one session, and the crate's shape for one nonce. -/
@[reducible] def quad : Setting where
  n := 4
  row := ⟨3, [1, 7], [1, 5], [1, 7, 49, 346, 949], [1, 7, 49, 277], 9, 227400, 4640, 46818⟩
  w := firstRow
  sh := ⟨1#usize, 48#usize, 15#usize⟩
  U := 1
  C := {3}
  set := .MlDsa87
  last := 0
  domain := arr 32#usize 0
  lasting _ := arr 32#usize 0
  SK := Unit
  keygen := (unif (Fin 4)).map fun i => (keyOf i, ())
  sign _ _ := .pure (some (zeros 4627))
  own _ _ _ := keyOf 3
  O := marked
  X := calls
variable (P : Published)
/-- The first dealer draws the published key in its key lots and the nonce back in the others. All other lots draw 0. -/
def short (i a : ℕ) : Pair := if i = 0 then (if a < 16 then P.s else back) else 0
/-- H is SHAKE256, and the points of each dealer at the party that follows it are 0. -/
def T : Table quad.sam
  | .h x => Fips204.real.out x | .g _ _ => 0 | .seed _ => 0 | .mask _ _ => 0
  | .draw e _ => (fun p => giving (used (quad.scales e.2.2.val).1) (used (quad.scales e.2.2.val).2) (short P e.2.1.val e.2.2.val) p.val, 0)
  | .coef e => fun _ => (0, (-(2 : Fq)⁻¹) • modq (short P e.2.1.val e.2.2.val).1)
def k (i : Fin 4) : Bytes × Unit := (keyOf i, ())
def fresh : Fresh quad := (0, 0, 0, 0)
def κ : Fin quad.U := ⟨0, Nat.one_pos⟩
abbrev g : Group := groupOf (Y := quad) P.a k
/-- The oracles of a call in the session with the name sid, once the guards are seen to change nothing. -/
def Q (sid : Bytes) : Oracles := tabled (based quad P.a) (T P) κ sid
/-- The same, where the identity keys give the signature that the game adds. -/
def O : Oracles := { Q P (zeros 64) with sign := marked.sign }
def u : Inputs where
  S := [1, 2, 3]
  id l := ⟨.MlDsa87, vecOf (.replicate 2592 (Fin.ofNat 256 l)), vecOf (zeros 64)⟩
  lasting _ := arr 32#usize 0
  seed _ _ := arr 64#usize 0
  rnd _ _ := arr 32#usize 0
  sh := quad.sh
  τ := τ0
  salt := arr 32#usize 0
  v := 0#usize
  ctx := (alloc.vec.Vec.new U8).deref
  M := (alloc.vec.Vec.new U8).deref
  later _ x := x
def R : Run := runOf (O P) (g P) u

/-- The setting is in order, and the run of the specification meets its premises. -/
structure Setup : Prop where
  (ok : quad.Ok) (group : ∃ grp, GroupIs grp (g P)) (drawn : ∀ i, k i ∈ quad.keygen.support)
  (vouches : (R P).Vouches) (plain : Plain P (R P)) (sid : (R P).sid = zeros 64)
  oracles : ∀ s : State quad, (∀ j, Calm (s.notes κ j)) → ∀ l x c, oraclesFor (T P) P.a k s κ l fresh x c = Q P x.sid
  streams : ∀ l m, Witness.Nil (streamsOf (T P) P.a κ l fresh m)
  secrets : ∀ i m : ℕ, Witness.Nil ((R P).dealing i).keys[m]!.2
  commits : ∀ i a x, (commitKey (O P) (zeros 64) i a x).1 = zeros 64 ∧ ∀ b, (commitNonce (O P) b (zeros 64) i a x).1 = zeros 64

/-! ## Rounds -/
/-- All strings that the parties hash for their decisions. -/
def strings : List (String × Bytes) := let R := R P
  [1, 2, 3].map (fun i => ("range-keys/header", zeros 64 ++ le 1 i ++ R.header i)) ++ [("range-keys/digests", zeros (64 * 65)),
    ("range-keys/deal", R.sid ++ R.dealReq ++ R.S.flatMap fun i => headerDig R.O R.sid i (R.header i)),
    ("range-keys/plan", R.deal ++ R.planReq), ("range-keys/group", zeros 128), ("range-keys/request", R.planDig ++ R.mu ++ R.request)]
/-- All links hold, all calls returned, the hashed strings are listed, and the session has the name zero or none. -/
structure Base (s : State quad) : Prop where
  (sound : s.sound) (whole : ¬ s.broke) (good : ∀ l, ProcGood (g P) (s.hall.proc κ l))
  (fine : ∀ j, (s.notes κ j).hashed ⊆ strings P) (calm : ∀ j, Calm (s.notes κ j))
  (named : ∀ x ∈ s.hall.names κ, x = zeros 64) (tried : s.tried = [])
/-- Each honest party l is in the state x l, and its notes meet N l. -/
def At (x : ℕ → Local) (N : ℕ → Notes → Prop) (s : State quad) : Prop :=
  Base P s ∧ ∀ l : Fin 4, l ≠ 3 → (s.hall.proc κ l).read = x (l.val + 1) ∧ N (l.val + 1) (s.notes κ l)
def Greeted' (s : State quad) : Prop := At P (fun _ => .idle) (fun _ _ => True) s ∧ ∀ l : Fin 4, l ≠ 3 →
  ∃ p, s.hall.pool[l.val]? = some (l, p) ∧ p.read = .greeted ((R P).greeted (l.val + 1)) ∧ ProcGood (g P) p
def Keyed (l : ℕ) (t : Notes) : Prop := ∀ i, t.eks i = (R P).ek l i
def Sent (i : ℕ) (t : Notes) : Prop := ∀ m, ∃ e ∈ t.links m, e.sid = zeros 64 ∧
  e.shown = shownTo (O P) (g P) ((R P).joined i) ((R P).dealing i) ((R P).dealMsg i) m ∧ e.secret = (R P).secret i m
def Vouched (t : Notes) : Prop := Nilas.formatted (label "range-keys/vouch") (statement (g P) (R P).pk (R P).τ) ∈ t.vouched
def Asked (t : Notes) : Prop :=
  Vouched P t ∧ (R P).requestDig ∈ t.echoed ∧ t.asked 0 = some (Nilas.formatted [] [], (R P).mu)
variable (grp : shape.Group)
/-- The requests c lead from a state with A to one with B, and the honest parties reply r. -/
def Leads (A : State quad → Prop) (c : Fin 4 → Ask) (r : ℕ → Bytes) (B : State quad → Prop) : Prop := ∀ s, A s → ∃ v s',
  Reach ((asks (Y := quad) grp κ c).run.serve (host (T P) P.a k grp) s) (some v, s') ∧ owned v.val = fill (g P) [1, 2, 3] r ∧ B s'
/-- The request to each honest party holds the bytes x. -/
def Holds (q : Fin 4 → Slice U8) (x : ℕ → Bytes) : Prop := ∀ l : Fin 4, l ≠ 3 → bytes (q l).val = x (l.val + 1)
/-- Rounds 1 to 4. -/
structure Early : Prop where
  hello : Leads P grp (· = start quad) (fun _ => .hello) (R P).life (Greeted' P)
  join : ∀ q : Slice U8, bytes q.val = (R P).lives →
    Leads P grp (Greeted' P) (fun l => .join l τ0 q) (R P).joinMsg (At P (fun l => .joined ((R P).joined l)) (Keyed P))
  deal : ∀ q, Holds q (R P).invite → Leads P grp (At P (fun l => .joined ((R P).joined l)) (Keyed P)) (fun l => .deal (q l))
    (R P).dealMsg (At P (fun l => .dealt ((R P).dealt l)) (Sent P))
  check : ∀ q, Holds q (R P).shows → Leads P grp (At P (fun l => .dealt ((R P).dealt l)) (Sent P)) (fun l => .check (q l))
    (fun _ => (R P).verdicts) (At P (fun l => .checked ⟨(R P).session l, (R P).held l⟩) fun _ _ => True)
/-- Rounds 5 to 9, and signing. -/
structure Late : Prop where
  echoDeal : ∀ q : Slice U8, bytes q.val = (R P).dealReq →
    Leads P grp (At P (fun l => .checked ⟨(R P).session l, (R P).held l⟩) fun _ _ => True) (fun _ => .echoDeal q)
      (fun l => ((R P).links l).echo (O P) (R P).deal) (At P (fun l => .echoed ((R P).echoed l)) fun _ t => (R P).deal ∈ t.echoed)
  spares : ∀ q, Holds q ((R P).tags (R P).deal) →
    Leads P grp (At P (fun l => .echoed ((R P).echoed l)) fun _ t => (R P).deal ∈ t.echoed) (fun l => .spares (q l))
      (fun l => pack ((R P).spot l)) (At P (fun l => .spared ((R P).echoed l)) fun _ _ => True)
  echoPlan : ∀ q : Slice U8, bytes q.val = (R P).planReq →
    Leads P grp (At P (fun l => .spared ((R P).echoed l)) fun _ _ => True) (fun _ => .echoPlan q)
      (fun l => ((R P).links l).echo (O P) (R P).planDig)
      (At P (fun l => .planned ((R P).planEchoed l)) fun _ t => (R P).planDig ∈ t.echoed)
  openKey : ∀ q, Holds q ((R P).tags (R P).planDig) →
    Leads P grp (At P (fun l => .planned ((R P).planEchoed l)) fun _ t => (R P).planDig ∈ t.echoed) (fun l => .openKey (q l))
      (fun l => pack ((R P).opening (R P).keyPlaces l)) (At P (fun l => .opened ((R P).keyOpened l)) fun _ _ => True)
  vouch : ∀ q : Slice U8, bytes q.val = (R P).ops (R P).keyPlaces →
    Leads P grp (At P (fun l => .opened ((R P).keyOpened l)) fun _ _ => True) (fun _ => .vouch q)
      (fun l => Honest.got ((R P).vouchSign l)) (At P (fun l => .signer ((R P).signer l)) fun _ => Vouched P)
  request : ∀ q : Slice U8, bytes q.val = (R P).request →
    Leads P grp (At P (fun l => .signer ((R P).signer l)) fun _ => Vouched P) (fun _ => .request q u.v u.ctx u.M)
      (fun l => ((R P).links l).echo (O P) (R P).requestDig) (At P (fun l => .signer ((R P).signing .Echoed l)) fun _ => Asked P)
  opens : ∀ q, Holds q (fun l => le 4 0 ++ (R P).tags (R P).requestDig l) →
    Leads P grp (At P (fun l => .signer ((R P).signing .Echoed l)) fun _ => Asked P) (fun l => .open (q l))
      (fun l => pack ((R P).opening (R P).places l)) (At P (fun l => .signer ((R P).signing .Held l)) fun _ => Asked P)
  answer : ∀ q : Slice U8, bytes q.val = le 4 0 ++ 1 :: (R P).ops (R P).places →
    Leads P grp (At P (fun l => .signer ((R P).signing .Held l)) fun _ => Asked P) (fun _ => .answer q)
      (fun l => pack ((R P).response l)) fun s => ∃ x : ℕ → Signer, (∀ l, (x l).pk = (R P).pk) ∧
        At P (fun l => .signer (x l)) (fun _ => Asked P) s
/-- The card and a signature that Verify takes would be a forgery at the start, and are none at the end. -/
def Judged : Prop := ∀ (c σ : Slice U8) (s : State quad), bytes c.val = (R P).card →
  Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used (R P).pk [] (bytes σ.val) [] = some (some true) →
  (∃ x : ℕ → Signer, (∀ l, (x l).pk = (R P).pk) ∧ At P (fun l => .signer (x l)) (fun _ => Asked P) s) →
  Forged (T P) P.a k grp ⟨c, u.ctx, u.M, [σ]⟩ (start quad) ∧ ¬ Forged (T P) P.a k grp ⟨c, u.ctx, u.M, [σ]⟩ s

end Refine.RangeKeys.Signed
