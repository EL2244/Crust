import Rime.Proof.Claims
/-! # Rime: Recover on recovery data of other descriptions

The game is the forgery game on typed oracles, with two more moves. The adversary may hand an honest party recovery
data of another description of the same row and the same number of attempts, and send session requests to the process
that a success makes. Honest parties run no key generation on other descriptions, so such a Recover passes only after
a forged certification or a collision with a guessed mac. A seed that serves two groups is not covered. Q_g bounds the
runs of the party h. -/
noncomputable section
namespace Rime.Model.OtherGroups
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {β : Type}

inductive Far (ρ : Row) (W : World ρ.n)
  | recover (j : Fin ρ.n) (p : Description (setting ρ W)) (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | request (m : ℕ) (y : Masked.Req ρ W)
abbrev Far.Reply : Far ρ W → Type | recover .. => Bool | request _ y => Option y.Rep
structure Side (ρ : Row) (W : World ρ.n) where
  (procs : List (Group (setting ρ W) × Held (setting ρ W))) (kept : ℕ → Store ρ W) (log : Log ρ W)
def Side.empty : Side ρ W := ⟨[], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩
def Side.add (t : Side ρ W) (o : Option (Group (setting ρ W) × Held (setting ρ W))) : Side ρ W := { t with procs := t.procs ++ o.toList }
def Side.request (t : Side ρ W) (m : ℕ) (y : Masked.Req ρ W) : X (signer ρ W) (Option y.Rep × Side ρ W) := match t.procs[m]? with
  | some (g, a) => (fun r => (r.1, { t with kept := update t.kept m r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ t.log }))
      <$> (session g a.toShare y (t.kept m)).via (a.answer (T := signer ρ W))
  | none => pure (none, t)
def Takes (vk : Keys ρ W) (named : Option (Description (setting ρ W))) (j : Fin ρ.n) (p : Description (setting ρ W)) (i : Fin ρ.n) : Prop :=
  j ∉ W.C ∧ (∃ p₀ ∈ named, p ≠ p₀) ∧ Injective p.keys ∧ vk j = some (p.keys i)
abbrev Ask (ρ : Row) (W : World ρ.n) := Ora (signer ρ W) ⊕ Move ρ W ⊕ Far ρ W
abbrev Ask.Reply : Ask ρ W → Type := Two Ora.Ans (Two Move.Reply Far.Reply)
def host (x : Tests) : (y : Ask ρ W) → State ρ W × Side ρ W → X (signer ρ W) (y.Reply × State ρ W × Side ρ W)
  | .inl z, s => (·, s) <$> call z
  | .inr (.inl y), s => (fun r => (r.1, r.2, s.2)) <$> answer x y s.1
  | .inr (.inr (.recover j p i r)), s => if Takes s.1.vk s.1.description j p i then
      (fun o => (o.isSome, s.1, s.2.add o)) <$> (recover p (s.1.seed j) i r).run else pure (false, s)
  | .inr (.inr (.request m y)), s => (fun r => (r.1, s.1, r.2)) <$> s.2.request m y
abbrev Player (W : World ρ.n) := Keys ρ W → Prog (Ask ρ W) Ask.Reply (Output ρ W)
def game (x : Tests) (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Ask.Reply (W := W)) (Output ρ W) :=
  .on Ora.law ((fun y => (y.1, y.2, .empty)) <$> setup) (host x)
    fun f s => final k least weak (f, 0) { s.1 with log := s.2.log ++ s.1.log }

abbrev Low (W : World ρ.n) := Prog (Call (signer ρ W) ⊕ _root_.Empty) (Two Call.Reply Nothing)
def ask (c : Call (signer ρ W)) : Low W c.Reply := call (Sum.inl c)
def own (p : X (signer ρ W) β) : Low W β := p.via fun z => ask (.ora z)
def passed (p : Below ρ W (Ora.Ans (T := signer ρ W)) β) : Low W β := p.via fun
  | .inl (.inl z) => ask (.ora z) | .inl (.inr y) => ask y.call | .inr e => e.elim
def macOf (j : Fin ρ.n) (p : Description (setting ρ W)) (V pub : Dig) (i : ℕ) (secret : Bytes) : List Key → Low W (Option Dig)
  | [] => pure none
  | rnd :: l => do
    let o : Option _ ← ask (.away j (.certify (.inl p) V pub i secret [] rnd))
    o.elim (macOf j p V pub i secret l) fun r => pure (some r.1)
def opened (l : List Key) (j : Fin ρ.n) (p : Description (setting ρ W)) (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) :
    OptionT (Low W) (Group (setting ρ W) × Held (setting ρ W)) := do
  let g ← OptionT.mk (own (check p r).run); let pub ← OptionT.mk (own (H (.publicValues r.publicValues)).run)
  let b := r.certifications i; let n := number (G := setting ρ W) i
  let pad ← OptionT.mk (ask (.away j (.reopen (.inl p) r.view pub n b.1 b.2))); let secret := xorBytes b.1.1 pad.bytes
  let mac ← OptionT.mk (macOf j p r.view pub n secret l)
  if mac = b.1.2 then pure (g, ← OptionT.mk (own (load r.publicValues i (keys secret)).run)) else failure
structure Desk (W : World ρ.n) where (vk : Keys ρ W) (named : Option (Description (setting ρ W))) (links : Links) (side : Side ρ W)
def Desk.names (u : Desk W) : Move ρ W → Option (Description (setting ρ W))
  | .name p => if u.named = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, u.vk j = some (p.keys j) then p else u.named
  | _ => u.named
def home (W : World ρ.n) (l : List Key) : Layer (Keys ρ W) (Ask.Reply (W := W)) (Output ρ W)
    (Keys ρ W) (Call.Reply (T := signer ρ W)) (Forgery (setting ρ W)) where
  σ := Desk W
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ⟨vk, none, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, .empty⟩)
  host
    | .inl z, u => .ask (.inl (.ora z)) fun r => .ret (r, u)
    | .inr (.inl y), u => (fun r => (r.1, { u with named := u.names y, links := r.2 })) <$> passed (relay y u.links)
    | .inr (.inr (.recover j p i r)), u => if Takes u.vk u.named j p i then
        (fun o => (o.isSome, { u with side := u.side.add o })) <$> (opened l j p i r).run else pure (false, u)
    | .inr (.inr (.request m y)), u => (fun r => (r.1, { u with side := r.2 })) <$> own (u.side.request m y)
  last f _ := pure ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩

/-- A premise of the bounds. For each key and digest, one value of the fixed list l, put for rnd, makes the identity
signer return. The length of the list multiplies the count of moves. -/
def Returns (W : World ρ.n) (l : List Key) : Prop :=
  ∀ y (m : Dig), ∃ rnd ∈ l, (W.identity.sign (W.identity.gen y).2 (context "certify") m.bytes rnd).isSome
def plain (A : Model.Player (typed (signer ρ W)) (Output ρ W)) : Player W := fun vk =>
  (A vk).via fun | .inl z => call (Sum.inl z) | .inr y => call (Sum.inr (Sum.inl y))
def Covers : Prop := ∀ (ρ : Row) (W : World ρ.n) x k least weak A,
  (game x k least weak).chance (plain A) = chance x (typed (signer ρ W)) k least weak A
def Same : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (k : Counts) weak l (A : Player W), Sound W → Returns W l → k.Under W →
  (game ⟨true, true⟩ k False weak).chance A ≤ (Rime.game (signer ρ W) (claim weak)).chance ((home W l).run A)
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Counts) weak (v : Gains) N l (A : Player W), x.Ok ρ → k.Under W → Returns W l →
    P Sum.isLeft A v → Sends Sum.isLeft A N → (game x k False weak).chance A ≤ zero W v N +
      termsMasked solvers C' y (claim weak) ld ((home W l).run A) (v.under id (calls (setting ρ W) (Share.work ρ) N)) ((l.length + 2) * N)
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Claims : Prop := Covers ∧ Same ∧ Bound ∧ Counted ∧ Quantum
end Rime.Model.OtherGroups
