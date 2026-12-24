import Rime.Mldsa87.Proof.KeyGeneration.Plan
/-! # Key generation at ML-DSA-87: the last layer, onto the game after key generation

The layer bottom runs the box of secrets at level 13 on private oracles for H and ExpandA, and plants the ρ and A that
dealtGame gives it. It holds neither the hidden piece nor a key of F that the proof hides. When ld opens, it reads the
images of the other dealers from their digests, hands them to the game and gets the image of the hidden piece. It
passes the draw of that piece, the loads, the name of the group and the session requests on. These steps skip the
tests of the box, and the last step does not read the flag lost, which only adds wins.

The routine for an oracle call looks a seed up in a list of up to qRun shown seeds. For a quantum adversary it does so
in superposition, and no claim counts the gates or the memory for that. -/
noncomputable section
namespace Rime.Mldsa87.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
/-- A program on the game after key generation and on private oracles and tables. -/
abbrev End (T : Signer G) := Prog (Dealt.Call T ⊕ (Ora T ⊕ Cell G)) (Two Dealt.Call.Reply (Below T))
/-- A program on the private oracles and tables. -/
def side (p : Low T α) : End T α := p.via fun z => call (Sum.inr z)
/-- A call of the game after key generation. -/
def down (x : Dealt.Call T) : End T x.Reply := call (Sum.inl x)
variable (C' : PieceSet G) (ld : Party G)
/-- The image of the piece of C, from the listed padded images and the pads. -/
def imageAt (l : Listing G) (pad : Party G → List Wide) (C : PieceSet G) : Option (Vec 8 Fq) := do
  let j ← dealer C; let k := (dealtBy j).idxOf C; Wide.read (Wide.xor (← (← l j).2[k]?) (← (pad j)[k]?))
/-- The pads that the listed digests give. -/
def padsOf (V : Dig) (l : Listing G) : Low T (Party G → List Wide) :=
  each G.n fun j => (l j).elim (pure []) fun d => List.ofFn <$> cell (.pad V j d.1)
/-- The part of the box's state that the answer to an oracle call reads. -/
structure Data (G : Setting) where
  (rho₀ : Key) (sid₀ : Dig) (A₀ : Mat) (pid : Option Dig) (toss : Option (Key × Dig × (Party G → Key) × (Party G → Dig)))
  (shown : List (ℕ × Key)) (image : Option (Dig × List (Vec 8 Fq) × Dig × List Wide)) (si : Option Seed)
/-- The data of a state. -/
def Box'.data (s : Box' T) : Data G := ⟨s.rho₀, s.sid₀, s.A₀, s.pid, s.toss, s.shown, s.image, s.si⟩
/-- A state of the box with these data and all else empty. -/
def Data.box (T : Signer G) (d : Data G) : Box' T := ⟨d.rho₀, d.sid₀, d.A₀, d.pid, [], fun _ => none, [], none, [], none,
  fun _ => none, d.toss, none, fun _ _ => none, [], [], d.shown, none, d.image, d.si, none, none, fun _ => none, [], [], [], none,
  fun _ => T.empty, [], false, false⟩
/-- The data hold at most qRun shown seeds, and, once ld has sent its images, one image and one padded image for each
piece that ld deals. -/
def Data.Fits (d : Data G) : Prop := d.shown.length ≤ G.W.qRun ∧
  ∀ x ∈ d.image, x.2.1.length = (dealtBy ld).length ∧ x.2.2.2.length = (dealtBy ld).length
/-- The answer to an oracle call. The session hash and FIPS 204's hash are those of the game below, and the rest is read
as at level 13. -/
def answerOf (d : Data G) : (z : Ora T) → End T z.Ans
  | .s x => down (.s x) | .f y => down (.f y) | z => side (ask C' ld 13 (d.box T) z)
/-- The state of the layer: that of the box, and the session keys that the game below shows. -/
abbrev Last (T : Signer G) := Box' T × (Party G → G.W.identity.VK)
/-- The answer to each call of the box. -/
def finish : (x : Op T) → Last T → End T (x.Reply × Last T)
  | .pub z, s => (·, s) <$> answerOf C' ld s.1.data z
  | .vs a, s => pure (some (s.2 a), s)
  | .tries, s => (fun r => (some r, { s.1 with piece := some (r.map (·, 0)) }, s.2)) <$> down .tries
  | .showSi l, s => match s.1.image with
    | some (V, ims, r) => do
      let x ← side (cell .si); let pad ← side (padsOf V l)
      let t ← down (.deal fun C => if dealer C = some ld then ims.getD ((dealtBy ld).idxOf C) 0 else (imageAt l pad C).getD 0)
      pure (some x, { s.1 with si := x, listed := l, image := some (V, ims.set ((dealtBy ld).idxOf C') (t.getD 0), r) }, s.2)
    | none => pure (none, s)
  | .load i E k, s => (fun r => (some r, s)) <$> down (.load i E k)
  | .name gid vs, s => (fun r => (some r, s)) <$> down (.name gid vs)
  | .request i l free x, s => (fun r => (some r, s)) <$> down (.request i l free x)
  | x, s => (fun r => (r.1, r.2, s.2)) <$> side (answer C' ld 13 x s.1)
/-- The layer from the box of secrets to the game after key generation. -/
def bottom {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) : Bottom T where
  σ := Last T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first i := (fun sid => ((), (⟨i.1, sid, i.2.1, none, none, [], none, none⟩ : Data G).box T, i.2.2)) <$> sample (unif Dig)
  host := finish C' ld
  last o _ := pure (o.getD ([], [], [], []))
/-- The layer from the inner game to the game after key generation, for run r of the party h. It plants the given ρ and A
in the target runs and plays key generation without the hidden piece. -/
abbrev toDealt (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (upper C' ld T r).comp (bottom T C' ld)
/-- The routine of toDealt for an oracle call, from the data. Its values at messages are not read. -/
def readsOf (d : Data G) : (x : Call T) →
    Prog (Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G) (Two Dealt.Call.Reply (Two Nothing (Below T))) x.Reply
  | .ora z => right (answerOf C' ld d z) | .name _ => pure () | .start _ | .step .. | .request .. | .away .. => pure none
  | .recover .. => pure (false, [])
/-- The layer toDealt forwards a call of the session hash or of FIPS 204's hash, or answers by at most width G private
calls from data that fit. Each step makes a bounded number of oracle and private calls, at most w + 1 of them calls of
the oracles below, and sends at most one message below. -/
def Profiled : Prop := ∀ G (T : Signer G) C' ld w r, Fit T C' ld w → let L := toDealt T C' ld r
  L.Reads Call.isOra Dealt.Call.isOra (·.2.1.data) (readsOf C' ld) (max · (width G)) ∧
  ∃ Inv, (∀ s, Inv s → s.2.1.data.Fits ld) ∧
    L.Steps Call.isOra (Sum.elim Dealt.Call.isOra fun _ => true) Inv (work G w * (work G w + width G + 1)) ∧
    L.Steps Call.isOra (onBelow Dealt.Call.isOra) Inv (w + 1) ∧ L.Steps Call.isOra (onBelow (!Dealt.Call.isOra ·)) Inv 1
end Rime.Mldsa87.Keygen
