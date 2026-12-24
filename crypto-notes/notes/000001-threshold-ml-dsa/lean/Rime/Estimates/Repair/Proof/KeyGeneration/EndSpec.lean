import Rime.Estimates.Repair.Proof.KeyGeneration.Plan
/-! # Suites 7 and 11: the last layer of key generation

The layer bottom runs the box of secrets at its last level, 13, over the game after key generation. The hash in
signing and FIPS 204's hash are those of the game below, and the other oracles and the cells of the box are private
copies. The layer holds neither the hidden piece nor the keys of F of honest parties. It plants the game's ρ and
matrix, and it passes tries, loads, the name and requests below. When the opening of the dealer ld is shown, it reads
the images of the other dealers from pads at their listed digests and deals them below, with the other images of ld.
These steps skip tests of the box, and the last step does not read its flag lost, which only adds wins. An oracle call
is answered from capped data (Data.Fits). -/
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
/-- A program of the layer. It calls the game after key generation, and private copies of the oracles and cells of the
box. -/
abbrev End (T : Signer G) := Prog (Dealt.Call T ⊕ (Ora T ⊕ Cell G)) (Two Dealt.Call.Reply (Below T))
/-- A program of the box, on the private copies. -/
def side (p : Low T α) : End T α := p.via fun z => call (Sum.inr z)
/-- A call of the game after key generation. -/
def down (x : Dealt.Call T) : End T x.Reply := call (Sum.inl x)
variable (C' : PieceSet G) (ld : Party G)
/-- The image of the piece of C, from the listed hidden images and the pads. -/
def imageAt (l : Listing G) (pad : Party G → List Wide) (C : PieceSet G) : Option (Vec 6 Fq) := do
  let j ← dealer C; let k := (dealtBy j).idxOf C; Wide.read (Wide.xor (← (← l j).2[k]?) (← (pad j)[k]?))
/-- The pads at the digests that the dealers listed. -/
def padsOf (V : Dig) (l : Listing G) : Low T (Party G → List Wide) :=
  each G.n fun j => (l j).elim (pure []) fun d => List.ofFn <$> cell (.pad V j d.1)
/-- What an oracle call reads of the state of the box: the planted ρ, sid and matrix, the description's digest, the coin
toss, the seeds shown so far, the images of the dealer ld and its opening. -/
structure Data (G : Setting) where
  (rho₀ : Key) (sid₀ : Dig) (A₀ : Mat) (pid : Option Dig) (toss : Option (Key × Dig × (Party G → Key) × (Party G → Coin)))
  (shown : List (ℕ × PieceSet G × Key)) (image : Option (Dig × List (Vec 6 Fq) × Dig × List Wide)) (si : Option Seed)
/-- The data in a state of the box. -/
def Box'.data (s : Box' T) : Data G := ⟨s.rho₀, s.sid₀, s.A₀, s.pid, s.toss, s.shown, s.image, s.si⟩
/-- A state of the box that holds these data and nothing else. -/
def Data.box (T : Signer G) (d : Data G) : Box' T := ⟨d.rho₀, d.sid₀, d.A₀, d.pid, [], fun _ => none, [], none, [], none,
  fun _ => none, d.toss, none, fun _ _ => none, [], [], d.shown, none, d.image, d.si, none, none, fun _ => none, [], [], [], none,
  fun _ => T.empty, [], false, false⟩
/-- The cap on the data: at most Q_run times G.width shown seeds, and one image and one hidden image for each set that ld
deals. -/
def Data.Fits (d : Data G) : Prop := d.shown.length ≤ G.W.qRun * G.width ∧
  ∀ x ∈ d.image, x.2.1.length = (dealtBy ld).length ∧ x.2.2.2.length = (dealtBy ld).length
/-- The answer to an oracle call. The hash in signing and FIPS 204's hash pass below, and the others are read as the box
reads them at level 13. -/
def answerOf (d : Data G) : (z : Ora T) → End T z.Ans
  | .s x => down (.s x) | .f y => down (.f y) | z => side (ask ld 13 (d.box T) z)
/-- The state of the layer: that of the box, and the keys that the game below gave. -/
abbrev Last (T : Signer G) := Box' T × (Party G → G.W.identity.VK)
/-- How the layer answers each operation of the box. pub goes to answerOf, and tries, load, name and request pass below.
showSi shows the opening of ld, deals the images below and takes the image of the hidden piece. The rest is the box at
level 13. -/
def finish : (x : Op T) → Last T → End T (x.Reply × Last T)
  | .pub z, s => (·, s) <$> answerOf ld s.1.data z
  | .tries, s => (fun r => (some r, { s.1 with piece := some (r.map (·, 0)) }, s.2)) <$> down .tries
  | .showSi l, s => match s.1.image with
    | some (V, ims, r) => do
      let x ← side (cell .si); let pad ← side (padsOf V l)
      let t ← down (.deal fun C => if dealer C = some ld then ims.getD ((dealtBy ld).idxOf C) 0 else (imageAt l pad C).getD 0)
      pure (some x, { s.1 with si := x, listed := l, image := some (V, ims.set ((dealtBy ld).idxOf C') (t.getD 0), r) }, s.2)
    | none => pure (none, s)
  | .load i E k seed, s => (fun r => (some r,
      ({ s.1 with seeds := s.1.seeds ++ ((held i).filter (· ∉ cover C')).map fun C => (C, seed C) }, s.2))) <$> down (.load i E k)
  | .name gid vs, s => (fun r => (some r, s)) <$> down (.name gid ((s.1.seen.map (·.2.2.1)).getD 0) vs)
  | .request i l free x, s => (fun r => (some r, s)) <$> down (.request i l free x)
  | x, s => (fun r => (r.1, r.2, s.2)) <$> side (answer C' ld 13 x s.1)
/-- The layer from the box of secrets to the game after key generation. It takes ρ and the matrix from its input and draws
sid. -/
def bottom {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) : Bottom T where
  σ := Last T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first i := (fun sid => ((), (⟨i.1, sid, i.2.1, none, none, [], none, none⟩ : Data G).box T, i.2.2)) <$> sample (unif Dig)
  host := finish C' ld
  last o _ := pure (o.getD ([], [], [], []))
abbrev toDealt (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (upper C' ld T r).comp (bottom T C' ld)
def readsOf (d : Data G) : (x : Call T) →
    Prog (Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G) (Two Dealt.Call.Reply (Two Nothing (Below T))) x.Reply
  | .ora z => right (answerOf ld d z) | .name _ => pure () | .start _ | .step .. | .request .. | .away .. => pure none
  | .recover .. => pure (false, [])
  | .spare .. => pure none | .adopt .. => pure (false, [], [])
def Profiled : Prop := ∀ G (T : Signer G) C' ld w r, Fit T C' ld w → let L := toDealt T C' ld r
  L.Reads Call.isOra Dealt.Call.isOra (·.2.1.data) (readsOf ld) (max · (width G)) ∧
  ∃ Inv, (∀ s, Inv s → s.2.1.data.Fits ld) ∧
    L.Steps Call.isOra (Sum.elim Dealt.Call.isOra fun _ => true) Inv (work G w * (work G w + width G + 1)) ∧
    L.Steps Call.isOra (onBelow Dealt.Call.isOra) Inv (w + 1) ∧ L.Steps Call.isOra (onBelow (!Dealt.Call.isOra ·)) Inv 1
end Rime.Estimates.Repair.Still.Keygen
