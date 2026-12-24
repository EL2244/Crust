import NunatakCores.Plain.Statement.Signers
import NunatakCores.Wire.Statement
/-! # Cores with the hash left alone: signing on messages

The game of `NunatakCores.Wire.Statement` for the exact form, over `Plain.Statement.Signers`. Points, pads, tags and what the adversary names are as there,
but for the tag keys of corrupt signers, which are fixed before the game and serve all keys.
The last step also holds the weighted point of the joint mask `m₀`, which is the part of `m̂` in multiples of `W`. It runs modulo `q` if `I > 1`, and `m₀` is zero if `I = 1`.

**Still ideal:** key generation, batches (steps 1 to 5), pair keys and digests, and the step to one hidden signer. Static corruption. The claims
hold for each function in place of the hash and of ExpandA. Time is not counted. -/
noncomputable section
namespace NunatakCores.Plain.Wire
open Classical Finset Function Common Common.KeyOnly SeedEngine
open NunatakCores.Wire (Rings Tag Bits Tagged Label Shared shared Links Message Notes)
variable {p : Profile} {Γ : Parties} {R : Rings Γ}

variable (R) in
/-- What the adversary names with a call, with the points of `m₀`. -/
structure Named extends NunatakCores.Wire.Named R where
  joint : Fin (5 * 256) → Γ.Party → Fq := 0
variable (w : Widths) (down : Fq →+ ZMod R.modulus) (C' : Finset Γ.Party)
/-- `down` brings a residue to the ring of the last step. -/
def Down : Prop := w.I = 1 ∨ ∀ z : ℤ, down z = z
/-- `m₀`. -/
def joint (x : Draw p) : Vec 5 ℤ := if w.I = 1 then 0 else fun i => w.W * (x.masks.1 i / w.W)
/-- The draw with `m_h` in place of `m̂`. -/
def apart (x : Draw p) : Draw p := { x with masks := (x.masks.1 - joint w x, x.masks.2) }
/-- The term of signer `j`, on the shared values and `m₀`. -/
def term (c : Γ.Crew) (j : Γ.Party) (N : Named R) (o : Shared R × Vec 5 Fq) (l : Label p) : l.Msg R :=
  NunatakCores.Wire.term C' c j N.toNamed o.1 l + match l with
    | .release .. => fun i => down (8 * (R.res.weight R.atRes (Γ.signers c) j * R.res.fill R.atRes C' (o.2 i) (N.joint i) j))
    | _ => 0
/-- The bits of `W = w₁ - ⌊J/2^b₂⌋` for `J = ⌊(2^(b₂ + 5) D + q)/2q⌋`. -/
def bitsOf (p : Profile) (D : Vec 6 Fq) (v : High) : Bits := fun e =>
  ((v e.1 - ((2 ^ (p.r₂ + 5) * (D e.1).val + q) / (2 * q) / 2 ^ p.r₂ : ℕ)).val / 2 ^ e.2.val : ℕ)
/-- The values for step 4. -/
def sceneOf (B : Book p Γ) (a : Name) : Scene p := (B.rounds a).getD ⟨default, ⟨default, 0, 0⟩, default, ⟨0, 0, 0, default⟩, 0⟩
def sends (B : Book p Γ) : (x : Call p Γ) → x.Reply → Option (Γ.Party × Label p)
  | .act n (.top i j msg), some _ => some (j, .top (n, i) msg)
  | .act n (.openBlock i j b), some _ => (B.phase j (n, i)).map fun t => (j, .block (n, i) b t.2)
  | .act n (.openNonce i j), some _ => (B.phase j (n, i)).map fun t => (j, .nonce (n, i) t.2)
  | _, _ => none
def waits (B : Book p Γ) (a : Name) (j : Γ.Party) : Option Told := match B.phase j a with
  | some (.after s, v) => if s = p.slots then some v else none
  | _ => none
def told (B : Book p Γ) (a : Name) (v : High) (ψ' : Vec 6 Fq) (ψ : Vec 5 Fq) : Tagged :=
  (bitsOf p (sceneOf B a).D v, ψ' - (16 : Fq) • (sceneOf B a).D, ψ)
/-- (T1) to (T4) and the further test, on the values that the signer was told. -/
def Passes (t : Vec 6 Fq) (B : Book p Γ) (a : Name) (v : Told) (ψ : Vec 5 Fq) : Prop := (sceneOf B a).Test w t v.chal (v.top, v.low, ψ)

variable (p R) in
abbrev Move := Call p Γ × Named R
abbrev Move.Reply (x : Move p R) : Type := x.1.Reply × Option (Message p R)
/-- Each move also shows the book, which holds no secret. -/
abbrev Move.Shows (x : Move p R) : Type := x.Reply × Book p Γ
variable (p R) in
abbrev Player := Public → Prog (Move p R) Move.Shows (Bytes × Sig)
variable (p R) in
abbrev State := KeyState p Γ × Links p R
variable (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (key : Key) (k : Γ.Party → R.Keys)
def post (N : Named R) (s : State p R) (j : Γ.Party) (l : Label p) : PMF (Option (Message p R) × Links p R) :=
  let a := l.attempt; let κ := sceneOf s.1.1 a; let x := s.1.2.1.draw s.1.2.2 a
  s.1.1.requests[a.1]?.elim (.pure (none, s.2)) fun r => s.2.send (Γ.honest r.crew) j l (term down C' r.crew j N
    (shared key.2 k N.theta (bitsOf p κ.D ((s.1.2.1.scene w key.1.2 a κ.known).top x)) (apart w x), modq (joint w x)) l)
/-- One move. -/
def move {Q' : Type} {R' : Q' → Type} : (x : Move p R) → State p R → Prog Q' R' (x.Reply × State p R)
  | (.act n (.finish i j ψ), N), (⟨B, s⟩, W) => match waits B (n, i) j with
    | some v => if N.reply + W.kept (n, i) v j = R.tag (k j) (told B (n, i) v.top v.low ψ) then
        if Passes w key.pub.2 B (n, i) v ψ then
          let B := { B.close j (n, i) with sent := update B.sent (n, i) (insert j (B.sent (n, i))) }
          (fun o => ((some none, o.1), (B, s), o.2)) <$> sample (post w down C' key k N ((B, s), W) j (.release (n, i) v ψ))
        else pure ((some none, none), (B.close j (n, i), s), W)
      else pure ((none, none), (B, s), W)
    | none => pure ((none, none), (B, s), W)
  | (x, N), (s, W) => do
    let o ← whole w H Q key x s
    (fun m => ((o.1, m.1), o.2, m.2)) <$> sample ((sends o.2.1 x o.1).elim (.pure (none, W)) fun z => post w down C' key k N (o.2, W) z.1 z.2)
def step {Q' : Type} {R' : Q' → Type} (x : Move p R) (s : State p R) : Prog Q' R' (x.Shows × State p R) :=
  (fun o => ((o.1, o.2.1.1), o.2)) <$> move w down C' H Q key k x s
variable (bad : Γ.Party → R.Keys)
/-- A key with its tag keys. Corrupt signers hold the tag keys `bad`. -/
def dealt : PMF (Key × (Γ.Party → R.Keys)) := do
  let key ← newKey expandA; let k ← unif (Γ.Party → R.Keys); pure (key, fun j => if j ∈ Γ.C then bad j else k j)
/-- The game for one key. -/
def game (A : Player p R) : (World.plain H expandA).Prog Prop := do
  let d ← sample (dealt expandA bad)
  let ((msg, σ), s, _) ← (A d.1.pub).serve (step w down C' H Q d.1 d.2) (({}, {}, {}), {})
  pure ((← accepts (World.plain H expandA).hash 55 d.1.pub.pk msg σ) ∧ msg ∉ s.1.signed)

/-! ## The reduction -/
def opened (B : Book p Γ) (c : Γ.Crew) (z : Vec 5 ℤ) : (l : Label p) → (rest u : l.Msg R) → l.Msg R := fun l rest u =>
  let t := B.truth l.attempt; let x := told B l.attempt t.1 t.2.1 t.2.2
  match l, rest, u with
  | .top .., rest, _ => x.1 + rest
  | .block _ b _, rest, _ => onSlot b x.2.1 + rest
  | .nonce .., rest, u => (x.2.2 + rest.1, fun v => if v ∈ Γ.honest c then u.2 v else
      (if v ∈ Γ.signers c then R.tag (bad v) x else 0) + rest.2 v)
  | .release .., rest, _ => (fun i => (z i : ZMod R.modulus)) + rest
def fake (N : Named R) (B : Book p Γ) (M : Notes p R) (z : Vec 5 ℤ) (j : Γ.Party) (l : Label p) : PMF (Option (Message p R) × Notes p R) :=
  B.requests[l.attempt.1]?.elim (.pure (none, M)) fun r => let S := Γ.honest r.crew
    if j ∈ S \ M.who l then (unif (l.Msg R)).map fun u =>
      let known := term down C' r.crew j N ({ zeta := -N.theta }, 0) l
      let y := l.shown j (if S.erase j ⊆ M.who l then opened bad B r.crew z l (known - M.excess l) u else u)
      (some ⟨l, y⟩, ⟨update M.who l (insert j (M.who l)), update M.excess l (M.excess l + y - known)⟩)
    else .pure (none, M)
def relay (pub : Public) : (x : Move p R) → Book p Γ × Notes p R → Prog (Ask p) Ask.Reply (x.Reply × Book p Γ × Notes p R)
  | (.act n (.finish i j ψ), N), (B, M) => match waits B (n, i) j, B.requests[n]? with
    | some v, some r => if Γ.honest r.crew ⊆ M.who (.nonce (n, i) v) ∧ N.reply = (M.excess (.nonce (n, i) v)).2 j then do
        let o ← Book.step w H Q pub (.act n (.finish i j ψ)) B
        match o.1 with
        | some z =>
          if Passes w pub.2 B (n, i) v ψ then
            (fun m => ((some none, m.1), o.2, m.2)) <$> sample (fake down C' bad N o.2 M (z.getD 0) j (.release (n, i) v ψ))
          else pure ((some none, none), o.2, M)
        | none => pure ((none, none), o.2, M)
      else pure ((none, none), B, M)
    | _, _ => pure ((none, none), B, M)
  | (x, N), (B, M) => do
    let o ← Book.step w H Q pub x B
    (fun m => ((o.1, m.1), o.2, m.2)) <$> sample ((sends o.2 x o.1).elim (.pure (none, M)) fun z => fake down C' bad N o.2 M 0 z.1 z.2)
/-- The adversary against the game of `Plain.Statement.Online`. -/
def simulate (A : Player p R) : Adversary p := fun pub => Prod.fst <$> (A pub).serve
  (fun x s => (fun o => ((o.1, o.2.1), o.2)) <$> relay w down C' H Q bad pub x s) ({}, {})

/-! ## Many keys -/
variable (p R) in
abbrev AnyPlayer (K : ℕ) := (Fin K → Public) → Prog (Fin K × Move p R) (fun x => x.2.Shows) (Fin K × Bytes × Sig)
variable {K : ℕ}
def gameMany (A : AnyPlayer p R K) : (World.plain H expandA).Prog Prop := do
  let d ← sample (each K fun _ => dealt expandA bad)
  let ((n, msg, σ), st) ← (A fun n => (d n).1.pub).serve (σ := Fin K → State p R)
    (fun x st => (fun r => (r.1, update st x.1 r.2)) <$> step w down C' H Q (d x.1).1 (d x.1).2 x.2 (st x.1)) fun _ => (({}, {}, {}), {})
  pure ((← accepts (World.plain H expandA).hash 55 (d n).1.pub.pk msg σ) ∧ msg ∉ (st n).1.1.signed)
/-- The adversary against one key. It guesses a place for this key, and runs the other keys itself. -/
def anyKey [NeZero K] (A : AnyPlayer p R K) : Player p R := fun pub => do
  let n ← sample (unif (Fin K)); let d ← sample (each K fun _ => dealt expandA bad)
  (·.1.2) <$> (A (update (fun j => (d j).1.pub) n pub)).serve (σ := Fin K → State p R) (fun x st =>
    if x.1 = n then (·, st) <$> call x.2 else (fun r => (r.1, update st x.1 r.2)) <$> step w down C' H Q (d x.1).1 (d x.1).2 x.2 (st x.1))
    fun _ => (({}, {}, {}), {})

/-! ## The claims -/
/-- **Messages show no more than the ideal steps.** -/
def Realizes : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (w : Widths) (down : Fq →+ ZMod R.modulus) (C' : Finset Γ.Party)
    (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (bad : Γ.Party → R.Keys) (A : Player p R) (m : ℕ) (ε : ℝ),
  Γ.Ok → R.Ok ε → Down w down → Γ.C ⊆ C' → #C' = Γ.f → (∀ pub, Law.Calls (fun _ => true) (A pub) m) → let W := World.plain H expandA
  W.Pr (game w down C' H expandA Q bad A) ≤ W.Pr (Plain.game w H expandA Q (simulate w down C' H Q bad A)) + m * ε
/-- **Theorem 1 on messages,** for `K` keys. -/
def Unforgeable : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (w : Widths) (down : Fq →+ ZMod R.modulus) (C' : Finset Γ.Party)
    (H : Bytes → Out) (expandA : Rho → Mat) (Q L K : ℕ) [NeZero K] (bad : Γ.Party → R.Keys) (A : AnyPlayer p R K) (m : ℕ) (ε : ℝ),
  Ok p w → Γ.Ok → R.Ok ε → Down w down → Γ.C ⊆ C' → #C' = Γ.f → 6 ≤ L → (∀ pub, Law.Calls (fun _ => true) (A pub) m) →
  (World.plain H expandA).Pr (gameMany w down C' H expandA Q bad A) ≤
    K * (bound w H expandA Q (simulate w down C' H Q bad (anyKey w down C' H expandA Q bad A)) L + m * ε)
end NunatakCores.Plain.Wire
