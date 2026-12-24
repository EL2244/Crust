import Rime.Proof.Game.Down
import Rime.Proof.Shake.Game
/-! # Rime: the reductions for the identity scheme as code

Below the game with the scheme as code stands the forgery game in a world whose signatures are marks and whose keys
show their seeds. The layer marker runs Verify on each signature that the adversary brings and asks for the real
signature of each mark. The layer rekey answers these requests. It reads the seeds from the keys below, computes the
real keys, and carries them to the keys below by at most n exchanges of two keys, for n parties, in the named
description and in each hash input that has the form of a description. The layers toSpots and toMat lead from both
functions to whole streams, and forger is the forger of an identity key. The code of rekey uses no choice. toSpots,
forger and the layers below them find the point that a string encodes through the inverse of the encoding, which is
not written as a parser, and marker tests equality of keys and signatures with no named procedure. -/
open Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α VK : Type}

abbrev Mark (σ : Type) := (Rime.Signed × Key) × Option σ
abbrev marks (lab : Key ↪ VK) (σ : Type) : Scheme :=
  ⟨VK, Key, Mark σ, fun xi => (lab xi, xi), fun _ c m rnd => some (((c, m), rnd), none), fun _ c m s => s.1.1 = (c, m)⟩
abbrev marked {n : ℕ} (W : World n) (lab : Key ↪ VK) (σ : Type) : World n := { W with identity := marks lab σ }
def bad : Mark σ := ((([], []), 0), none)
variable {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ)
abbrev Want (n : ℕ) := Fin n × Rime.Signed × Key
abbrev Mid (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) : (Hash ⊕ Model.Move ρ W) ⊕ Want ρ.n → Type :=
  Two (Two (Ans L) Model.Move.Reply) fun _ => Option σ

def value (u : Y (signer ρ (marked W₀ lab σ)) Dig) : Code C.L Dig := (·.getD 0) <$> (up C u).run
def toMark (vk : VK) (c : String) (d : Dig) (s : σ) : Code C.L (Mark σ) :=
  (fun b : Bool => if b then (((context c, d.bytes), 0), some s) else bad) <$> S.verify vk (context c) d.bytes s
inductive Stage (n : ℕ) (σ : Type) | live | wait (e₁ : Fin n → FirstEntry) (s : σ) (mr : Mark σ) | off
def markReply (p : Description (setting ρ (marked W₀ lab σ))) (i : Fin ρ.n) :
    Stage ρ.n σ → Reply ρ (marked W₀ lab σ) σ → Code C.L (Rime.Reply (setting ρ (marked W₀ lab σ)))
  | _, .one e => pure (.one e)
  | .wait e₁ s mr, .two e => do
    let vw₁ ← value C do view (← H (.description p)) 1 fun j => .one (e₁ j)
    .two <$> each ρ.n fun j => do
      let m ← toMark C S (p.keys j) "round" (← value C (roundDigest vw₁ j (e j).1)) (e j).2
      pure ((e j).1, if j = i then (if (e j).2 = s ∧ m.1.1 = mr.1.1 then mr else bad) else m)
  | _, .two e => pure (.two fun j => ((e j).1, bad))
  | _, .three e l => pure (.three e l)
  | _, .four e => pure (.four e)
def markRec (p : Description (setting ρ (marked W₀ lab σ))) (r : Rec ρ (marked W₀ lab σ) σ) : Code C.L (RecoveryData (setting ρ (marked W₀ lab σ))) := do
  let gid ← value C (named p r.V r.pub)
  (⟨r.V, r.pub, ·⟩) <$> each ρ.n fun j => ((r.seals j).1, ·) <$> do
    toMark C S (p.keys j) "certify" (← value C (H (.certify gid (number (G := setting ρ (marked W₀ lab σ)) j) (r.seals j).1))) (r.seals j).2
structure Notes (ρ : Row) (W : World ρ.n) (σ : Type) where
  (vk : Keys ρ W) (params : Option (Description (setting ρ W))) (runs : List (Fin ρ.n × Stage ρ.n σ))
abbrev Under (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) :=
  Prog (((Hash ⊕ Model.Move ρ W) ⊕ Want ρ.n) ⊕ _root_.Empty) (Two (Mid ρ W σ L) Nothing)
section
variable {W : World ρ.n} {L : ℕ}
def hashed (p : Code L α) : Under ρ W σ L α := p.via fun z => .ask (.inl (.inl (.inl z))) .ret
def moved (y : Model.Move ρ W) : Under ρ W σ L y.Reply := .ask (.inl (.inl (.inr y))) .ret
def wanted (j : Fin ρ.n) (mr : Mark σ) : Under ρ W σ L (Option σ) := .ask (.inl (.inr (j, mr.1))) .ret
end
def settle (j : Fin ρ.n) (r : Reply ρ (marked W₀ lab σ) σ) : Option (Model.Message ρ (marked W₀ lab σ)) →
    Under ρ (marked W₀ lab σ) σ C.L (Option (Sent ρ (marked W₀ lab σ) σ) × Stage ρ.n σ)
  | some (.two (m, mr)) => (fun s => (s.map fun s => .two (m, s), match r, s with
      | .one e, some s => .wait e s mr | _, _ => .off)) <$> wanted j mr
  | some (.certification vw pub (b, mr)) => (fun s => (s.map fun s => .sealed vw pub (b, s), .off)) <$> wanted j mr
  | some y => pure (bare y, .live)
  | none => pure (none, .off)
def relay : (y : Move ρ (marked W₀ lab σ) σ) → Notes ρ (marked W₀ lab σ) σ →
    Under ρ (marked W₀ lab σ) σ C.L (y.Reply × Notes ρ (marked W₀ lab σ) σ)
  | .name p, s => (fun _ => ((), if s.params = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W₀.C, s.vk j = some (p.keys j)
      then { s with params := p } else s)) <$> moved (.name p)
  | .start j, s => (fun o => (o.bind bare, if o.isSome then { s with runs := s.runs ++ [(j, .live)] } else s)) <$> moved (.start j)
  | .deliver m r, s => match s.params, s.runs[m]? with
    | some p, some (j, st) => if st = .off then pure (none, s) else do
      let o ← moved (.deliver m (← hashed (markReply C S p j st r))); let y ← settle C j r o
      pure (y.1, { s with runs := s.runs.set m (j, y.2) })
    | _, _ => pure (none, s)
  | .recover j r, s => match s.params with
    | some p => do (·, s) <$> moved (.recover j (← hashed (markRec C S p r)))
    | none => pure (false, s)
  | .ack j gid, s => do (·, s) <$> (← moved (.ack j gid)).elim (pure none) (wanted j)
  | .request m y, s => (·, s) <$> moved (.request m y)
def marker : Layer (Keys ρ (marked W₀ lab σ)) (Replies ρ (marked W₀ lab σ) σ C.L) (Output ρ (marked W₀ lab σ) σ)
    (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ)) where
  σ := Notes ρ (marked W₀ lab σ) σ
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ⟨vk, none, []⟩)
  host
    | .inl z, s => .ask (.inl (.inl (.inl z))) fun r => .ret (r, s)
    | .inr y, s => relay C S y s
  last f s := (⟨·, f.ctx, f.msg, f.sig⟩) <$> s.params.elim
    (pure ⟨f.record.V, f.record.pub, fun j => ((f.record.seals j).1, bad)⟩) fun p => hashed (markRec C S p f.record)

section
variable {β : Type} [DecidableEq β] (e : VK → β)
/-- The two keys of s change places. Keys are compared by their codes e. -/
def exchange (s : VK × VK) (k : VK) : VK := if e k = e s.1 then s.2 else if e k = e s.2 then s.1 else k
/-- The exchanges of a list, from its end to its head. -/
def carry (l : List (VK × VK)) (k : VK) : VK := l.foldr (exchange e) k
/-- The same exchanges, on codes. -/
def carryCode (l : List (VK × VK)) (y : β) : β := l.foldr (fun s => Equiv.swap (e s.1) (e s.2)) y
/-- One exchange for each party with both keys: the place of its key vk so far, with its key vk'. -/
def exchanges {n : ℕ} (vk vk' : Fin n → Option VK) : List (VK × VK) :=
  (List.finRange n).foldl (fun l j => match vk j, vk' j with | some a, some b => (carry e l a, b) :: l | _, _ => l) []
/-- The exchanges, if they carry the keys vk to the keys vk'. -/
def carrying {n : ℕ} (vk vk' : Fin n → Option VK) : Option (List (VK × VK)) :=
  if ∀ j, (vk j).map (e ∘ carry e (exchanges e vk vk')) = (vk' j).map e then some (exchanges e vk vk') else none
end
/-- The seed that a key below shows in its first 32 bytes. -/
def seedOf (e : VK → Bytes) (k : VK) : Key := fun i => (e k).getD i 0
section
variable {G : Setting} {T : Signer G} (C : Whole.Coding T)
/-- The hash input of a description with a name and the strings of the keys. -/
def describe (name : Bytes) (keys : List Bytes) : Bytes := Encoding.frame "rime/keygen/description"
  [[1, C.w.suite, .ofNat 256 G.t, .ofNat 256 G.n] ++ .ofNat 256 name.length :: (C.w.attemptBytes ++ name) ++ keys.flatten]
/-- Byte 76 gives the length of the name, which follows it after the m bytes that hold the number of attempts. -/
def nameIn (m : ℕ) (y : Bytes) : Bytes := (y.drop (77 + m)).take (y.getD 76 0).val
/-- The n strings of 2,592 bytes after the name. -/
def keysIn (m n : ℕ) (y : Bytes) : List Bytes := (List.range n).map fun j => (y.drop (77 + m + (y.getD 76 0).val + 2592 * j)).take 2592
/-- In a string that has the form of a description, f goes over the strings of the keys. Other strings stay. -/
def onKeys (f : Bytes → Bytes) (y : Bytes) : Bytes :=
  let m := C.w.attemptBytes.length
  if describe C (nameIn m y) (keysIn m G.n y) = y ∧ ∀ k ∈ keysIn m G.n y, k.length = 2592
  then describe C (nameIn m y) ((keysIn m G.n y).map f) else y
/-- One call, at the string with its keys moved by f. -/
def asking (f : Bytes → Bytes) : (z : Hash) → Code C.L (Ans C.L z)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (onKeys C f y)) .ret
end
abbrev Above (ρ : Row) (W : World ρ.n) (L : ℕ) := Prog ((Hash ⊕ Model.Move ρ W) ⊕ _root_.Empty) (Two (Two (Ans L) Model.Move.Reply) Nothing)
def called {W : World ρ.n} {L : ℕ} (p : Code L α) : Above ρ W L α := p.via fun z => .ask (.inl (.inl z)) .ret
/-- It keeps the seeds and at most n exchanges of keys. -/
def rekey : Layer (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ))
    (Keys ρ (marked W₀ lab σ)) (Model.Replies (full C)) (Model.Output ρ (marked W₀ lab σ)) where
  σ := (Fin ρ.n → Option Key) × Option (List (VK × VK))
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk' := let xi := fun j => (vk' j).map (seedOf C.w.vk)
    (fun vk => (vk, xi, carrying C.w.vk vk vk')) <$> called (each ρ.n fun j => (xi j).elim (pure none) fun y => some <$> S.key y)
  host
    | .inl (.inl z), s => (·, s) <$> called (asking C (carryCode C.w.vk (s.2.getD [])) z)
    | .inl (.inr (.name p)), s => s.2.elim (.ret ((), s)) fun l =>
        .ask (.inl (.inr (.name ⟨p.name, carry C.w.vk l ∘ p.keys⟩))) fun r => .ret (r, s)
    | .inl (.inr y), s => .ask (.inl (.inr y)) fun r => .ret (r, s)
    | .inr (j, y, rnd), s => (·, s) <$> (s.1 j).elim (pure none) fun xi =>
        called ((S.sign xi y.1 y.2 rnd).via (asking C (carryCode C.w.vk (s.2.getD []))))
  last f _ := pure f
abbrev lift := (marker C S).comp (rekey C S)

section
variable {W : World ρ.n} (C : Whole.Coding (signer ρ W))
def Plain (c : Whole.Hash ⊕ Model.Move ρ W) : Prop := ∀ rho, c ≠ .inl (.a rho)
abbrev Spots := Wide.Ask.Reply (Model.Replies (bytes C true)) (ok := Plain)
def toSpots : Layer (Keys ρ W) (Model.Replies (full C)) (Model.Output ρ W) (Keys ρ W) (Spots C) (Model.Output ρ W) where
  σ := Unit
  Z := Bytes
  V _ := Wide.Stream
  ν _ := unif _
  first vk := pure (vk, ())
  host
    | .inl (.inl y), s => if h : ∃ p, spot p = y then .ask (.inl (.x h.choose)) fun r => .ret (r, s) else .ask (.inr y) fun r => .ret (r, s)
    | .inl (.inr y), s => .ask (.inl (.send (.inl (.o y)) nofun)) fun r => .ret (r, s)
    | .inr y, s => .ask (.inl (.send (.inr y) nofun)) fun r => .ret (r, s)
  last f _ := pure f
abbrev toMat := Wide.narrow (Keys ρ W) (Model.Replies (bytes C true)) (Model.Output ρ W) Plain (fun rho => .inl (.a rho)) fun _ A => A
def narrowed (A : Model.Player (full C) (Model.Output ρ W)) : Model.Player (bytes C true) (Model.Output ρ W) :=
  (toMat C).run ((toSpots C).run A)
end

def lawU (L : ℕ) : (z : Hash) → PMF (Ans L z)
  | .inl y => if ∃ p, spot p = y then (unif Wide.Full).map (·.1) else unif Wide.Stream | .inr _ => unif (B L)
abbrev Signs (L : ℕ) (σ : Type) : Hash ⊕ Rime.Signed × Key → Type := Two (Ans L) fun _ => Option σ
def forging {L : ℕ} (S : Coded L VK σ) : Game VK (Signs L σ) (Option (Rime.Signed × σ)) :=
  .on (lawU L) (do let xi ← sample (unif Key); let vk ← S.key xi; pure (vk, xi, vk, ([] : List Rime.Signed)))
    (fun | .inl z, s => (·, s) <$> call z
         | .inr (y, rnd), s => (fun o => (o, s.1, s.2.1, if o.isSome then y :: s.2.2 else s.2.2)) <$> S.sign s.1 y.1 y.2 rnd)
    fun a s => a.elim (pure false) fun y => (fun b => b && decide (y.1 ∉ s.2.2)) <$> S.verify s.2.1 y.1.1 y.1.2 y.2
def recs {G : Setting} (T : Signer G) (use : Bool) := { Whole.toRec T with last := fun f s => if use then (Whole.toRec T).last f s else pure f }
abbrev chain {W : World ρ.n} (C : Whole.Coding (signer ρ W)) (use : Bool) := (Model.down ρ W (bytes C true).Rep).comp ((toBytes C true).comp
  ((Whole.toTyped C true).comp ((recs (signer ρ W) use).comp (Shell.toEuf (signer ρ W)))))
abbrev Solving := Prog ((Hash ⊕ Rime.Signed × Key) ⊕ Ora (signer ρ (marked W₀ lab σ)) ⊕ Cell (setting ρ (marked W₀ lab σ)))
  (Two (Signs C.L σ) (Keygen.Below (signer ρ (marked W₀ lab σ))))
def asked (p : Code C.L α) : Solving C α := p.via fun z => .ask (.inl (.inl z)) .ret
def pull (z : Ora (signer ρ (marked W₀ lab σ))) : Solving C z.Ans :=
  if (∃ rho, z = .a rho) ∨ C.sort (C.code z) = z then asked C (text C z) else .ask (.inr (.inl z)) .ret
def route (use : Bool) : (c : Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (chain C use).Z) →
    Solving C (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (chain C use).V c)
  | .inl (_, y, rnd) => .ret (some ((y, rnd), none))
  | .inr (.inl e) | .inr (.inr (.inl e)) | .inr (.inr (.inr (.inr (.inl e)))) => e.elim
  | .inr (.inr (.inr (.inl _))) => .ret (0 : B C.L)
  | .inr (.inr (.inr (.inr (.inr (.inl z))))) => pull C z
  | .inr (.inr (.inr (.inr (.inr (.inr c))))) => .ask (.inr (.inr c)) .ret
def forger (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) : Layer (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L)
    (Model.Output ρ (marked W₀ lab σ)) VK (Signs C.L σ) (Option (Rime.Signed × σ)) where
  σ := (Fin ρ.n → Key) × (chain C use).σ
  Z := Ora (signer ρ (marked W₀ lab σ)) ⊕ Cell (setting ρ (marked W₀ lab σ))
  V := Keygen.Below (signer ρ (marked W₀ lab σ))
  ν := laws Ora.law Cell.law
  first vk := do
    let xi ← sample (unif (Fin ρ.n → Key))
    let vks ← asked C (each ρ.n fun j => if j = i.1 ∨ j ∈ W₀.C then pure vk else S.key (xi j))
    (fun y => (y.1, xi, y.2)) <$> ((chain C use).first fun j => vks j.1).via (route C use)
  host
    | .inl (.inl z), s => .ask (.inl (.inl z)) fun r => .ret (r, s)
    | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> ((chain C use).host (.inr y) s.2).via (route C use)
    | .inr (j, y, rnd), s => if j = i.1 then .ask (.inl (.inr (y, rnd))) fun r => .ret (r, s)
        else if j ∈ W₀.C then .ret (none, s) else (·, s) <$> asked C (S.sign (s.1 j) y.1 y.2 rnd)
  last f s := (·.bind fun y => if y.1 = i then y.2.2.2.map (y.2.1, ·) else none) <$> ((chain C use).last f s.2).via (route C use)
end Rime.Shake
