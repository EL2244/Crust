import Rime.Reasons.Model.ShakeGame
import Rime.Reasons.Statement.Claims
/-! # Rime with the identity scheme as code and reasons: the reductions

Between the game with reasons and the forgery game with marks stands the game with the tell shows. There a refused
reply 3 or 4 and a refused Recover show the secret values that the inner game shows. Replies 1 and 2 show nothing, and
neither does reply 4 if only the identity signer gave up. The layers under Shown are those of Rime.Proof.Shake.Down,
which now pass these values up from the game with the tell secrets. explain makes an adversary of the game with shows
from an adversary of the game with reasons. It keeps the public values that reasons read and computes each reason from
them and the values shown, by calls of the two functions. forget drops the second part of each reply. -/
open Rime.Model Rime.Reasons Rime.Shake.Reasons
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α VK : Type}

namespace Shown
section
variable {W : World ρ.n} (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ)
/-- What a failed reply shows. Reply 3 shows the values of Run.spill. Reply 4 shows them if a check failed, and nothing if
all checks passed, so that the identity signer alone gave up. Replies 1 and 2 show nothing. -/
def shownByRun (p : Description (setting ρ W)) (seed : Key) (j : Party (setting ρ W)) : Run ρ W σ → Reply ρ W σ → Y (signer ρ W) ShownValues
  | .other a, .three e l => do pure (shownBy (← attempt (a.spill j (.three e l))))
  | .other (.four run rs vw₂ vw₃ rho sid e₃ ps got mine), .four e => do
    test (← attempt (toCert x p seed j run rs vw₂ vw₃ rho sid e₃ ps got mine e)).isNone
    pure (shownBy (← attempt ((Run.four run rs vw₂ vw₃ rho sid e₃ ps got mine).spill j (.four e))))
  | _, _ => failure
/-- What a refused move shows. Only a reply to a run and Recover show values. -/
def shownAt : Move ρ W σ → State ρ W σ → Step C ShownValues
  | .deliver m r, s => up C do
    let p ← need s.base.description; let (j, _) ← need s.base.runs[m]?; shownByRun x p (s.base.seed j) j (← need (s.live m)) r
  | .recover j r, s => do
    let p ← up C (need s.base.description); up C (test (j ∉ W.C)); pure ⟨[], 0, [], ← Reasons.unboxed C S p j (s.base.seed j) r⟩
  | _, _ => failure
/-- The tell that shows these values. -/
def shows : Reasons.Tell ρ W σ C.L ShownValues := ⟨.none, fun y s => (·.getD .none) <$> (shownAt x C S y s).run⟩
/-- The answers in the game that shows secrets. -/
abbrev Replies (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) := Reasons.Replies ρ W σ L ShownValues
/-- An adversary of the game that shows secrets. -/
abbrev Player (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) := Reasons.Player ρ W σ L ShownValues (Output ρ W σ)
/-- How the game that shows secrets answers a call. -/
abbrev host := Reasons.host x C S (shows x C S)
/-- The game that shows secrets. -/
abbrev game := Reasons.game x C S (shows x C S)
end
end Shown

variable {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ)
namespace Shown
/-- The answers below marker: streams of the two functions, replies of the game with marks with the values shown, and real
signatures on request. -/
abbrev Mid (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) : (Hash ⊕ Model.Move ρ W) ⊕ Want ρ.n → Type :=
  Two (Two (Ans L) (Rime.Reasons.Told ShownValues)) fun _ => Option σ
/-- Programs on these calls, with no private oracle. -/
abbrev Under (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) :=
  Prog (((Hash ⊕ Model.Move ρ W) ⊕ Want ρ.n) ⊕ _root_.Empty) (Two (Mid ρ W σ L) Nothing)
end Shown
section
variable {W : World ρ.n} {L : ℕ}
namespace Shown
/-- Code, run by calls of the two functions below marker. -/
def hashed (p : Code L α) : Under ρ W σ L α := p.via fun z => .ask (.inl (.inl (.inl z))) .ret
/-- A move, sent to the game with marks. -/
def moved (y : Model.Move ρ W) : Under ρ W σ L (Rime.Reasons.Told ShownValues y) := .ask (.inl (.inl (.inr y))) .ret
/-- A request for the real signature of party j for which the mark mr stands. -/
def wanted (j : Fin ρ.n) (mr : Mark σ) : Under ρ W σ L (Option σ) := .ask (.inl (.inr (j, mr.1))) .ret
end Shown
end
namespace Shown
/-- The message of a run, with the real signature in place of the mark, and the next stage of the run. The run ends if the
signer gives up. -/
def settle (j : Fin ρ.n) (r : Reply ρ (marked W₀ lab σ) σ) : Option (Model.Message ρ (marked W₀ lab σ)) →
    Under ρ (marked W₀ lab σ) σ C.L (Option (Sent ρ (marked W₀ lab σ) σ) × Stage ρ.n σ)
  | some (.two (m, mr)) => (fun s => (s.map fun s => .two (m, s), match r, s with
      | .one e, some s => .wait e s mr | _, _ => .off)) <$> wanted j mr
  | some (.certification vw pub (b, mr)) => (fun s => (s.map fun s => .sealed vw pub (b, s), .off)) <$> wanted j mr
  | some y => pure (bare y, .live)
  | none => pure (none, .off)
/-- What a delivery shows of the values that the game below shows: those of replies 3 and 4 alone. -/
def passing : Reply ρ (marked W₀ lab σ) σ → ShownValues → ShownValues | .three .., d | .four _, d => d | _, _ => .none
/-- How marker answers a move. It turns the signatures in a reply or in recovery data into marks, asks for the real
signature of each mark that it gets, and passes up the values shown at replies 3 and 4 and at Recover. -/
def relay : (y : Move ρ (marked W₀ lab σ) σ) → Notes ρ (marked W₀ lab σ) σ →
    Under ρ (marked W₀ lab σ) σ C.L (Reasons.Told ShownValues y × Notes ρ (marked W₀ lab σ) σ)
  | .name p, s => (fun _ => (((), .none), if s.params = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W₀.C, s.vk j = some (p.keys j)
      then { s with params := p } else s)) <$> moved (.name p)
  | .start j, s => (fun o => ((o.1.bind bare, .none), if o.1.isSome then { s with runs := s.runs ++ [(j, .live)] } else s)) <$>
      moved (.start j)
  | .deliver m r, s => match s.params, s.runs[m]? with
    | some p, some (j, st) => if st = .off then pure ((none, .none), s) else do
      let o ← moved (.deliver m (← hashed (markReply C S p j st r))); let y ← settle C j r o.1
      pure ((y.1, passing r o.2), { s with runs := s.runs.set m (j, y.2) })
    | _, _ => pure ((none, .none), s)
  | .recover j r, s => match s.params with
    | some p => do (·, s) <$> moved (.recover j (← hashed (markRec C S p r)))
    | none => pure ((false, .none), s)
  | .ack j gid, s => do (fun r => ((r, .none), s)) <$> (← moved (.ack j gid)).1.elim (pure none) (wanted j)
  | .request m y, s => (fun o => ((o.1, .none), s)) <$> moved (.request m y)
/-- The layer from real signatures to marks. It runs Verify on the signatures in recovery data and in a reply 2 that a run
waits for, and hands in a mark that passes if Verify passed. A changed signature in the party's own entry gets a mark
that fails, and so does each signature of a reply 2 that the run does not wait for. It keeps the keys, the description
and the stage of each run. -/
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
/-- Programs on the two functions and the moves of the game with marks, with no private oracle. -/
abbrev Above (ρ : Row) (W : World ρ.n) (L : ℕ) := Prog ((Hash ⊕ Model.Move ρ W) ⊕ _root_.Empty) (Two (Two (Ans L) (Rime.Reasons.Told ShownValues)) Nothing)
/-- Code, run by calls of the two functions below rekey. -/
def called {W : World ρ.n} {L : ℕ} (p : Code L α) : Above ρ W L α := p.via fun z => .ask (.inl (.inl z)) .ret
/-- The layer that answers the requests for real signatures. It reads the seeds of the identity keys, not the parties'
seeds, from the keys below and makes the real keys. It carries them to the keys below by at most one exchange for each
party, in the named description and in the strings that have the form of a description. -/
def rekey : Layer (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ))
    (Keys ρ (marked W₀ lab σ)) (Rime.Reasons.Replies (full C) ShownValues) (Model.Output ρ (marked W₀ lab σ)) where
  σ := (Fin ρ.n → Option Key) × Option (List (VK × VK))
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk' := let xi := fun j => (vk' j).map (seedOf C.w.vk)
    (fun vk => (vk, xi, carrying C.w.vk vk vk')) <$> called (each ρ.n fun j => (xi j).elim (pure none) fun y => some <$> S.key y)
  host
    | .inl (.inl z), s => (·, s) <$> called (asking C (carryCode C.w.vk (s.2.getD [])) z)
    | .inl (.inr (.name p)), s => s.2.elim (.ret (((), .none), s)) fun l =>
        .ask (.inl (.inr (.name ⟨p.name, carry C.w.vk l ∘ p.keys⟩))) fun r => .ret (r, s)
    | .inl (.inr y), s => .ask (.inl (.inr y)) fun r => .ret (r, s)
    | .inr (j, y, rnd), s => (·, s) <$> (s.1 j).elim (pure none) fun xi =>
        called ((S.sign xi y.1 y.2 rnd).via (asking C (carryCode C.w.vk (s.2.getD []))))
  last f _ := pure f
/-- Both layers. They make an adversary of the game with marks and the tell secrets, on whole streams of both hashes. -/
abbrev lift := (marker C S).comp (rekey C S)
end Shown
section
variable {W : World ρ.n} (C : Whole.Coding (signer ρ W))
namespace Shown
/-- The layer toSpots of Rime.Reasons.Statement.Claims, for the tell secrets. -/
abbrev toSpots := Reasons.toSpots C ShownValues
/-- The layer toMat of Rime.Reasons.Statement.Claims, for the tell secrets. -/
abbrev toMat := Reasons.toMat C ShownValues
/-- The adversary on whole streams of both hashes, as one on the face bytes with whole streams. -/
abbrev narrowed (A : Rime.Reasons.Player (full C) ShownValues (Model.Output ρ W)) : Rime.Reasons.Player (bytes C true) ShownValues (Model.Output ρ W) :=
  Reasons.narrowed A
end Shown
end
namespace Shown
/-- The layers from the face bytes with whole streams to the forger of identity keys in the inner game. If use holds, the
forger serves the terms on prefixes, and hands in the first accepted recovery data whose ρ is the first 32 bytes of a
padded prefix, if there are any (toRec). -/
abbrev chain {W : World ρ.n} (C : Whole.Coding (signer ρ W)) (use : Bool) := (Reasons.down ρ W (bytes C true).Rep).comp ((toBytes C true).comp
  ((Whole.toTyped C true).comp ((recs (signer ρ W) use).comp (Shell.toEuf (signer ρ W)))))
/-- How the forger answers the calls of chain. It signs marks itself, gives zeros for the bytes past those of a point,
reads a point from the game's functions or from a private table (pull), and reads its cells from private tables. -/
def route (use : Bool) : (c : Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (chain C use).Z) →
    Solving C (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (chain C use).V c)
  | .inl (_, y, rnd) => .ret (some ((y, rnd), none))
  | .inr (.inl e) | .inr (.inr (.inl e)) | .inr (.inr (.inr (.inr (.inl e)))) => e.elim
  | .inr (.inr (.inr (.inl _))) => .ret (0 : B C.L)
  | .inr (.inr (.inr (.inr (.inr (.inl z))))) => pull C z
  | .inr (.inr (.inr (.inr (.inr (.inr c))))) => .ask (.inr (.inr c)) .ret
/-- The forger of key i in the game forging. Key i is the game's, and the layer makes the other keys. It runs chain on the
real keys and signs marks itself. -/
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
end Shown

namespace Reasons
open Rime.Reasons (Why attempt process)
variable {W : World ρ.n} {D : Type}
/-- The public values that reasons read of a run after the reply r, to which it answered m, with zeros for all else. -/
def after (p : Description (setting ρ W)) : Run ρ W σ → (r : Reply ρ W σ) → (m : Sent ρ W σ) → Y (signer ρ W) (Run ρ W σ)
  | .other (.one ..), .one e, .two m => do pure (.two 0 0 (← view (← H (.description p)) 1 fun j => .one (e j)) e m)
  | .two _ _ vw₁ e₁ _, .two e, .three m _ => do
    let vw₂ ← view vw₁ 2 fun j => .two (e j).1; let x ← H (.rho vw₁ fun j => (e j).1.coin)
    pure (.other (.three 0 0 vw₁ vw₂ e₁ x.1 x.2 0 m))
  | .other (.three _ _ _ vw₂ _ rho sid ..), .three e _, .four op => pure (.other (.four 0 0 vw₂ 0 rho sid e 0 (fun _ => []) op))
  | _, _, _ => failure
/-- The state that explain keeps, after a move with the reply r. If track fails, this state stays as it is. -/
def track : (y : Move ρ W σ) → (r : y.Reply) → State ρ W σ → Y (signer ρ W) (State ρ W σ)
  | .name p, r, s => (⟨·, s.live⟩) <$> Rime.Reasons.track (.name p) r s.base
  | .start j, r, s => do
    test (s.base.description.isSome ∧ j ∉ W.C)
    pure ⟨{ s.base with runs := s.base.runs ++ [(j, none)] },
      update s.live s.base.runs.length (r.bind fun | .one e => some (.other (.one 0 0 e)) | _ => none)⟩
  | .deliver m y, r, s => do
    let p ← need s.base.description; test s.base.runs[m]?.isSome; let a ← need (s.live m)
    pure ⟨s.base, update s.live m (← attempt (need r >>= after p a y))⟩
  | .recover j y, b, s => do
    let p ← need s.base.description; test b
    pure ⟨{ s.base with processes := s.base.processes ++ [process (← named p y.V y.pub) j] }, s.live⟩
  | .ack .., _, _ => failure
  | .request m y, r, s => (⟨·, s.live⟩) <$> Rime.Reasons.track (.request m y) r s.base
/-- The move brings reply 4 to a run that waits for it. -/
def Certifying : Move ρ W σ → State ρ W σ → Prop
  | .deliver m (.four _), s => (s.live m matches some (.other (.four ..))) = true
  | _, _ => False
section
variable (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ)
/-- The reason of a refused move, from the values d that the game shows. If reply 4 shows nothing, the identity signer
gave up, which names nobody. -/
def whyFrom (d : ShownValues) (y : Move ρ W σ) (s : State ρ W σ) : Step C Why :=
  if Certifying y s ∧ d.keys = [] then pure .nobody
  else whyWith C S (keysFrom d) (fun _ _ _ => up C do test (d.box ≠ []); pure d.box) y s
/-- Code, run by calls of the adversary's two functions. -/
def here {L : ℕ} (p : Code L α) : Prog (Hash ⊕ Move ρ W σ) (Replies ρ W σ L D) α := p.via fun z => call (Sum.inl z)
/-- A call passes on. A move passes on too, and its reason and the next state follow from the reply. -/
def explains : (y : Hash ⊕ Move ρ W σ) → State ρ W σ →
    Prog (Hash ⊕ Move ρ W σ) (Replies ρ W σ C.L ShownValues) (Replies ρ W σ C.L (Option Why) y × State ρ W σ)
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr y, s => do
    let r : Told ShownValues y ← call (Sum.inr y)
    let w ← (if refuses y r.1 then here (whyFrom C S r.2 y s).run else pure none)
    (fun s' => ((r.1, w), s'.getD s)) <$> here (up C (track y r.1 s)).run
/-- The state before the first move. -/
def opened (vk : Keys ρ W) : State ρ W σ := ⟨Rime.Reasons.opened vk, fun _ => none⟩
/-- The adversary of the game that shows secrets. -/
def explain (A : Player ρ W σ C.L (Option Why) α) : Player ρ W σ C.L ShownValues α := fun vk =>
  Prod.fst <$> (A vk).serve (explains C S) (opened vk)
end
/-- An adversary of Rime.Proof.Shake.Game, as an adversary of the game with a second part. It reads the first part of each
reply alone. -/
def forget (D : Type) {L : ℕ} (A : Keys ρ W → Prog (Hash ⊕ Move ρ W σ) (Shake.Replies ρ W σ L) α) : Player ρ W σ L D α :=
  fun vk => (A vk).via fun
    | .inl o => call (Sum.inl o)
    | .inr y => Prod.fst <$> call (Sum.inr y)
end Reasons
end Rime.Shake
