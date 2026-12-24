import Common.Threshold.Statement.Schnorr
/-! # A snapshot that resumes inside a run: statements

A signer of two rounds draws a fresh nonce for each run, keeps it between the rounds and erases it as it answers. A snapshot
from between the rounds holds the nonce, and so does a store whose write came after the answer had left. If the run goes
on from there, the nonce meets a second challenge. On a signer that drops an open nonce at each command, `Scheme.restoring`
shows this only if `keeps` holds for the open run. With its default value a restore closes each open run until a command starts it again, so a claim under resumed snapshots, or under restarts of a
machine that keeps open runs on its disk, must name a `keeps` that holds for these runs. The second toy reads
the loss of one stored record as a restart that clears it.

Each toy also has a control against all adversaries, with the fault turned off and all else equal: under restores that close
open runs the first answers once in each run, and under restarts that find the count the second never uses a count twice.
Both answer only requests for their own key. The controls do not say that the coins or the values of `prf` differ, and
they are no proof of unforgeability. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common
variable {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F) (keys coins : PMF F)

/-- The request names the dealt key `X`, its committee and its one signer. -/
def Own (X : G) (r : Request (SchnorrTypes F G Unit)) : Prop := r.share = ⟨X, alone⟩ ∧ r.signers = {()}
/-- The log meets `P` with chance 1, against each adversary and in each model that allows no message in `barred`. -/
def Always {τ : Types} (S : Scheme τ O RO) (barred : Set S.In) (P : Log S → Prop) : Prop :=
  ∀ (M : Model S) (E : Env O RO) (C : Finset τ.Id) (α : Type) (A : Adversary S α),
    (∀ w i run, ∀ y ∈ barred, ¬ M.allows w i run (.inr y)) → M.adv E C (fun _ g => pure (P g.log)) A = 1

/-- One party with a dealt key, which a machine and its clone both hold. On a request for this key a machine draws a
nonce and shows its commitment, and each command drops an older nonce. On the commitment `D` of the other side, in the same
run, it answers the challenge on the sum of both, and erases the nonce in the same step. -/
abbrev twoRounds : Scheme (SchnorrTypes F G Unit) O RO where
  In := G
  Out := Option (G × F)
  State := F × Option (ℕ × F × ℕ)
  Coins := F
  setup := (fun k => (k • b, fun _ => (k, none), ())) <$> sample keys
  card _ _ := ()
  given X h := h = ⟨X, alone⟩
  coins := coins
  step _ run x c s := pure <| match x, s.2 with
    | .inl (.sign r), _ => if Own (s.1 • b) r then ((some (c • b, 0), []), s.1, some (run, c, r.msg)) else ((none, []), s.1, none)
    | .inl _, _ => ((none, []), s.1, none)
    | .inr D, some (run', n, m) =>
      if run = run' then ((some (n • b, n + e (n • b + D) m * s.1), [.release ()]), s.1, none) else ((none, []), s)
    | .inr _, none => ((none, []), s)
  ideal _ _ x _ := x.elim
  verify _ X m s := pure (Accepts b e X m s)
/-- The scheme under snapshots that resume with their open runs. -/
abbrev resumed : Scheme (SchnorrTypes F G Unit) O RO := (twoRounds b e keys coins).restoring id fun _ _ => true
/-- The adversary that gets an answer for the commitment 0, puts back the state before it, and gets an answer for `D`. -/
def again (D : G) : Adversary (resumed (O := O) (RO := RO) b e keys coins) (Forgery (SchnorrTypes F G Unit)) := fun x => do
  let step (y) := call (R := Move.Reply) (Move.step (S := resumed (O := O) (RO := RO) b e keys coins) false 0 y)
  let _ ← step (.inl (ask x.1 0))
  let s ← step (.inr (.inl 0))
  let _ ← step (.inr (.inr 1))
  let s' ← step (.inr (.inl D))
  let read (y : Option (Option (Option (G × F)) × List (Note (SchnorrTypes F G Unit)))) := ((y.bind (·.1)).bind id).getD 0
  pure (forge b e x.1 (((read s).2 - (read s').2) / (e ((read s).1 + 0) 0 - e ((read s).1 + D) 0)) 1)
/-- **A fresh nonce that is erased at its answer is lost to a resumed snapshot**, if the challenges on the two sums always
differ. The limits of `Statement/Schnorr` hold here too. -/
def ResumeBreaks : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b D : G) (e : G → ℕ → F)
  (keys coins : PMF F) (E : Env O RO), (∀ R, e (R + 0) 0 ≠ e (R + D) 0) →
  Breaks (Model.static (S := resumed b e keys coins) fun c => c.T - 1) E ∅ (again b e keys coins D)
/-- The scheme under restores that close each open run. It differs from `resumed` in `keeps` alone. -/
abbrev closing : Scheme (SchnorrTypes F G Unit) O RO := (twoRounds b e keys coins).restoring id
/-- An event beside the events before it, under the key `k`. A machine shows a commitment only on a request for the dealt key.
An answer is the first in its run, on the commitment that this machine showed in this run and for the message of that request. -/
def Once (k : F) (before : List (Event (closing (O := O) (RO := RO) b e keys coins))) :
    Event (closing (O := O) (RO := RO) b e keys coins) → Prop
  | .step _ _ (.inl t) (some (some σ)) _ => ∃ r, ∃ c : F, t = .sign r ∧ Own (k • b) r ∧ σ = (c • b, 0)
  | .step i run (.inr y) (some (some σ)) _ => (∀ y' σ' n, .step i run (.inr y') (some (some σ')) n ∉ before) ∧ ∃ D r, ∃ c : F,
      y = .inl D ∧ .step i run (.inl (.sign r)) (some (some (c • b, 0))) [] ∈ before ∧ σ = (c • b, c + e (c • b + D) r.msg * k)
  | _ => True
/-- **If restores close the open runs, each run gets one answer.** The game starts a run of a machine once, the nonce is the
coins of that step, and each event meets `Once`. -/
def OneAnswer : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys coins : PMF F), Always (closing (O := O) (RO := RO) b e keys coins) ∅ fun w => ∃ k : F, w.pub = k • b ∧
    ∀ y before, y :: before <:+ w.events → Once b e keys coins k before y
/-- **By default a restore closes each open run.** In each scheme the machine then refuses each message until a command
starts a run, so the adversary above gets no second answer. -/
def DefaultClosesRuns : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (f : S.State → S.State)
  (bad : τ.Id → Prop) (i : τ.Id) (run run' n : ℕ) (c c' : S.Coins) s z h p (y : S.In), ¬ bad i → (h i)[n]? = some p →
  ∃ s', ((S.restoring f).step i run (.inr (.inr (n + 1))) c s).serve ((S.restoring f).link bad i) (z, h) =
      .ret (((none, []), s'), z, h) ∧ s'.1 = f p.1 ∧ (S.restoring f).step i run' (.inr (.inl y)) c' s' = pure ((none, []), s')

/-! ## A record whose absence permits a step -/
/-- One party with a dealt key, which a machine and its clone both hold. The nonce comes from the key, the machine and a
stored count of the machine's signatures. A machine refuses a request that names another holding or other signers. -/
abbrev counting (prf : F → Bool → ℕ → F) : Scheme (SchnorrTypes F G Unit) O RO :=
  { schnorr (O := O) (RO := RO) b e keys (.pure ()) fun _ _ _ _ => 0 with
    State := F × ℕ
    setup := (fun k => (k • b, fun _ => (k, 0), ())) <$> sample keys
    step := fun i _ x _ s => pure <| match x with
      | .inl (.sign r) => if Own (s.1 • b) r then
          ((some (signWith b e s.1 (prf s.1 i s.2) r.msg), [.release ()]), s.1, s.2 + 1) else ((none, []), s)
      | _ => ((none, []), s) }
/-- The scheme under restarts that find the key and read a missing count as 0. -/
abbrev forgetting (prf : F → Bool → ℕ → F) : Scheme (SchnorrTypes F G Unit) O RO :=
  (counting b e keys prf).restoring fun s => (s.1, 0)
/-- The adversary that gets a signature, restarts the machine, and gets a signature in a new run. -/
def restart (prf : F → Bool → ℕ → F) : Adversary (forgetting (O := O) (RO := RO) b e keys prf) (Forgery (SchnorrTypes F G Unit)) := fun x => do
  let step (run : ℕ) (y) := call (R := Move.Reply) (Move.step (S := forgetting (O := O) (RO := RO) b e keys prf) false run y)
  let s ← step 0 (.inl (ask x.1 0))
  let _ ← step 0 (.inr (.inr 0))
  let s' ← step 2 (.inl (ask x.1 1))
  let read (y : Option (Option (Option (G × F)) × List (Note (SchnorrTypes F G Unit)))) := ((y.bind (·.1)).bind id).getD 0
  pure (forge b e x.1 (extract e (read s) (read s')) 2)
/-- **A lost count that reads as fresh loses the key**, with no older state put back, if the challenges on the messages 0 and
1 always differ. The limits of `Statement/Schnorr` hold here too. -/
def LostCountBreaks : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys : PMF F) (prf : F → Bool → ℕ → F) (E : Env O RO), (∀ R, e R 0 ≠ e R 1) →
  Breaks (Model.static (S := forgetting b e keys prf) fun c => c.T - 1) E ∅ (restart b e keys prf)
/-- The scheme under restarts that find the key and the count. It differs from `forgetting` in what a restart finds. -/
abbrev recalling (prf : F → Bool → ℕ → F) : Scheme (SchnorrTypes F G Unit) O RO := (counting b e keys prf).restoring id
/-- The number of signatures that machine `i` gave in these events. -/
def signed {prf : F → Bool → ℕ → F} (i : Bool) (l : List (Event (recalling (O := O) (RO := RO) b e keys prf))) : ℕ :=
  l.countP fun | .step j _ _ (some (some _)) _ => j = i | _ => false
/-- An event beside the events before it, under the key `k`. A signature answers a request for the dealt key, and its nonce is the
value of `prf` at the machine and at the number of signatures that this machine gave before. -/
def Counted (prf : F → Bool → ℕ → F) (k : F) (before : List (Event (recalling (O := O) (RO := RO) b e keys prf))) :
    Event (recalling (O := O) (RO := RO) b e keys prf) → Prop
  | .step i _ x (some (some σ)) _ => ∃ r, x = .inl (.sign r) ∧ Own (k • b) r ∧
      σ = signWith b e k (prf k i (signed b e keys i before)) r.msg
  | _ => True
/-- **If restarts find the count and no older state is put back, no input of `prf` is used twice**, since each event meets `Counted`. -/
def CountNeverRepeats : Prop := ∀ {F G O : Type} [Field F] [AddCommGroup G] [Module F G] {RO : O → Type} (b : G) (e : G → ℕ → F)
  (keys : PMF F) (prf : F → Bool → ℕ → F), Always (recalling (O := O) (RO := RO) b e keys prf) {y | ∃ n, y = .inr (n + 1)}
    fun w => ∃ k : F, w.pub = k • b ∧ ∀ y before, y :: before <:+ w.events → Counted b e keys prf k before y
end Common.Threshold.Witness
