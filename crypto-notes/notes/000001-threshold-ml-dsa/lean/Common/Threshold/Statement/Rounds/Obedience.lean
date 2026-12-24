import Common.Threshold.Rounds
import Common.Threshold.Statement.Machines
/-! # Corrupt parties that follow the code change nothing

The positive claim `served` is stated beside obedient cheaters, which run the code of the corrupt machines. If no call of a
machine to a resource reads who is corrupt (`Impartial`, which holds with no resource), such a machine cannot be told from an
honest one. So the coordinator hears the same and decides the same, a finding against an obedient party is as likely as a
framing, and the positive claim with nobody corrupt carries to each corrupt set that the committees bear. The claims ask
that the model's rule allows each step in the coordinator's runs, since the cheaters answer for a corrupt machine also
where the rule refuses an honest one. A control shows that they fail over a resource that serves honest callers alone.

*Limits.* The premise on the rule runs over all logs, so a model with a cap on honest work or a bar on some input does not
meet it, and the claims say nothing there. The witness of the premises only signs, so no run here tests `Orderly` on a key
that was made or moved. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The record as the coordinator saw it: the requests, the replies heard and the verdict, without the steps of parties. -/
def Record.bare (r : Record S) : Record S := { r with rounds := r.rounds.map (·.map ({ · with step := none })) }
/-- The rule for tasks reads only what the coordinator saw. -/
def Outward (next : τ.Pub → List (Record S) → Task τ) : Prop :=
  ∀ pub l l', l.map Record.bare = l'.map Record.bare → next pub l = next pub l'
variable (K : Coordinator S) (M : Model S) (name : ℕ) (next : τ.Pub → List (Record S) → Task τ) (n : ℕ)
/-- The rule of the model allows each step in a run of the coordinator. -/
def Coordinator.Free : Prop := ∀ w i run x, K.link run = name → M.allows w i run x
/-- What the coordinator saw in `n` sessions beside obedient cheaters, with the machines of `C` corrupt. -/
def seen (C : Finset τ.Id) : Prog O RO (τ.Pub × List (Record S)) :=
  (fun y => (y.2.log.pub, y.1.map Record.bare)) <$> M.play C (K.beside (obedient name next) n)
/-- **Obedient corrupt parties change nothing.** The run beside `C` and the run with nobody corrupt are one program. So they
have one distribution in each environment, also jointly with later calls. -/
def ObeyingChangesNothing : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (K : Coordinator S)
  (M : Model S) (name : ℕ) (next : τ.Pub → List (Record S) → Task τ) (n : ℕ) (C : Finset τ.Id),
  Impartial S → K.Free M name → Outward next → seen K M name next n C = seen K M name next n ∅

/-- The last session has a finding. -/
def named (_ : ℕ) : Goal S (List (Record S)) := fun l _ => pure (∃ r ∈ l.head?, r.verdict.found ≠ [])
/-- The last task is not safe, or a finding names a party that cannot serve it. -/
def Coordinator.unfit (s : ℕ) : Goal S (List (Record S))
  | [], _ => pure False
  | r :: l, g => pure (¬ r.task.Safe M g.log ∨ ∃ f ∈ r.verdict.found, ∃ c ∈ f.who, ¬ K.Able s g.log r l c)
/-- **An obedient party is named as seldom as an honest one is framed.** A finding beside obedient corrupt parties is as
likely as one with nobody corrupt, and that one is a framing unless the task is unfit. -/
def ObeyingIsNotNamed : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (K : Coordinator S)
  (M : Model S) (E : Env O RO) (name : ℕ) (next : τ.Pub → List (Record S) → Task τ) (n k : ℕ) (C : Finset τ.Id),
  Impartial S → K.Free M name → Outward next → let B := obedient name next
  K.adv B M E C n named = K.adv B M E ∅ n named ∧
    K.adv B M E ∅ n named ≤ K.adv B M E ∅ n (K.framed M k) + K.adv B M E ∅ n (K.unfit M)

/-- Where cards are distinct, each committee of each task that the rule picks reaches its threshold, and bears the cards of `C` beside the cards of no
machine. -/
def Bears (C : Finset τ.Id) : Prop := ∀ pub l c, Injective (S.card pub) → (∃ x ∈ (next pub l).old, x.1.com = c) ∨ (∃ x ∈ (next pub l).new, x.1 = c) →
  c.T ≤ #c.parties ∧ M.tolerates c {x ∈ c.parties | (∀ i, S.card pub i ≠ x) ∨ ∃ i ∈ C, S.card pub i = x}
/-- Each session for a new committee that announced a key made it, and moved only a key that was given or that an earlier
session made. -/
def Orderly (w : Log S) : List (Record S) → Prop
  | [] => True
  | r :: l => (r.task.new ≠ none → ∀ x ∈ r.verdict.key, (∃ h, r.Made w h x.2) ∧
      ∀ y ∈ r.task.old, S.given w.pub y.1 ∨ ∃ q ∈ l, ∃ D, q.Made w y.1 D) ∧ Orderly w l
/-- The last task is served, in an orderly life. -/
def Coordinator.servedInOrder (need : Need τ) (s : ℕ) : Goal S (List (Record S)) :=
  fun l g => (· ∧ Orderly g.log l) <$> K.served M need s l g
/-- **The positive claim carries to corrupt sets.** Let committees bear fewer corrupt parties than their threshold, and let
the rule pick no key to adopt. A task that is served in an orderly life with nobody corrupt is served as often beside
obedient corrupt parties that the committees bear. In a life that only prepares and signs, order is no further premise. -/
def ServedBesideCorrupt : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (K : Coordinator S)
  (M : Model S) (E : Env O RO) (name : ℕ) (next : τ.Pub → List (Record S) → Task τ) (n : ℕ) (C : Finset τ.Id) (need : Need τ),
  Impartial S → K.Free M name → Outward next → (∀ c B, M.tolerates c B → #B < c.T) → Bears M next C →
  (∀ pub l h P x, next pub l ≠ .adopt h P x) → let B := obedient name next
  K.adv B M E ∅ n (K.servedInOrder M need) ≤ K.adv B M E C n (K.served M need) ∧
  ((∀ pub l, (next pub l).new = none) → K.adv B M E ∅ n (K.served M need) ≤ K.adv B M E C n (K.served M need))

/-! ## A control: a resource that serves honest callers alone -/
namespace Vault
variable (wide : Bool)
/-- The vault opens for an honest machine. It opens for a corrupt one only if it is `wide`. -/
def vault : Resource (Fin 2) Empty fun _ => Unit where
  Shared := Unit
  Ask := Unit
  Ans _ := Bool
  init := ()
  serve bad who _ _ := pure (wide || decide (∃ i ∈ who, ¬ bad i), ())
abbrev types : Types := { Id := Fin 2, Card := Fin 2, Pub := Unit, Key := Unit, Msg := Unit, Sig := Bool, Label := Unit }
/-- The key that both parties hold. -/
def both : Holding types := ⟨(), 2, univ, ()⟩
/-- A party replies with what the vault gave it. -/
abbrev scheme : Scheme types Empty fun _ => Unit where
  In := Empty
  Out := Bool
  State := Unit
  Ask := (vault wide).Ask
  Ans := (vault wide).Ans
  setup := pure ((), fun _ => (), ())
  card _ i := i
  given _ h := h = both
  coins := .pure ()
  step _ _ _ _ _ := .ask (.inr ()) fun b => .ret ((b, []), ())
  ideal := (vault wide).serve
  verify _ _ _ s := pure (s = true)
/-- The coordinator asks both parties once, and signs if the vault opened for both. -/
abbrev coordinator : Coordinator (scheme wide) where
  Mem := Unit
  fresh := ()
  lead _ s _ _ := (fun o => ({ sig := some (decide (∀ c, o c = some true)) }, ())) <$>
    call (Act.round (S := scheme wide) fun _ => some (Nat.pair s 0, .inl (.sign ⟨both, univ, (), ()⟩)))
def model : Model (scheme wide) := .static fun c => c.T - 1
def task (_ : Unit) (_ : List (Record (scheme wide))) : Task types := .sign both univ ()
/-- The session ends with a valid signature. -/
def signs (_ : ℕ) : Goal (scheme wide) (List (Record (scheme wide))) := fun l _ => pure (∃ r ∈ l.head?, r.verdict.sig = some true)
end Vault
open Vault in
/-- **A control.** The narrow vault answers honest callers without regard to who is corrupt, and all other premises hold for
one corrupt party. Yet the session signs with chance 1 with nobody corrupt and with chance 0 beside one obedient corrupt
signer, and the coordinator does not see the same. This vault is not `Impartial`, so no task over it counts as served. -/
def VaultLoses : Prop := let K := coordinator false; let M := model false; let next := task false
  Witness.Discreet (vault false) ∧ ¬ Impartial (scheme false) ∧ Outward (S := scheme false) next ∧ Bears M next {1} ∧ ∀ name,
    K.Free M name ∧ K.adv (obedient name next) M .closed ∅ 1 (signs false) = 1 ∧
    K.adv (obedient name next) M .closed {1} 1 (signs false) = 0 ∧ seen K M name next 1 {1} ≠ seen K M name next 1 ∅ ∧
    ∀ B C n need, K.adv B M .closed C n (K.served M need) = 0
open Vault in
/-- **The premises can be met.** Over the wide vault each premise of the three claims holds for one corrupt party, and the
task is served with chance 1 with nobody corrupt and beside that party. -/
def WideVaultIsServed : Prop := let K := coordinator true; let M := model true; let next := task true
  Impartial (scheme true) ∧ Outward (S := scheme true) next ∧ (∀ c B, M.tolerates c B → #B < c.T) ∧ Bears M next {1} ∧
    (∀ pub l h P x, next pub l ≠ .adopt h P x) ∧ (∀ pub l, (next pub l).new = none) ∧ ∀ name, K.Free M name ∧
      K.adv (obedient name next) M .closed ∅ 1 (K.servedInOrder M {}) = 1 ∧
        K.adv (obedient name next) M .closed {1} 1 (K.served M {}) = 1
end Common.Threshold.Rounds
