import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreBare
import Refine.MoulinMajorityFull.Proof.JoinLinkedWire
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Refine.MoulinMajorityFull.Cored (Asks All asks_mapM)
variable {G : Setup} {α : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem leaves_all {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : All P p := by
  induction p with
  | ret a => exact .ret h
  | ask q k ih => exact .ask fun y => ih y (h y)
  | draw p k ih => exact .draw fun y => ih y (h y)

def NotOnline (x : StepCall G) : Prop := ∀ c ts msg, x ≠ .move (.online (.sign c ts msg))
theorem bareP_notOnline {x : StepCall G} (h : NotOnline x) (z : GameState G) (y : x.Reply) (τ : Tag G) : ¬ BareP z x y τ := by
  cases x with
  | move m => cases m with
    | online a => cases a with
      | sign c ts msg => exact absurd rfl (h c ts msg)
      | _ => exact id
    | _ => exact id
  | _ => exact id
theorem bareQ_notOnline {x : StepCall G} (h : NotOnline x) (z : GameState G) (y) : ¬ BareQ z x y := by
  cases x with
  | move m => cases m with
    | online a => cases a with
      | sign c ts msg => exact absurd rfl (h c ts msg)
      | _ => exact id
    | _ => exact id
  | _ => exact id

theorem bare_at (x : StepCall G) (hx : x.Clean) (z : GameState G) (f : Feed) (hc : WaitsClean z.2) :
    WaitsClean (coreAt X ch x z f).2.1.2 ∧
      OpenNew z.2 (coreAt X ch x z f).2.1.2 (BareP z x (coreAt X ch x z f).1) (BareQ z x) :=
  (leaves_all (bare_open x hx z hc)).run ch (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f

def VClean : Vault G → Prop | .step _ r _ => r.request.1 = [] | .sign .. => False | _ => True
def CleanAsk : StepCall G ⊕ SecretCall G → Prop | .inl x => x.Clean ∧ NotOnline x | .inr _ => True

theorem vault_clean_asks (v : Vault G) (hv : VClean v) : Asks CleanAsk (v.answer false) := by
  have sec (x : SecretCall G) : Asks CleanAsk (safely x) := .ask trivial fun _ => .ret
  have arc (l : Link G) (o i j) : Asks CleanAsk (l.streamsFor o i j) := by
    refine (asks_mapM (fun u => Cored.Asks.seq (Cored.Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;>
      first | exact sec _ | exact .ret
  cases v
  case step l r p =>
    simp only [Vault.answer]
    rcases e : l.runBelow with e' | e'
    · refine (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _).bind fun _ => ?_
      split_ifs <;> refine Cored.Asks.bind (by first | exact .ret | exact asks_mapM (fun _ => by apply sec) _) fun _ =>
        Cored.Asks.bind (by first | exact .ret | exact sec _) fun _ => Asks.ask (by exact ⟨hv, nofun⟩) fun _ => .ret
    · exact .ask ⟨hv, nofun⟩ fun _ => .ret
  case abort l =>
    simp only [Vault.answer]
    split
    · refine Cored.Asks.bind (.ask ⟨trivial, nofun⟩ fun _ => .ret) fun y => ?_
      split
      exacts [(((asks_mapM (fun _ => by apply sec) _).map _).map _).seq ((asks_mapM (fun _ => by apply sec) _).map _), .ret]
    · exact .ret
  case audit l b => exact (asks_mapM (fun _ => by apply sec) _).map _
  case sec => exact sec _
  case sign => exact hv.elim
  all_goals exact .ask ⟨trivial, nofun⟩ fun _ => .ret

theorem vault_open (v : Vault G) (hv : VClean v) (b : Cored.Under G) (f : Feed) (hc : WaitsClean b.1.2) :
    WaitsClean (vaultAt k X ch v b f).2.1.1.2 ∧ OpenNew b.1.2 (vaultAt k X ch v b f).2.1.1.2 (fun _ => False) (fun _ => False) := by
  refine (vault_clean_asks v hv).keeps (I := fun b' : Cored.Under G =>
    WaitsClean b'.1.2 ∧ OpenNew b.1.2 b'.1.2 (fun _ => False) (fun _ => False)) ?_ b f ⟨hc, OpenNew.refl _ _ _⟩
  rintro (x | x) s f a ⟨i, m⟩
  · have u := bare_at X ch x a.1 s.1 f i
    exact ⟨u.1, m.trans (u.2.mono (fun τ h => bareP_notOnline a.2 _ _ τ h) fun y h => bareQ_notOnline a.2 _ y h)⟩
  · exact ⟨i, m⟩

theorem vault_online (c : ℕ) (ts : List ℕ) (msg : Bytes) (b : Cored.Under G) (f : Feed) (hc : WaitsClean b.1.2) :
    WaitsClean (vaultAt k X ch (.sign c ts msg) b f).2.1.1.2 ∧ OpenNew b.1.2 (vaultAt k X ch (.sign c ts msg) b f).2.1.1.2
      (BareP b.1 (.move (.online (.sign c ts msg))) (vaultAt k X ch (.sign c ts msg) b f).1)
      (BareQ b.1 (.move (.online (.sign c ts msg)))) :=
  bare_at X ch (.move (.online (.sign c ts msg))) trivial b.1 f hc
end Refine.MoulinMajorityFull
