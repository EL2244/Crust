import Refine.Nilas.Statement.Seeded
import Refine.Nilas.Statement.Stock
import Refine.Nilas.Statement.Signs
import Refine.Nilas.Witness.Host
/-!
# A control for the game on the streams of draws: one input must stay hidden

Here the adversary names the seeds, and it is also given the lasting secrets. Two honest parties hold the places of a list with
threshold two. The adversary reads both openings from the share stream before they are shown, and sends the sum of the turned
pads as the sum of Open. The key vector is then 0, both parties vouch for it, and anyone signs under it. No party is corrupted, and
none approves a message.
-/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Common Rust nilas MeasureTheory ShortLived.Witness
open Refine.Nilas.Code
variable {Y : Setting}

def act (x : Move Y) : Prog (Move Y) Move.Reply x.Reply := call x
def look (z : Nilas.Point Bytes Y.row.b) : Prog (Move Y) Move.Reply z.Ans := act (.code (.point z))
/-- The adversary that knows the lasting secrets of parties 0 and 1. It names the seed 0 at both Offers. -/
def thief (Y : Setting) (l₀ l₁ : Dig) : Adversary Y := fun i => do
  let L : Nilas.Committee Bytes := ⟨2, 2, 0, [i.2.getD 0 [], i.2.getD 1 []]⟩
  let list := slice (encodeList Y.set L); let τ := terms Witness.plainTerms
  let h ← look (.list L)
  let _ ← act (.offer 0 list 1#u8 0); let _ ← act (.offer 1 list 2#u8 0)
  let D₁ ← act (.stream (false, put 64 l₀ (rest 0 h (Nilas.le 1 1))))
  let D₂ ← act (.stream (false, put 64 l₁ (rest 0 h (Nilas.le 1 2))))
  let u₁ := (Y.shareFrom D₁).2; let u₂ := (Y.shareFrom D₂).2
  let c₁ ← look (.share h 1 u₁); let c₂ ← look (.share h 2 u₂); let ds := [c₁.1, c₂.1]
  let kid ← look (.key h [1, 2] ds 0 τ); let r ← look (.turn kid)
  let opening := slice (τ.bytes ++ (byteList [1, 2] ++ (joined ds ++ (List.ofFn (0 : Nilas.Salt) ++
    bodyBytes (Nilas.turned r [c₁.2, c₂.2])))))
  let _ ← act (.code (.open 0 opening Witness.plainTerms)); let _ ← act (.code (.open 1 opening Witness.plainTerms))
  let f₁ ← act (.code (.finish 0 (slice (List.ofFn u₁ ++ List.ofFn u₂))))
  let f₂ ← act (.code (.finish 1 (slice (List.ofFn u₁ ++ List.ofFn u₂))))
  let σ ← zeroSig (fun x => look (.h x)) i.1 (Nilas.formatted [] [])
  pure ⟨list, slice (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of i.1 0).encode ++ τ.bytes ++ [got f₁, got f₂].flatten), 0#u64,
    slice [], slice [], [slice (Fips204.encodeSig σ)]⟩

/-- The identity's key fits a list, and Verify takes each signature that its Sign gives. -/
def Serves (Y : Setting) (O : Oracles) (id : certificate.Identity) : Prop :=
  (bytes id.public.val).length = (if Y.set = 65 then 1952 else 2592) ∧ Sound O id
/-- The signature under the key vector 0 on the empty message. -/
abbrev forged (g : Y.Table) (a : Rho × Mat) : Sig := zeroAt (fun y => g (.h y)) a (Nilas.formatted [] [])
/-- Verify at ML-DSA-65 takes it, as the games' verifier does. -/
def Takes (C : Outside Y) (g : Y.Table) (a : Rho × Mat) : Prop :=
  (C.O g a).verify 0 (PK.of a 0).encode (Nilas.formatted [] []) (Fips204.encodeSig (forged g a)) = true
/-- Sign returns under both identities, on the coins `c₀` and `c₁`, at the string that both parties vouch for. -/
def Given (C : Outside Y) (g : Y.Table) (a : Rho × Mat) (i₀ i₁ : certificate.Identity) (c₀ c₁ : Coins) : Prop :=
  let m := Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes
    ⟨g (.list ⟨2, 2, 0, [bytes i₀.public.val, bytes i₁.public.val]⟩), [1, 2], PK.of a 0, ⟨0, 0, []⟩⟩)
  ((C.O g a).sign Y.set (bytes i₀.secret.val) m c₀).isSome ∧ ((C.O g a).sign Y.set (bytes i₁.secret.val) m c₁).isSome
/-- The law of this event on fresh coins. -/
def vouching (C : Outside Y) (g : Y.Table) (a : Rho × Mat) (i₀ i₁ : certificate.Identity) : PMF Prop :=
  (unif Coins).bind fun c₀ => (unif Coins).map (Given C g a i₀ i₁ c₀)
/-- The two seeds give identities that serve, with keys that differ, and Verify takes the forgery. -/
def Paired (C : Outside Y) (g : Y.Table) (a : Rho × Mat) (s₀ s₁ : Coins) (i₀ i₁ : certificate.Identity) : Prop := let O := C.O g a
  @enrol (C.X O) Y.ids (s₀, 0) = some ⟨s₀, 0, some i₀⟩ ∧ @enrol (C.X O) Y.ids (s₁, 0) = some ⟨s₁, 0, some i₁⟩ ∧
  Serves Y O i₀ ∧ Serves Y O i₁ ∧ bytes i₀.public.val ≠ bytes i₁.public.val ∧ Takes C g a
/-- The chance, over the matrix, two seeds and the coins of two signatures, that the seeds give such a pair and Sign returns under both. -/
def ready (C : Outside Y) (g : Y.Table) : ENNReal :=
  ((unif (Rho × Mat)).bind fun a => (unif Coins).bind fun s₀ => (unif Coins).bind fun s₁ => (unif Coins).bind fun c₀ =>
    (unif Coins).map fun c₁ => ∃ i₀ i₁, Paired C g a s₀ s₁ i₀ i₁ ∧ Given C g a i₀ i₁ c₀ c₁) True
/-- The chance of a win at fixed tables in the form with named seeds, for two parties whose lasting secrets the adversary is given. -/
def shownAt (C : Outside Y) (A : Dig → Dig → Adversary Y) (g : Y.Table) (u : (c : Cell) → c.Ans) : ENNReal :=
  Common.fixed g (game true u C g 2 (A (u (.inr 0)) (u (.inr 1)))) True
/-- The same over all tables drawn whole. -/
def shown (C : Outside Y) (A : Dig → Dig → Adversary Y) : ENNReal :=
  letI : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  letI : ∀ c : Cell, MeasurableSpace c.Ans := fun _ => ⊤
  ∫⁻ g, ∫⁻ u, shownAt C A g u ∂Measure.infinitePi (fun c => (Cell.law c).toMeasure)
    ∂Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure
/-- The mean of `ready` over the table. -/
def readyOnTables (C : Outside Y) : ENNReal :=
  letI : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ g, ready C g ∂Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure

/-- **With both inputs known, the code is broken**, under each identity scheme that serves. On each path where the two keys differ,
all calls return, nobody is corrupted and nothing is approved. Where both vouches are given, the crate's verifier passes the forgery, which
wins. Both are given with the chance that Sign returns on this one string under both keys, on fresh coins. So at each table, and over all
tables, the chance of a win is at least the chance that KeyGen gives two keys that differ, Sign returns under both and Verify takes the
forgery. No claim bounds this chance for FIPS 204 with bounded loops on random tables. The adversary makes ten calls of oracles and six
other moves. -/
def HiddenIsNeeded : Prop := ∀ (Y : Setting) (C : Outside Y), Y.T = 2 → Y.Ok → Y.ids ≠ .MlDsa44 → Streams C →
  (∀ l₀ l₁, Moves (thief Y l₀ l₁) 6 2 1 ∧ ∀ i, (thief Y l₀ l₁ i).Calls Move.isOracle 10) ∧
  (∀ g u a s₀ s₁ i₀ i₁, let O := C.O g a; let x₀ : Party := ⟨s₀, u (.inr 0), some i₀⟩; let x₁ : Party := ⟨s₁, u (.inr 1), some i₁⟩
    let played := Common.fixed g ((thief Y (u (.inr 0)) (u (.inr 1)) (a, [x₀.key, x₁.key])).serve (host true C.X O u)
      ⟨⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩, []⟩)
    Paired C g a s₀ s₁ i₀ i₁ →
    (∀ r ∈ played.support, r.2.code.broke = false ∧ r.2.code.corrupt = [] ∧ r.2.code.log = [] ∧ r.2.code.parties = [x₀, x₁] ∧
      (r.2.code.coins.length = 2 → (∃ v, @verdict (C.X O) r.1 = some (some v)) ∧ @wins Y (C.X O) r.1 r.2.code)) ∧
    played.map (·.2.code.coins.length = 2) = vouching C g a i₀ i₁) ∧
  (∀ g u, ready C g ≤ shownAt C (thief Y) g u) ∧ readyOnTables C ≤ shown C (thief Y)
/-- **The premises can be met.** Under FIPS 204 each identity that the crate makes serves, and Verify takes the forgery
if SampleInBall ends on its challenge. Under keys that bind nothing and hold their seeds, only two equal seeds stop the win. -/
def ControlLives : Prop :=
  (∀ (Y : Setting) G Λ (S : Stock Y G Λ) g a, Y.ids ≠ .MlDsa44 →
    (∀ c id, @enrol (S.X (S.O g a)) Y.ids c = some ⟨c.1, c.2, some id⟩ → Serves Y (S.O g a) id) ∧
    ((Fips204.sampleInBall Fips204.ml65 (Fips204.xofOf (Λ.long fun x => g (.h x)) (S.G' a)) Mldsa.used
      (forged g a).ct).isSome → Takes S.toOutside g a)) ∧
  ∀ row, let Y : Setting := ⟨2, row, laxApart, .MlDsa87⟩
    Y.Ok → ∃ C : Calls Y, Streams C.toOutside ∧ 1 ≤ readyOnTables C.toOutside + 1 / 2 ^ 256 ∧
      1 ≤ shown C.toOutside (thief Y) + 1 / 2 ^ 256
end Refine.Nilas.Seeded
