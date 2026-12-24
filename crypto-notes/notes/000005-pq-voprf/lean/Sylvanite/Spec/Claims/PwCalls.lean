import Sylvanite.Spec.Code.Pw.Verified
import Sylvanite.Gen.Pw.Harden
/-! The calls of code/pw under the claim `correct`. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

/-- The entry points of hardening and the quota, each with what it assumes of its arguments, its party, how its result is
read, and what holds of the result. -/
inductive HardenCall : {α : Type} → Hon K St SK α → Job η α → Prop
  | serve {C T : Type} {IC : gate.Cache C} {IT : quota.Table T} (S : TableSpec IT) keys c rates (tenant msg : Str) now t
      {seen} : CacheSpec IC c seen → msg.length < 2 ^ 23 →
      (∀ g, tag "harden" (sV tenant) ((sV msg).take 32) = .ok g → S.serves (hashV 16 "quota" [g])) →
      HardenCall (Harden.serve H.shape (keysV keys.val) seen (ratesV rates) (sV tenant) (sV msg) now.val (S.full t) (S.view t)).run
        (.does (harden.serve I IC IT · keys c rates tenant msg now t) (fun o => (o.1.map bV, entriesV o.2.1.val, S.view o.2.2))
          fun o => ∀ v ∈ o.1, v.length < 2 ^ 21)
  | enrol {w v} (account pw : Str) (keep : Option Buf) : WebIs w v → Small account.val → Small pw.val →
      (∀ s ∈ keep, s.length = 32) → HardenCall (Harden.enrol H.shape v (sV account) (sV pw) (keep.map bV)).run
        (.does (harden.enrol I · w account pw keep) (Prod.map bV (Prod.map waitingV bV))
          fun o => WaitingWf o.2.1 ∧ o.2.2.length = 32 ∧ o.1.length < 2 ^ 23)
  | rekey {w v} o : WebIs w v → OpenedWf o → HardenCall (Harden.rekey H.shape v (openedV o)).run
      (.does (harden.rekey I · w o) (Prod.map bV (Prod.map waitingV bV)) fun o => WaitingWf o.2.1 ∧ o.2.2.length = 32 ∧ o.1.length < 2 ^ 23)
  | verify {w v} (account pw : Str) (record : Option Str) : WebIs w v → Small account.val → Small pw.val →
      HardenCall (Harden.verify H.shape v (sV account) (sV pw) (record.map sV)).run
        (.does (harden.verify I · w account pw record) (Prod.map bV (Prod.map waitingV id))
          fun o => WaitingWf o.2.1 ∧ o.1.length < 2 ^ 23)
  | enrolled p (secret resp : Str) : WaitingWf p → Small secret.val →
      HardenCall (Harden.enrolled (waitingV p) (sV secret) (sV resp)).run 
        (.does (harden.enrolled I · p secret resp) bV (·.length ≤ num(333 + digestBytes) + secret.length))
  | verified p stale (resp : Str) : WaitingWf p → HardenCall (Harden.verified (waitingV p) stale (sV resp)).run
      (.does (harden.verified I · p stale resp) openedV OpenedWf)
  | costs (a b c : U32) : HardenCall (Pw.check .malformed (⟨a.val, b.val, c.val⟩ : Stretch).ok).run
      (.gives (stretch.Stretch.new a b c) (fun _ => ()) (· = ⟨a, b, c⟩))
  | spend {T : Type} {IT : quota.Table T} (S : TableSpec IT) t r (nm : Str) now n c : Small nm.val →
      S.serves (hashV 16 "quota" [sV nm]) →
      HardenCall (spend (ratesV r) (sV nm) now.val (S.full t) n.val c (S.view t) >>= fun q =>
          pure (if c then q else S.view t)).run
        ⟨_, fun h => do let o ← quota.spend IT t r nm now n c; .ok (o, h),
          fun o => resV (fun _ => S.view o.2) o.1, fun _ => True⟩

end Sylvanite.Impl.Pw
