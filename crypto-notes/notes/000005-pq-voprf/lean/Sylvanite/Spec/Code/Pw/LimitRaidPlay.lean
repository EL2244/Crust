import Sylvanite.Spec.Code.Pw.LimitPlay
import Sylvanite.Spec.Code.Pw.RaidPlay
import Sylvanite.Spec.Passwords.LimitRaid
import Sylvanite.Gen.Pw.Limit
/-!
The game of RaidPlay and the game `rogue` of HardenPlay, with the second steps of code/pw/src/limit.rs, which are the
ones that the library uses. Each such call names one of `u` ledgers and the time.
-/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.LimitPlay
open Sylvanite.Pw Sylvanite.Pw.Harden Sylvanite.Pw.Raid HardenPlay

variable [sylvanite_core.Hasher] {η K St SK T : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)
  (J : limit.Ledger T)

def enrolled (l : limit.Limit T) (p : harden.Waiting St) (secret : Buf) (resp : Bytes) :
    Run η ((Err × harden.Waiting St ⊕ Except Err Bytes) × T) :=
  Prod.map (Sum.map id (Except.map bV)) id <$> Run.guard fun h => limit.enrolled I J h l p secret.deref (str resp)
def verified (l : limit.Limit T) (p : harden.Waiting St) (stale : Bool) (resp : Bytes) :
    Run η ((Err × harden.Waiting St ⊕ Except Err harden.Opened) × T) :=
  Run.guard fun h => limit.verified I J h l p stale (str resp)

variable (rate : quota.Rate) (zero : T) (u t₀ t₁ : ℕ)

section
variable [Pw.Raid.Channel]
open RaidPlay

/-- The second step of call `i` from `s`. After a refusal the call stays open with the session that came back. -/
def finish (l : limit.Limit T) (s : RaidPlay.Site K St SK) (i : ℕ) (j : RaidPlay.Job St) (resp : Bytes) (rogue : Bool) :
    Run η ((Except Err Unit × RaidPlay.Site K St SK) × T) :=
  let back := Sum.elim fun (e, p) => (.error e, { s with jobs := s.jobs.set i (some { j with p }) })
  let back' := Sum.elim fun (e, p) => (.error e, { s with jobs := s.jobs.set i (some { j with p }) })
  let s := s.close i
  match j.kind with
  | .set secret => Prod.map (back fun r => (r.map fun _ => (), { s with
      book.made := s.book.made ++ r.toOption.toList.map
        (⟨j.tenant, bV j.p.account, bV j.p.record.kref, bV j.p.tag, ·, secret, rogue⟩)
      book.failed := s.book.failed || (!rogue && !r.isOk) })) id <$> enrolled I J l j.p (buf secret) resp
  | .named record stale => Prod.map (back' fun r => (r.map fun _ => (), { s with
      opened := s.opened ++ r.toOption.toList
      book.lost := s.book.lost || (rogue && record.isSome)
      book.forged := s.book.forged ||
        (r.isOk && !record.any fun x => (j.tenant, bV j.p.account, x) ∈ s.book.stolen) })) id <$>
      verified I J l j.p stale resp
  | .own i hid stale => Prod.map (back' fun r => (r.map fun _ => (), { s with
      opened := s.opened ++ r.toOption.toList
      book.tried := s.book.tried + Raid.Site.tries hid r
      book.failed := s.book.failed || (hid && !rogue && s.book.made[i]?.any fun m =>
        !m.rogue && r.toOption.map (bV ·.secret) ≠ some m.secret) })) id <$> verified I J l j.p stale resp

noncomputable def step (rates : Array quota.Rate 2#usize) (b : Bool) : ∀ q : Timed Op u t₀ t₁,
    RaidPlay.Site K St SK × (Fin u → T) → PMF (Run η (q.1.Ans × RaidPlay.Site K St SK × (Fin u → T)))
  | (.deliver j n, l, now), (s, L) => .pure <| s.jobs[j]?.join.elim (pure (.error .malformed, s, L)) fun job => do
    let (r, s) ← s.send I rates job.tenant job.msg n
    match r with
    | .error e => pure (.error e, s, L)
    | .ok resp =>
      (fun o => (.ok (resp, o.1.1), o.1.2, Function.update L l o.2)) <$> finish I J ⟨L l, rate, u64 now⟩ s j job resp false
  | (.reply j resp, l, now), (s, L) => .pure <| s.jobs[j]?.join.elim (pure (.error .malformed, s, L)) fun job => do
    let shape ← fun h => Run.val (I.shape h job.p.record.kref.deref) h
    if s.book.holds (bV job.p.record.kref) ∨ shape.any (Channel.isOpen && ·.verifiable) then
      (fun o => (o.1.1, { o.1.2 with book.failed := s.book.failed }, Function.update L l o.2)) <$>
        finish I J ⟨L l, rate, u64 now⟩ s j job resp (s.book.holds (bV job.p.record.kref) &&
          !(shape.any (Channel.isOpen && ·.verifiable) && bV job.p.record.kref ∈ s.book.secrets.map Prod.fst))
    else pure (.error .malformed, s, L)
  | (q, _), (s, L) => (RaidPlay.Site.step I ans rates b q s).map (Functor.map fun o => (o.1, o.2, L))

/-- The ledgers start as `zero`. With `drift`, a call that `drifts` has failed, as in `failing`. -/
noncomputable def raid {α} (rates : Array quota.Rate 2#usize) (b drift : Bool) (judge : α → Raid.Site K St SK → Bool) :
    CodeGame η (Timed Op u t₀ t₁) (·.1.Ans) α :=
  let g := RaidPlay.raid I ans rates b judge
  { σ := RaidPlay.Site K St SK × (Fin u → T)
    init := pure ({}, fun _ => zero)
    step := fun q s => (step I ans J rate u t₀ t₁ rates b q s).map (Functor.map fun o =>
      (o.1, { o.2.1 with book.failed := o.2.1.book.failed || (drift && o.2.1.view.drifts false q.1 s.1.view) }, o.2.2))
    tick := fun n s => (g.tick n s.1, s.2)
    judge := fun a s => g.judge a s.1
    small := fun q => g.small q.1 ∧ q.2.2.1 < 2 ^ 64
    refuse := fun q => g.refuse q.1 }
end

def shopStep : ∀ q : Timed Rogue u t₀ t₁, HardenPlay.Shop K St × (Fin u → T) →
    Run η (q.1.Ans × HardenPlay.Shop K St × (Fin u → T))
  | (.finish j resp, l, now), (s, L) =>
    let t := { s with jobs := s.jobs.set j none }
    match s.jobs[j]?.join with
    | none => pure (.error .malformed, s, L)
    | some ⟨p, pw, .inl secret⟩ => (fun
        | (.inl (e, p), x) => (.error e, { s with jobs := s.jobs.set j (some ⟨p, pw, .inl secret⟩) }, Function.update L l x)
        | (.inr r, x) => (r, { t with
          book.log := r.toOption.toList.map (⟨·, bV p.tag, bV p.account, pw, bV secret⟩) ++ s.book.log },
          Function.update L l x)) <$> enrolled I J ⟨L l, rate, u64 now⟩ p secret resp
    | some ⟨p, pw, .inr (record, stale)⟩ => (fun
        | (.inl (e, p), x) =>
          (.error e, { s with jobs := s.jobs.set j (some ⟨p, pw, .inr (record, stale)⟩) }, Function.update L l x)
        | (.inr (.ok o), x) => (.ok (bV o.secret), { t with
            opened := s.opened ++ [(o, pw)]
            book.log := ⟨record.getD [], bV p.tag, bV p.account, pw, bV o.secret⟩ :: s.book.log }, Function.update L l x)
        | (.inr (.error e), x) => (.error e, { t with
            book.denied := if e = .denied then (record, bV p.tag, bV p.account, pw) :: s.book.denied
              else s.book.denied }, Function.update L l x)) <$> verified I J ⟨L l, rate, u64 now⟩ p stale resp
  | (q, _), (s, L) => (fun o => (o.1, o.2, L)) <$> s.step I ans q

noncomputable def rogue (win : Harden.Shop K St → Bool) : CodeGame η (Timed Rogue u t₀ t₁) (·.1.Ans) Unit where
  σ := HardenPlay.Shop K St × (Fin u → T)
  init := pure ({}, fun _ => zero)
  step q s := .pure (shopStep I ans J rate u t₀ t₁ q s)
  tick _ s := s
  judge _ s := win s.1.view
  small q := okRogue q.1 ∧ q.2.2.1 < 2 ^ 64
  refuse q := (HardenPlay.rogue I ans win).refuse q.1

end Sylvanite.Impl.Pw.LimitPlay
