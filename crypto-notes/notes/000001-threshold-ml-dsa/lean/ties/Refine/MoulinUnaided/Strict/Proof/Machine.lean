import Refine.MoulinUnaided.Strict.Proof.Same
import Refine.MoulinUnaided.Proof.GameOnline
/-! # On values that fit, a strict machine and a lenient one take the same step -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Aeneas Aeneas.Std Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided Classical Function Played
open IdealSigner (Oracle)

abbrev Taken := Set (ℕ × ℕ × Bool)
def Suits (f : Fetched) : Prop := Fits f ∧ KeyingFits f
/-- What an answer to a fetch of party i meets, where U holds the fetches that were answered. -/
def Gave (i sid : ℕ) (t : Task) (new : Bool) (U : Taken) (r : Option Fetched) (U' : Taken) : Prop :=
  r = none ∧ U' = U ∨ ∃ f, r = some f ∧ Suits f ∧ (∀ c ∈ t.receivers, Sized c) ∧ (i, sid, new) ∉ U ∧ U' = insert (i, sid, new) U
def asks (i : ℕ) : Rule Taken ((Oracle ⊕ Ask) ⊕ Act rounds Val F) (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds)) :=
  ⟨fun _ _ => True, fun U x r U' => match x, r with
    | .inl (.inr (.fetch sid t new)), r => Gave i sid t new U r U'
    | .inl (.inl _), _ | .inl (.inr (.name ..)), _ | .inr _, _ => U' = U⟩
theorem Gave.grows {i sid t new U r U'} (h : Gave i sid t new U r U') : U ⊆ U' := by
  rcases h with ⟨-, rfl⟩ | ⟨_, -, -, -, -, rfl⟩
  exacts [subset_rfl, Set.subset_insert _ _]
theorem sure_of {α : Type} {P : α → Prop} {i U} {p : Party α} (h : Always P p) : Sure (asks i) (fun a U' => P a ∧ U ⊆ U') p U := by
  induction p generalizing U with
  | ret => exact .ret ⟨h, subset_rfl⟩
  | draw _ _ ih => exact .draw fun b _ => ih b (h b)
  | ask x _ ih =>
    refine .ask trivial fun r U' e => (ih r (h r)).mono fun _ _ k => ⟨k.1, Set.Subset.trans ?_ k.2⟩
    rcases x with (_ | _ | _) | _
    exacts [e.ge, e.ge, Gave.grows e, e.ge]

def Short (msg : Bytes) : Prop := msg.length ≤ Usize.max
def Brief : Command τ ⊕ In → Prop | .inl (.sign r) | .inl (.coordinate r) => Short r.msg | _ => True
def batchOn : Option Run → Option ℕ | some (.batch sid ..) => some sid | _ => none
variable (i : ℕ) (got : ℕ → Bool → Fetched) (loaded : ℕ → Option Loaded) (U : Taken)
def Ok (k : Option Kept) : Option Run → Prop
  | some (.keying _ t _) => ∀ c, t = .keygen c → Sized c
  | some (.joining _ t h b) => t.receivers = some h.com ∧ (b → Sized h.com)
  | some (.batch sid ..) => loaded sid = none ∧ (i, sid, false) ∈ U
  | some (.online sid _ msg c _) => Short msg ∧ loaded sid ≠ none ∧ (c.isSome → ∃ x ∈ k, got sid false = x.1 ∧ loaded sid = some x.2.1)
  | some (.gathering _ msg) => Short msg
  | none => True
structure Inv (runs : ℕ → Option Run) (κ : ℕ → Option Kept) : Prop where
  fits : ∀ sid b, Suits (got sid b)
  took : ∀ sid, loaded sid ≠ none → (i, sid, false) ∈ U
  ok : ∀ n, Ok i got loaded U (κ n) (runs n)
  once : ∀ n n' sid, batchOn (runs n) = some sid → batchOn (runs n') = some sid → n = n'
abbrev Sound (s : State) : Prop := Inv i s.1.got s.1.loaded U s.1.runs s.2
variable {i got loaded U} {runs : ℕ → Option Run} {κ : ℕ → Option Kept} {n : ℕ}
theorem Inv.grow {U'} (h : Inv i got loaded U runs κ) (e : U ⊆ U') : Inv i got loaded U' runs κ :=
  ⟨h.fits, fun s k => e (h.took s k), fun n => by
    have := h.ok n
    rcases hr : runs n with _ | _ | _ | _ | _ | _ <;> rw [hr] at this
    exacts [this, this, this, ⟨this.1, e this.2⟩, this, this], h.once⟩
theorem Inv.set (h : Inv i got loaded U runs κ) {r κ'} (same : ∀ n' ≠ n, κ' n' = κ n') (ok : Ok i got loaded U (κ' n) r)
    (new : ∀ sid, batchOn r = some sid → ∀ n' ≠ n, batchOn (runs n') ≠ some sid := by intro _ e; cases e) :
    Inv i got loaded U (update runs n r) κ' := by
  refine ⟨h.fits, h.took, fun n' => ?_, fun a b sid ha hb => ?_⟩
  · by_cases e : n' = n
    · subst e; rwa [update_self]
    · rw [update_of_ne e, same _ e]; exact h.ok n'
  · by_cases ea : a = n <;> by_cases eb : b = n
    · rw [ea, eb]
    · rw [ea, update_self] at ha; rw [update_of_ne eb] at hb; exact absurd hb (new _ ha _ eb)
    · rw [eb, update_self] at hb; rw [update_of_ne ea] at ha; exact absurd ha (new _ hb _ ea)
    · rw [update_of_ne ea] at ha; rw [update_of_ne eb] at hb; exact h.once _ _ _ ha hb
theorem Inv.fetch (h : Inv i got loaded U runs κ) {sid new f} (hf : Suits f) (first : (i, sid, new) ∉ U) :
    Inv i (update got sid (update (got sid) new f)) loaded U runs κ := by
  refine ⟨fun s b => ?_, h.took, fun n => ?_, h.once⟩
  · by_cases e : s = sid
    · subst e; rw [update_self]
      by_cases e : b = new
      · subst e; rwa [update_self]
      · rw [update_of_ne e]; exact h.fits _ _
    · rw [update_of_ne e]; exact h.fits _ _
  · have := h.ok n
    rcases hr : runs n with _ | _ | _ | _ | ⟨s, _⟩ | _ <;> rw [hr] at this <;> try exact this
    refine ⟨this.1, this.2.1, fun c => ?_⟩
    by_cases e : s = sid
    · subst e
      rw [update_self, update_of_ne]
      exacts [this.2.2 c, fun e => first (e ▸ h.took _ this.2.1)]
    · rw [update_of_ne e]; exact this.2.2 c
theorem Inv.load (h : Inv i got loaded U runs κ) {sid x} (fresh : loaded sid = none) (mem : (i, sid, false) ∈ U)
    (alone : ∀ n' ≠ n, batchOn (runs n') ≠ some sid) : Inv i got (update loaded sid (some x)) U (update runs n none) κ := by
  have h' := h.set (n := n) (r := none) (fun _ _ => rfl) trivial
  refine ⟨h.fits, fun s k => ?_, fun n' => ?_, h'.once⟩
  · by_cases e : s = sid
    exacts [e ▸ mem, h.took s (by rwa [update_of_ne e] at k)]
  · by_cases en : n' = n
    · subst en; rw [update_self]; trivial
    rw [update_of_ne en]
    have := h.ok n'; have a := alone n' en
    rcases hr : runs n' with _ | _ | _ | ⟨s, _⟩ | ⟨s, _⟩ | _ <;> rw [hr] at this a <;> try exact this
    · have e : s ≠ sid := fun e => a (congrArg some e)
      exact ⟨by rw [update_of_ne e]; exact this.1, this.2⟩
    · have e : s ≠ sid := fun e => this.2.1 (e ▸ fresh)
      unfold Ok; dsimp only; rw [update_of_ne e]; exact this

variable {m : Machine} (h : Sound i U (m, κ))
abbrev Stays (i : ℕ) (U : Taken) (κ : ℕ → Option Kept) (r : Machine.Result) : Prop := Always (fun y => Sound i U (y.2, κ)) r
include h
theorem stays_given {x k} (e : Stays i U κ k) : Stays i U κ (m.given x k) := Always.any (fun _ => by split_ifs; exacts [e, h]) x
theorem keying_stays (sid t L) (ok : ∀ c, t = .keygen c → Sized c) : Stays i U κ (m.keying i n sid t L) := by
  have next : Sound i U (m.set n (Run.keying sid t L), κ) := Inv.set h (fun _ _ => rfl) ok
  have done : Sound i U (m.set n none, κ) := Inv.set h (fun _ _ => rfl) trivial
  unfold Machine.keying
  dsimp only
  split
  · exact fun _ => next
  · exact fun _ => next
  · exact fun _ => next
  · exact stays_given h next
  · exact stays_given h fun _ _ _ => next
  · exact fun _ _ _ => next
  · split
    · exact stays_given h fun _ => by
        show Always _ (ite _ _ _)
        split_ifs
        exacts [done, h]
    · exact stays_given h done
  · exact h
theorem batch_stays (sid t old g L) (fresh : m.loaded sid = none) (mem : (i, sid, false) ∈ U)
    (alone : ∀ n' ≠ n, batchOn (m.runs n') ≠ some sid) : Stays i U κ (m.batch i n sid t old g L) := by
  have next : Sound i U (m.set n (Run.batch sid t old g L), κ) :=
    Inv.set h (fun _ _ => rfl) ⟨fresh, mem⟩ fun _ e => Option.some.inj e ▸ alone
  unfold Machine.batch
  dsimp only
  split
  · exact fun _ _ => next
  · exact fun _ => next
  · exact stays_given h next
  · exact stays_given h (Inv.load h fresh mem alone)
  · exact h
omit h in
theorem same_keeping {r r₁ r₂ : Machine.Result} (e₁ : r₁ = r) (e₂ : r₂ = r) (k : Stays i U κ r) :
    Same (asks i) (fun y U => Sound i U y.2) (keeping κ r₁) (keeping κ r₂) U := by
  subst e₁ e₂; exact (sure_of k).map fun _ _ k => k.1.grow k.2
omit h in
theorem same_always {r₁ r₂ : Stepped} (e : r₁ = r₂) (k : Always (fun y => Sound i U y.2) r₂) :
    Same (asks i) (fun y U => Sound i U y.2) r₁ r₂ U := by
  subst e; exact (sure_of k).mono fun _ _ k => k.1.grow k.2
/-- A fetch, and then programs that agree on what it can give. -/
theorem same_fetch {sid t new} {f f' : Option Machine → Machine.Result} (e₀ : f none = m.quiet) (e₀' : f' none = m.quiet)
    (e : ∀ x, Suits x → (∀ c ∈ t.receivers, Sized c) → (i, sid, new) ∉ U → let m' := { m with got := update m.got sid (update (m.got sid) new x) }
      Sound i (insert (i, sid, new) U) (m', κ) → f (some m') = f' (some m') ∧ Stays i (insert (i, sid, new) U) κ (f' (some m'))) :
    Same (asks i) (fun y U => Sound i U (y.2, κ)) (m.fetch sid t new >>= f) (m.fetch sid t new >>= f') U := by
  refine .ask trivial ?_
  rintro _ _ (⟨rfl, rfl⟩ | ⟨x, rfl, hx, hc, first, rfl⟩)
  · show Same _ _ (f none) (f' none) _
    rw [e₀, e₀']; exact .ret h
  · obtain ⟨a, b⟩ := e x hx hc first ((Inv.fetch h hx first).grow (Set.subset_insert _ _))
    exact .of_eq a.symm ((sure_of b).mono fun _ _ k => k.1.grow k.2)
end Refine.MoulinUnaided.Strict
