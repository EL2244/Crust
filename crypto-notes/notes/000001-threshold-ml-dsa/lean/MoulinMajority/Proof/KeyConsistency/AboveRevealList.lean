import MoulinMajority.Proof.KeyConsistency.AboveRevealPot
import MoulinMajority.Proof.KeyConsistency.AboveRevealSure
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles}
namespace Key

theorem plant_congr_pending (z : Upst G) (n n' : ℕ → Omega)
    (h : ∀ no I v, z.1.committed[no]? = some (I, v) → (I.1 matches .keygen _) → z.Pending no → n (z.keyNo no) = n' (z.keyNo no)) :
    z.plant n = z.plant n' := by
  have hs : z.shift n = z.shift n' := by
    funext no j
    simp only [Upst.shift]
    rcases e : z.1.committed[no]? with _ | ⟨I, v⟩
    · rfl
    · simp only
      rcases hI : I.1 with ρ | _ | _
      · simp only
        split_ifs with hp
        · rw [h no I v e (by rw [hI]) hp]
        · rfl
      · rfl
      · rfl
  simp only [Upst.plant, hs]
theorem keepAt_plant_listed (z : Upst G) (sane : z.1.Sane Task.plan) (a : ℕ → Omega) {no : ℕ} {I : SessionId G}
    {v : Party G → OutputShares} (h : z.1.committed[no]? = some (I, v)) (hp : ¬ z.Pending no) {d : Transcript G} (hd : d.sid = some I) :
    (z.plant a).1.keepAt d = z.1.keepAt d := by
  funext j
  rw [keepAt_plant z sane a h hd j]
  have : z.shift a no j = 0 := by
    simp only [Upst.shift, h]
    rcases I.1 with ρ | _ | _ <;> simp [hp]
  rw [this, add_zero]
theorem reveal_settled (ok : G.Ok) {x : Move G} {z : Upst G} (a : ℕ → Omega) {m : ℕ} (hz : Upst.Inv g z)
    (hl : z.2.2 = false) (h : RevealsAt g x z m) : ∀ r ∈ (upStep g x (z.plant a)).support,
      ∀ n n' : ℕ → Omega, (∀ m', m' ≠ m → n m' = n' m') → r.2.plant n = r.2.plant n' := by
  intro r hr n n' hnn
  obtain ⟨y, rfl⟩ := reveal_after hz hl h
  have hr0 : r ∈ (upStep0 g (.online y) (z.plant a)).support := hr
  obtain ⟨-, hmark, -⟩ := after_step (g := g) World.ideal0 y (z.plant a).1 (z.plant a).2 r hr0
  have hrl : r.2.2.2 = false := hmark.trans hl
  obtain ⟨no, I, v, hp, hk, hmk, hft⟩ := reveal_sure ok (.online y) z hz h a r hr0 hrl
  refine plant_congr_pending r.2 n n' fun no' I' v' hp' hmk' hpend => ?_
  by_cases e : r.2.keyNo no' = m
  · exfalso
    have e2 := keyNo_inj (z := r.2) hp hp' hmk hmk' (hk.trans e.symm)
    subst e2
    rw [hp, Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    have := hpend I v hp
    rw [this] at hft; simp at hft
  · exact hnn _ e
theorem tots_plant_listed (z : Upst G) (sane : z.1.Sane Task.plan) (a : ℕ → Omega) {no : ℕ} {I : SessionId G}
    {v : Party G → OutputShares} (h : z.1.committed[no]? = some (I, v)) (hp : ¬ z.Pending no) {d : Transcript G} (hd : d.sid = some I) :
    (z.plant a).1.tots d = z.1.tots d := by
  unfold World.tots
  rw [keepAt_plant_listed z sane a h hp hd]
theorem reveal_listed (ok : G.Ok) {x : Move G} {z : Upst G} (a : ℕ → Omega) {m : ℕ} (hz : Upst.Inv g z)
    (hl : z.2.2 = false) (h : RevealsAt g x z m) : ∀ r ∈ (upStep g x (z.plant a)).support, ∀ m',
      (r.2.Listed m' ↔ z.Listed m' ∨ RevealsAt g x z m') ∧ (z.Listed m' → (r.2.Fooled g m' ↔ z.Fooled g m')) := by
  intro r hr m'
  have h0 := h
  obtain ⟨y, rfl⟩ := reveal_after hz hl h
  have hr0 : r ∈ (upStep0 g (.online y) (z.plant a)).support := hr
  obtain ⟨hw, hmark, tg⟩ := after_step (g := g) World.ideal0 y (z.plant a).1 (z.plant a).2 r hr0
  have hrl : r.2.2.2 = false := hmark.trans hl
  obtain ⟨no, I, v, hp, hk, hmk, hnone, D, hD, hDr⟩ := revealed_rid h
  have nd := hz.1.passed.1
  have tgz : r.2.2.1.tags = z.2.1.tags ∨ ∃ τ, r.2.2.1.tags = τ :: z.2.1.tags ∧ τ.2.1 = D := by
    rcases tg with e | ⟨D', ev, hD', e⟩
    · exact .inl e
    · rw [newDig_plant, hD, Option.some.injEq] at hD'
      exact .inr ⟨_, e, hD'.symm⟩
  have tg' : r.2.2.1.tags = z.2.1.tags ∨ ∃ τ, r.2.2.1.tags = τ :: z.2.1.tags := by
    rcases tgz with e | ⟨τ, e, -⟩
    · exact .inl e
    · exact .inr ⟨τ, e⟩
  have keyNo_r (no' : ℕ) : r.2.keyNo no' = z.keyNo no' := by
    rw [← keyNo_plant z a no']; unfold Upst.keyNo; rw [hw]
  have passed_r (no' : ℕ) : r.2.1.committed[no']? = (z.1.committed[no']?).map fun p => (p.1, p.2 + z.shift a no') := by
    rw [hw]; exact passed_plant_get z a no'
  have back {no' : ℕ} {I' : SessionId G} {v' : Party G → OutputShares} (hp' : r.2.1.committed[no']? = some (I', v')) :
      ∃ v'', z.1.committed[no']? = some (I', v'') := by
    rw [passed_r] at hp'
    obtain ⟨⟨I'', v''⟩, hz', e'⟩ := Option.map_eq_some_iff.1 hp'
    simp only [Prod.mk.injEq] at e'
    exact ⟨v'', e'.1 ▸ hz'⟩
  have fwd {no' : ℕ} {I' : SessionId G} {v' : Party G → OutputShares} (hp' : z.1.committed[no']? = some (I', v')) :
      r.2.1.committed[no']? = some (I', v' + z.shift a no') := by
    rw [passed_r, hp']; rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨no', I', v', hp', hk', hmk', hft'⟩
    obtain ⟨v'', hz'⟩ := back hp'
    rcases tgz with e | ⟨τ, e, hτ⟩
    · exact .inl ⟨no', I', v'', hz', (keyNo_r no').symm.trans hk', hmk', by simpa [State.firstTag, e] using hft'⟩
    · rw [firstTag_cons e] at hft'
      cases e2 : z.2.1.firstTag I' with
      | some d => exact .inl ⟨no', I', v'', hz', (keyNo_r no').symm.trans hk', hmk', by simp [e2]⟩
      | none =>
        rw [e2] at hft'
        split_ifs at hft' with hτI
        · rw [hτ, hDr, Option.some.injEq] at hτI
          subst hτI
          have := idx_unique nd hz' hp
          subst this
          rw [← (keyNo_r no').symm.trans hk', hk]
          exact .inr h0
        · simp at hft'
  · rintro (⟨no', I', v', hp', hk', hmk', hft'⟩ | hR)
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hft'
      exact ⟨no', I', v' + z.shift a no', fwd hp', (keyNo_r no').trans hk', hmk', by rw [firstTag_stays tg' hd]; rfl⟩
    · rw [reveal_one hz hl h0 (.inl hR)]
      exact reveal_sure ok (.online y) z hz h0 a r hr0 hrl
  · rintro ⟨no', I', v', hp', hk', hmk', hft'⟩
    obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 hft'
    have hnp : ¬ z.Pending no' := fun hpend => by rw [hpend I' v' hp'] at hd0; simp at hd0
    have hd0r := firstTag_rid hd0
    have tots_eq : r.2.1.tots d0 = z.1.tots d0 := by
      rw [hw]; exact tots_plant_listed z hz.1 a hp' hnp hd0r
    have hd0' : r.2.2.1.firstTag I' = some d0 := firstTag_stays tg' hd0
    constructor
    · rintro ⟨no2, I2, v2, d2, hp2, hk2, hmk2, hft2, rest⟩
      obtain ⟨v2', hz2⟩ := back hp2
      have e : no2 = no' := keyNo_inj (z := z) hz2 hp' hmk2 hmk' (((keyNo_r no2).symm.trans hk2).trans hk'.symm)
      rw [e, hp', Option.some.injEq, Prod.mk.injEq] at hz2
      have eI : I2 = I' := hz2.1.symm
      rw [eI] at hft2 rest
      rw [hd0', Option.some.injEq] at hft2
      rw [← hft2] at rest
      refine ⟨no', I', v', d0, hp', hk', hmk', hd0, ?_⟩
      rw [← tots_eq]
      exact rest
    · rintro ⟨no2, I2, v2, d2, hp2, hk2, hmk2, hft2, rest⟩
      have e : no2 = no' := keyNo_inj (z := z) hp2 hp' hmk2 hmk' (hk2.trans hk'.symm)
      rw [e, hp', Option.some.injEq, Prod.mk.injEq] at hp2
      have eI : I2 = I' := hp2.1.symm
      rw [eI] at hft2 rest
      rw [hd0, Option.some.injEq] at hft2
      rw [← hft2] at rest
      refine ⟨no', I', v' + z.shift a no', d0, fwd hp', (keyNo_r no').trans hk', hmk', hd0', ?_⟩
      rw [tots_eq]
      exact rest
end Key
end MoulinMajority
