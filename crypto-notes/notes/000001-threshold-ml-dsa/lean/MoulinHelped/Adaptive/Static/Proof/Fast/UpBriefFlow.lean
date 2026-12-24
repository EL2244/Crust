-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefFlow`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeDigest
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {C : Crowd G} {d d' : Transcript G} {key : KeyInfo} {i : Party G}

section
variable (e3 : C.rep d 3 = C.rep d' 3) (e4 : C.rep d 4 = C.rep d' 4)
include e3 e4
theorem pick'_congr : C.pick' g d key = C.pick' g d' key := by
  rw [Crowd.pick', Crowd.mu_congr g key e3, Crowd.ts_congr e3, e4]; rfl
theorem c'_congr : C.c' g d key = C.c' g d' key := by funext τ; rw [Crowd.c', pick'_congr e3 e4]; rfl
theorem live'_congr : C.live' g d key = C.live' g d' key := by rw [Crowd.live', c'_congr e3 e4, Crowd.ts_congr e3]; rfl
end
theorem c'_pre (p : d.Pre d') (h : 4 ≤ C.at d) : C.c' g d key = C.c' g d' key :=
  c'_congr (Crowd.rep_pre p (by omega) (by omega)) (Crowd.rep_pre p h (by omega))
theorem live'_pre (p : d.Pre d') (h : 4 ≤ C.at d) : C.live' g d key = C.live' g d' key :=
  live'_congr (Crowd.rep_pre p (by omega) (by omega)) (Crowd.rep_pre p h (by omega))
theorem live'_ts {τ : ℕ} (h : τ ∈ C.live' g d key) : τ ∈ C.ts d ∧ C.c' g d key τ ≠ none :=
  ⟨(List.mem_filter.1 h).1, of_decide_eq_true (List.mem_filter.1 h).2⟩
theorem past_rep (u : C.Under d) {k : ℕ} (hk : k < C.at d) : d.past.getD k {} = C.rep d (C.at d - k) := by
  have := u.length
  simp only [Crowd.rep, Transcript.reply, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega)]; congr 2; omega
theorem drop_upto (u : C.Under d) {k : ℕ} (hk : k ≤ C.at d) : (⟨d.task, d.past.drop k⟩ : Transcript G) = d.upto (C.len + (C.at d - k)) := by
  have := u.length
  rw [Transcript.upto]; congr 2; omega

theorem shortGv_congr {t : Task G} {p p' : ReadyBatch} {ts mu w} (A : p.A = p'.A) (e : p.maskedKey = p'.maskedKey) (ho : p.on ts = p'.on ts) :
    shortGv t i p ts mu w = shortGv t i p' ts mu w := by
  have : tildes p ts w = tildes p' ts w := by unfold tildes; rw [ho]
  rw [shortGv, shortGv, A, e, this]
theorem short_congr {t : Task G} {p p' : ReadyBatch} {ts m} (k : p.key = p'.key) (A : p.A = p'.A) (e : p.maskedKey = p'.maskedKey) (ho : p.on ts = p'.on ts) :
    fastSigning t i p ts m = fastSigning t i p' ts m := by
  obtain ⟨k₁, A₁, d₁, m₁⟩ := p
  obtain ⟨k₂, A₂, d₂, m₂⟩ := p'
  obtain rfl : k₁ = k₂ := k
  obtain rfl : A₁ = A₂ := A
  rw [short_eq, short_eq, ho]; simp only [shortGv_congr (p := ⟨k₁, A₁, d₁, m₁⟩) (p' := ⟨k₁, A₁, d₂, m₂⟩) rfl e ho]
theorem brief_cases : (∀ k share, Ask.store k share ∉ (C.brief g i d key).asks g) ∧ ((C.brief g i d key).head g = .fail ∨
    3 ≤ C.at d ∧ C.at d ≤ 6 ∧ ∃ k, (C.brief g i d key).head g = .send (C.briefSent g i d key) k) := by
  unfold Crowd.brief Crowd.briefSent
  rcases C.at d with _ | _ | _ | _ | _ | _ | _ | n
  iterate 3 exact ⟨nofun, .inl rfl⟩
  · dsimp only; rw [short_eq]; exact ⟨by simp [PartySteps.asks], .inr ⟨le_rfl, by decide, _, rfl⟩⟩
  · show (∀ k share, _ ∉ _ :: PartySteps.asks g (if C.live' g d key ≠ [] then _ else _)) ∧
      (PartySteps.head g (if C.live' g d key ≠ [] then _ else _) = _ ∨ _ ∧ _ ∧ ∃ k, PartySteps.head g (if C.live' g d key ≠ [] then _ else _) = _)
    split_ifs
    exacts [⟨by simp [PartySteps.asks], .inr ⟨by decide, by decide, _, rfl⟩⟩, ⟨by simp [PartySteps.asks], .inl rfl⟩]
  · exact ⟨nofun, .inr ⟨by decide, by decide, _, rfl⟩⟩
  · exact ⟨nofun, .inr ⟨by decide, by decide, _, rfl⟩⟩
  · exact ⟨nofun, .inl rfl⟩
theorem brief_next (u : C.Under d) {f k} (h : (C.brief g i d key).head g = .send f k) (r : Broadcast G) :
    k r 0 = C.brief g i ⟨d.task, r :: d.past⟩ key := by
  have a := u.at_cons r
  have e := u.rep_cons r
  have p := d.pre_cons r
  unfold Crowd.brief at h ⊢
  rw [a]
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | n <;> rw [hn] at h e
  iterate 3 cases h
  · change PartySteps.head g (fastSigning ..) = _ at h
    rw [short_eq] at h; cases h
    show _ = shortGv ..
    rw [← Crowd.ts_pre p hn.ge, ← Crowd.mu_congr g key (Crowd.rep_pre p hn.ge (by decide)), e]; rfl
  · change PartySteps.head g (if C.live' g d key ≠ [] then _ else _) = _ at h
    split_ifs at h <;> cases h
    dsimp only
    rw [← c'_pre p hn.ge, ← live'_pre p hn.ge, e]; rfl
  · cases h
    dsimp only
    rw [← c'_pre p (by omega), ← live'_pre p (by omega), ← Crowd.rep_pre p hn.ge (by decide), e]; rfl
  · cases h; rfl
  · cases h
theorem brief_open (u : C.Under d) (h2 : C.at d = 2) {p : ReadyBatch} {ts msg} (k : p.key = key) (A : p.A = (C.pool g key).A)
    (e : p.maskedKey = (C.pool g key).maskedKey) (im : ∀ τ, p.image τ = none ∨ p.image τ = (C.pool g key).image τ) (live : ∀ τ ∈ ts, p.image τ ≠ none) :
    let d' : Transcript G := ⟨d.task, { request := (ts, msg), fast := true } :: d.past⟩
    fastSigning d.task i p ts msg = C.brief g i d' key ∧ C.at d' = 3 ∧ (C.rep d' 3).fast = true := by
  intro d'
  have a : C.at d' = 3 := (u.at_cons _).trans (by rw [h2])
  have r : C.rep d' 3 = { request := (ts, msg), fast := true } := by have := u.rep_cons { request := (ts, msg), fast := true }; rwa [h2] at this
  refine ⟨?_, a, by rw [r]⟩
  rw [Crowd.brief, a, u.t]
  show _ = fastSigning ..
  rw [Crowd.ts, Crowd.msg, r]
  refine short_congr k A e (funext fun τ => ?_)
  unfold ReadyBatch.on
  split_ifs with h
  exacts [by rw [(im τ).resolve_left (live τ h)], rfl]
end MoulinHelped.Adaptive.UpBrief
