import ExactSeeds.Joined.Witness.BesideRate
import ExactSeeds.Joined.Proof.Beside
/-! # A signature comes out among nine holders, of which four are corrupt and follow the code -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open ExactSeeds.Proof (muOf)

variable (h : SignsBeside) {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} {C : Finset G.H} {x : J.Session} {m k' : ℕ}
include h
theorem beside_rate {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {lead salt n} (B : ℕ) (f : J.Fits a.2 C k') (g : G.Fits C k')
    (X : x.Fits ∅ m) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (keeps : Keeps (x.signBeside H C (a, image a.2 s) lead salt) n) :
    Further.chance H a.2 s (muOf H (.of a (image a.2 s)) x.msg) - (0.195356 * Γ.σ.delta + wide B a.2) - short x.y m - x.loss n m k' ≤
      x.deliversBeside H C a s lead salt :=
  rate_of_near x.y X.sizes.1 B h1 h2 (by convert h H Γ G J C a s x lead salt m k' n f g X h1 h2 keeps)
theorem beside_often {A : Mat} (slots : Γ.σ = design) (r : Further.Regular ((4 + 1) * 1023) A) (f : J.Fits A C k') (g : G.Fits C k')
    (X : x.Fits ∅ m) (h₁ : short x.y m ≤ 7 / 2 ^ 70)
    (keeps : ∀ H pk lead salt, ∃ n, x.loss n m k' < 1 / 2 ^ 119 ∧ Keeps (x.signBeside H C pk lead salt) n)
    (H : Bytes → Out) (rho : Rho) (s : Pair) (lead salt) (zero : s.1 = 0) (k : size s.2 ≤ 4) :
    0.176 ≤ x.deliversBeside H C (rho, A) s lead salt := by
  obtain ⟨n, h₂, keeps⟩ := keeps H ((rho, A), image A s) lead salt
  obtain ⟨_, s₂⟩ := s
  obtain rfl := zero
  have rate := beside_rate h (a := (rho, A)) ((4 + 1) * 1023) f g X (by simp [size]) k keeps
  rw [slots] at rate
  exact (rate_ge r H _ k (h₁.trans (by norm_num)) (h₂.le.trans (by norm_num))).trans rate
theorem canSignBeside_of : CanSignBeside := by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨nine true, A, rfl, rfl, fun C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  refine ⟨runs true C ⟨U, card⟩ sub, setup true C ⟨U, card⟩ sub A, runs_fits true C _ sub, setup_fits true C _ sub A,
    Prep.Witness.Full.places_le _, fun msg =>
    ⟨session true C ⟨U, card⟩ sub A msg, rfl, session_beside true C _ sub A msg, subset_univ _, fun H pk lead salt => ?_, ?_⟩⟩
  · obtain ⟨n, cap, keeps⟩ := beside_capped true C ⟨U, card⟩ sub A msg H pk lead salt
    exact ⟨n, keeps, capped_batch true C _ sub A cap, loss_lt true C _ sub A msg cap⟩
  refine beside_often h rfl r (setup_fits true C _ sub A) (runs_fits true C _ sub) (session_beside true C _ sub A msg)
    (short_le true C _ sub A msg) fun H pk lead salt => ?_
  obtain ⟨n, cap, keeps⟩ := beside_capped true C ⟨U, card⟩ sub A msg H pk lead salt
  exact ⟨n, loss_lt true C _ sub A msg cap, keeps⟩
omit h
theorem canSignBeside : CanSignBeside := canSignBeside_of Proof.signsBeside
end ExactSeeds.Joined.Witness
