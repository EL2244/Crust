import ExactSeeds.Robust.Statement.JoinClaims
import ExactSeeds.Robust.Witness.IdealGames
/-! # The robust signer with batches in rounds: the game is won by a control -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Join
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open ExactSeeds.Witness (accepts_fixed pick pick_verifies mem_seq mem_pure pr_one)
variable {Γ : Profile} {G : Engine Γ}

/-- At the start nothing is signed or given, and no attempt is counted. -/
theorem join_start_clear (J : Setup Γ G) (H a s m σ) :
    ¬ (Setup.State.start J).Signed m ∧ ¬ (Setup.State.start J).Given H a s m σ ∧ (Setup.State.start J).attempts = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, -, -, j, -, x, ⟨u, hu, -⟩, -⟩
    exact nomatch hu
  · rintro ⟨i, -, u, hu, -⟩
    exact nomatch hu
  · simp [Setup.State.attempts, Setup.State.start]
theorem play_pure {α : Type} (J : Setup Γ G) (H a s) (x : α) : ∀ r ∈ (Setup.play (J := J) H a s (pure x)).support, r = (x, Setup.State.start J) := by
  intro r hr
  obtain ⟨hid, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨t, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves (P := fun r : α × J.State => r = (x, Setup.State.start J)) (by exact rfl) z y hy
/-- The game is won by a forger with no bound on its work that asks nothing. -/
theorem join_won (H : Bytes → Out) (e : Rho → Mat) (J : Mat → Setup Γ G) (cap : ℕ) (strong : Bool) (m : Bytes) :
    (World.plain H e).Pr (Join.game J H e cap strong fun pk => pure (m, pick H pk m)) = 1 := by
  refine pr_one fun x h => ?_
  obtain ⟨a, -, h⟩ := mem_seq h
  obtain ⟨s, hs, h⟩ := mem_seq h
  obtain ⟨r, hr, h⟩ := mem_seq h
  obtain rfl := play_pure (J a.2) H a s (m, pick H (a, image a.2 s) m) r
    ((congrArg (fun p => r ∈ PMF.support p) (Env.law_sample Env.closed _)).mp hr)
  obtain ⟨b, hb, h⟩ := mem_seq h
  replace hs : s ∈ Stock.key.support := Env.law_sample Env.closed Stock.key ▸ hs
  have hs := Stock.key_short hs
  obtain rfl := mem_pure ((congrArg (fun p => b ∈ (law p).support) (accepts_fixed H _ m _)).mp hb)
  have c := join_start_clear (J a.2) H a s m (pick H (a, image a.2 s) m)
  exact (mem_pure h).to_iff.2 ⟨pick_verifies H a hs.1 hs.2 m, c.2.2.trans_le (Nat.zero_le _), by cases strong; exacts [c.1, c.2.1]⟩
end ExactSeeds.Robust.Witness
