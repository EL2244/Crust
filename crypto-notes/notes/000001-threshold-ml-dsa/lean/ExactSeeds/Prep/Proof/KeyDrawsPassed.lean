import ExactSeeds.Prep.Proof.KeyDrawsStep
/-! # A name on which a party has passed has a key and is not spoiled -/
noncomputable section
namespace ExactSeeds.Prep.Key.Draws
open Classical Finset Function Common
open SeedEngine (Setting)
open SeedEngine.Setting (user adversary)
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {L : Reading G} {A : Rho → Mat}

/-- Each record with a first pass is not spoiled, and its name has a key. -/
def Sound (r : G.Dg → Option G.Record) (v : G.Dg → Option (Rho × Pair)) : Prop :=
  ∀ rid R, r rid = some R → R.first ≠ none → ¬ R.spoiled ∧ v rid ≠ none
variable {r : G.Dg → Option G.Record} {v : G.Dg → Option (Rho × Pair)}
theorem Sound.note (h : Sound r v) {rid R} (a : R.first ≠ none → ¬ R.spoiled ∧ v rid ≠ none) : Sound (update r rid (some R)) v := by
  intro n S e
  by_cases u : n = rid
  · subst u
    rw [update_self] at e
    cases e
    exact a
  · exact h n S (update_of_ne u _ r ▸ e)
theorem Sound.key (h : Sound r v) (rid k) : Sound r (update v rid (some k)) := fun n S e f => (h n S e f).imp_right fun a => by
  by_cases u : n = rid
  · simp [u]
  · rwa [update_of_ne u]
theorem user_sound (x) {s : G.Func} (h : Sound s.records v) : Walk (fun _ => True) (user X x s) fun a => Sound a.2.records v := by
  cases x with
  | draw i => exact .ite (fun _ _ => h) fun _ => h
  | start i x priv =>
    simp only [user]
    split
    · exact h
    refine .ite (fun _ => (Walk.call trivial).bind fun rid _ => Walk.pure ?_) fun _ => h
    split_ifs
    swap
    · exact h
    refine h.note ?_
    rcases e : s.records rid with _ | B
    exacts [fun a => (a rfl).elim, h rid B e]
  | _ => exact h
theorem generating_sound (x) {s : G.Func} (h : Sound s.records v) :
    Walk (fun _ => True) (generating M L A x (s, v)) fun a => Sound a.2.1.records a.2.2 := by
  cases x with
  | hash z => exact ⟨trivial, fun _ => h⟩
  | go i n =>
    refine Walk.pure ?_
    dsimp only
    split
    · split
      · split_ifs <;> exact h
      · exact h
    · exact h
  | take i n =>
    refine Walk.pure ?_
    dsimp only
    split <;> exact h
  | draw rid => exact .ite (fun _ => (Walk.any (fun _ => trivial) _).bind fun k _ => h.key rid k) fun _ => h
  | spoil rid =>
    simp only [generating]
    split
    · exact .ite (fun c => (Walk.any (fun _ => trivial) _).bind fun k _ => (h.key rid k).note fun a => (a c.2).elim) fun _ => h
    · exact h
  | judge i n o =>
    refine Walk.pure ?_
    dsimp only
    split
    · split
      next e =>
        split_ifs with c
        exacts [h.note fun _ => ⟨c.1, e.trans_ne nofun⟩, h]
      · exact h
    all_goals exact h
  | _ => exact h
theorem low_sound (x) (u : Low G) (h : Sound u.2.1.1.records u.2.1.2) :
    ∀ a ∈ (low X M L A x u).support, Sound a.2.2.1.1.records a.2.2.1.2 := fun a m => by
  obtain ⟨l, ⟨s, v⟩, T⟩ := u
  rcases x with x | x
  · rw [low_user, PMF.mem_support_map_iff] at m
    obtain ⟨y, m, rfl⟩ := m
    exact (user_sound x h).mem T y m
  · rw [low_ask, PMF.mem_support_map_iff] at m
    obtain ⟨y, m, rfl⟩ := m
    exact (generating_sound x h).mem T y m
/-- A property of states that a host keeps holds under each layer above it. -/
theorem under_keeps {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {g : (y : Q') → τ → PMF (R' y × τ)} {I : τ → Prop}
    (h : ∀ x t, I t → ∀ a ∈ (g x t).support, I a.2) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (x) (u : σ × τ) (i : I u.2) :
    ∀ a ∈ (under g k x u).support, I a.2.2 := fun a m => lawWith_inv h (k x u.1) i ((a.1, a.2.1), a.2.2) (mem_under m)
end ExactSeeds.Prep.Key.Draws
