import MoulinMajority.Witness.Packed.AtLock
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}

def SoundK (g : Oracles) : Prop := ∀ (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) (y₀ y z' : Play five)
  (x : Move five), KeyFive g five z key → AtLock g key z T δ y₀ y z' x → SoundAt (tk key) y₀ y
def LoadsK (g : Oracles) : Prop := ∀ (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) (y₀ y z' : Play five)
  (x : Move five), KeyFive g five z key → z.2.1.attemptsSpent = 0 → AtLock g key z T δ y₀ y z' x →
  ∃ (ys ws : List (Move five)) (z'' z''' : Play five), Witness.Path Task.plan g z' ys z'' ∧ z''.1 = z'.1 ∧ ReadyAt (tk key) z'' ∧
    Witness.Path Task.plan g z'' ws z''' ∧ SignedAt (tk key) key z'''
def LocksK (g : Oracles) : Prop := ∀ (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) (y₀ y z' : Play five)
  (x : Move five), KeyFive g five z key → AtLock g key z T δ y₀ y z' x → ∀ σ : State five × Bool,
  LockedAt g (tk key) (z'.1, σ) (cK key z.1.runs.length s3) (runK (tk key) T δ (vK key z.1.runs.length T δ) 17 s3)

theorem Tied.mono {t : Task G} {z : Play G} {j : Party G} {p p' : List (Broadcast G)} (h : Tied t z j p) (hp : p <:+ p') :
    Tied t z j p' := let ⟨b, hb, h1, h2, h3, h4⟩ := h; ⟨b, hb, h1, h2, h3, h4.trans hp⟩
theorem Tied.world {t : Task G} {z z' : Play G} {j : Party G} {p : List (Broadcast G)} (h : Tied t z j p) (hz : z.1 = z'.1) :
    Tied t z' j p := by unfold Tied at *; rwa [← hz]

theorem tied_at_lock {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair}
    {y₀ y z' : Play five} {x : Move five} (h5 : KeyFive g five z key) (ha : AtLock g key z T δ y₀ y z' x) {j : Party five}
    (hj3 : j ∈ three) : Tied (tk key) z' j (DK (tk key) (vK key z.1.runs.length T δ) 18).afterCommit.past := by
  have hr := ha.half₂.runs j ((hon_five h5.2.1).2 (by simp [three] at hj3; omega))
  rw [if_pos hj3] at hr
  obtain ⟨κ, hκ⟩ : ∃ κ, Witness.after (tk key) j (LK (vK key z.1.runs.length T δ) 18) = .done κ :=
    ⟨_, by rw [after_lock (tp_pack h5.2.1) (hubK_ok _ _) ha.goes j, tk_keepers h5.2.1, if_pos hj3]⟩
  refine ⟨_, List.mem_of_getElem? hr, runK_seat .., by rw [runK_dg]; rfl, by simp only [runK, hκ]; rfl, ?_⟩
  rw [runK_dg]

theorem batch_lifts {g : Oracles} (hs : SoundK g) (hl : LoadsK g) (hk : LocksK g) : BatchLifts five g := by
  intro z key h5 hmet
  obtain ⟨T, δ, y₀, y, z', x, ha⟩ := at_lock h5
  obtain ⟨xs, hp₀⟩ := ha.path₀
  obtain ⟨ys, hp₁⟩ := ha.path₁
  obtain ⟨ys', ws, z'', z''', hp₂, h1, hready, hp₃, hsigned⟩ := hl z key T δ y₀ y z' x h5 hmet ha
  have hall : AllPassed (tk key) z'' := by
    intro j hj
    have hj3 : j ∈ three := by rw [← tk_keepers h5.2.1]; exact (mem_sdiff.1 hj).1
    have hr := ha.half₂.runs j ((hon_five h5.2.1).2 (by simp [three] at hj3; omega))
    rw [if_pos hj3] at hr
    obtain ⟨κ, hκ⟩ : ∃ κ, Witness.after (tk key) j (LK (vK key z.1.runs.length T δ) 18) = .done κ :=
      ⟨_, by rw [after_lock (tp_pack h5.2.1) (hubK_ok _ _) ha.goes j, tk_keepers h5.2.1, if_pos hj3]⟩
    refine ⟨_, List.mem_of_getElem? (by rw [h1]; exact hr), runK_seat .., by rw [runK_dg]; rfl, ?_⟩
    simp only [runK, hκ]; rfl
  have hlock := hk z key T δ y₀ y z' x h5 ha z''.2
  rw [← h1] at hlock
  exact ⟨xs, ys ++ ys', ws, x, y₀, y, z'', z''', _, _, hp₀, ha.step, Path.append _ hp₁ hp₂, hp₃, tp_ok h5.2.1,
    hs z key T δ y₀ y z' x h5 ha, hall, hready, by simpa using hlock, hsigned⟩
end MoulinMajority.Packed.Wit
