import Seed.Witness.SessionSplitLog
/-! # The session can be played, and three rules are needed

All runs have four parties at the points 1 to 4 of F_3329, with f = 1, T = 3 and one process for each party. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Session Seed.Session.Frame
variable {U V : Type} [Fintype U] [Fintype V] (row : U → V) (keyed : V → Prop)

abbrev four := sizedFrame 4 1 3 1 row keyed
theorem mem_pts {n : ℕ} (i : ℕ) (h : i < n) : ((i + 1 : ℕ) : Zp) ∈ pts n := mem_image_of_mem _ (mem_range.2 h)
/-- The process of the party at j. -/
def procOf (j : Zp) : pts 4 × Fin 1 := (if h : j ∈ pts 4 then ⟨j, h⟩ else ⟨_, mem_pts 0 (by norm_num)⟩, 0)
theorem team {n : ℕ} (h3 : 3 ≤ n) (h4 : n ≤ 4) : Team (four row keyed) procOf (pts n) () :=
  ⟨fun j hj => ⟨rfl, by simp [procOf, frame, pts_mono h4 hj]⟩, pts_mono h4,
    by rw [card_pts (by omega)]; exact h3⟩
theorem finds_all : AllFind (four row keyed) := fun _ _ => ⟨decoder_finds _, decoder_finds _, decoder_finds _⟩

variable (u : U)
/-- The parties 1 to n run the session, its root becomes final, the parties 1 to l vote, and the seed is tested. -/
def probe (n l : ℕ) : (four row keyed).Adversary Key Bool := voted procOf (pts n) () 1 u 0 (pts l) fun _ =>
  .ask (.testSeed (runOf' (four row keyed) procOf (pts n) ()) u) fun y => .ret y.isSome
theorem probe_play {n l : ℕ} (h3 : 3 ≤ n) (h4 : n ≤ 4) (hl : l ≤ 4) (real : Bool) :
    play Safe real (probe row keyed u n l) (fun b _ σ => (∃ t, (t, true) ∈ σ.fixed) ∧ (b = true ↔ l < 3)) = 1 := by
  have := test_answered (Y := Key) (small_ok 1 row keyed) (finds_all row keyed) (team row keyed h3 h4)
    (mem_pts 0 (by omega)) u 0 (L := pts l) (pts_mono hl) real
  rwa [card_pts (by omega)] at this
/-- All four parties run the session. On every draw a table becomes final, and a test is still answered after two votes,
whose pads are not read. -/
theorem all_honest (real : Bool) :
    play Safe real (probe row keyed u 4 2) (fun b _ σ => (∃ t, (t, true) ∈ σ.fixed) ∧ b = true) = 1 := by
  simpa using probe_play row keyed u (n := 4) (l := 2) (by norm_num) le_rfl (by norm_num) real
/-- So it is if the party 4 is missing, and three helpers post files for it. -/
theorem one_missing (real : Bool) :
    play Safe real (probe row keyed u 3 2) (fun b _ σ => (∃ t, (t, true) ∈ σ.fixed) ∧ b = true) = 1 := by
  simpa using probe_play row keyed u (n := 3) (l := 2) le_rfl (by norm_num) (by norm_num) real
/-- After three votes the test is refused. -/
theorem test_refused (real : Bool) :
    play Safe real (probe row keyed u 4 3) (fun b _ σ => (∃ t, (t, true) ∈ σ.fixed) ∧ b = false) = 1 := by
  simpa using probe_play row keyed u (n := 4) (l := 3) (by norm_num) le_rfl (by norm_num) real
/-- If a tested row may take T votes, the pads of three votes give the tested seed on every draw. -/
theorem votes_open : play (Y := Key) OneVoteMore true
    (fromVotes (w := four row keyed) procOf (pts 4) () ((0 + 1 : ℕ) : Zp) u 0) (fun b _ _ => b = true) = 1 := by
  simp only [fromVotes_play (small_ok 1 row keyed) (finds_all row keyed) (team row keyed (by norm_num) le_rfl)
    (mem_pts 0 (by omega)), true_or, share_true]

/-- Secrecy fails if a tested row may take T votes. -/
theorem needs_threshold (u : U) : ¬ (four row keyed).Hidden Key 4 4 (1 / 3329 ^ 36) OneVoteMore := fun hh => by
  have ht := team row keyed (n := 4) (by norm_num) le_rfl
  have calls := fromVotes_calls (Y := Key) (small_ok 1 row keyed) ht ((0 + 1 : ℕ) : Zp) u 0
  have := (fromVotes_gap (small_ok 1 row keyed) (finds_all row keyed) ht (mem_pts 0 (by omega)) u 0).trans
    (hh _ 3 0 1 (calls _ 1 0 (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ => rfl) fun _ _ _ => rfl) (calls _ 0 0 (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl) (calls _ 0 1 (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl))
  simp only [split, Fintype.card_prod, Fintype.card_coe, card_pts (show 4 ≤ 25 by norm_num), Fintype.card_fin,
    ZMod.card, sized, text] at this
  norm_num at this

theorem setting : Setting (four row keyed) procOf (pts 3) () 4 1 := by
  have e0 : insert (4 : Zp) (pts 3) = pts 4 := by rw [pts, pts, range_add_one (n := 3), image_insert]; rfl
  have e : @insert _ _ (@instInsert Zp fun a b => propDecidable (a = b)) 4 (pts 3) = pts 4 := by convert e0
  refine ⟨by rw [e]; exact team row keyed (by norm_num) le_rfl, e.symm, card_pts (by norm_num), fun h => ?_,
    mem_pts 0 (by norm_num)⟩
  have := congrArg card e0
  rw [insert_eq_of_mem h, card_pts (by norm_num), card_pts (by norm_num)] at this
  omega
/-- With no echo there is an adversary that makes two records stand on every draw. -/
theorem four_needs_echo (rule real) : ∃ 𝒜 : (four row keyed).Adversary Key Unit,
    (noEcho Key (four row keyed)).play rule real 𝒜 (fun _ _ σ => TwoRecords σ) = 1 :=
  ⟨_, needs_echo (small_ok 1 row keyed) (setting row keyed)⟩
/-- So there is if posts count under long-term keys. -/
theorem four_needs_session_keys (rule real) : ∃ 𝒜 : (four row keyed).Adversary Key Unit,
    (longKeys Key (four row keyed)).play rule real 𝒜 (fun _ _ σ => TwoRecords σ) = 1 :=
  ⟨_, needs_session_keys (small_ok 1 row keyed) (setting row keyed) fun _ _ _ _ e => e⟩
end Seed.Witness.Session
