import Seed.Witness.Plays
import Seed.Witness.Text
/-! # The game can be played, and each premise is needed

All runs are on the setup of the specification (N = 25, f = 8, T = 17). The parties 1 to 20 are counted, 21 to 25 are
missing, and 1 to 17 form the base and the listed helpers. Three runs show that a test is answered and refused where the
rule says. Three controls weaken one rule or premise each, and an adversary then breaks the claim. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness
open Classical Finset Common Setup Uq
variable {U V : Type} {row : U → V} {keyed : V → Prop} {c : Bool} (u : U)

def deal : (text row keyed c).Deal := ⟨pts 20, pts 17, ∅, 0⟩
def files : (text row keyed c).Fix Key := ⟨pts 17, ∅, fun _ _ => none, fun _ _ _ => 0⟩
abbrev Adv (row : U → V) (keyed : V → Prop) (c : Bool) := (text row keyed c).Adversary Key Key
/-- The parties 1 to n vote on the row of u, and the adversary says whether a test of the seed is answered. -/
def probe (n : ℕ) : Adv row keyed c Bool :=
  start () deal files (collect () (row u) 0 (pts n).toList 0 fun _ => answered () u)
/-- The parties 1 to n erase and are corrupted, and the adversary says whether a test of the seed is answered. -/
def late (n : ℕ) : Adv row keyed c Bool := start () deal files (seize () (pts n).toList (answered () u))
/-- All T parties of the base vote. Their pads give P(0), whose hash the adversary compares with the tested seed. -/
def fromVotes : Adv row keyed c Bool := start () deal files (collect () (row u) 0 (pts 17).toList 0 fun g =>
  compare () u (through (pts 17) g 0).1.1)
/-- Nobody votes. The points of f + 1 exposed parties give each pad, and so P(0). -/
def fromPoints : Adv row keyed c Bool := start () deal files (peek () (pts 9).toList 0 fun g =>
  compare () u (through (pts 17) (fun i => (through (pts 9) (g · i) 0).1 (row u)) 0).1.1)
/-- The corrupt party 1 deals the pad of the key 0, moved by one, with that key's mask. -/
def moved (v : V) (y : (text row keyed c).Pair v) : (text row keyed c).Deal :=
  ⟨pts 20, pts 17, {1}, fun _ k => if k = 0 then (Function.update 0 v (y + ((1, 0), 0)), 0) else 0⟩
/-- With no MAC the key 0 still fits, and the votes of the parties 2 to 17 complete a certificate. -/
def falseKey (v : V) : Adv row keyed c Unit := .ask (.corrupt 1) fun _ => .ask (.hashPad () v 1 0 0) fun y =>
  start () (moved v y) files (collect () v 0 ((pts 17).erase 1).toList 0 fun _ => .ret ())

/-- Safe, but with T corrupt parties and voters allowed. -/
def OneVoteMore {F S U V P K : Type} [Field F] {p : Setup F S U V P} (σ : p.State K) (s : S) (v : V) (tail : Bool) :
    Prop := #(if tail then σ.exposedTail s else σ.exposed s) ≤ p.f s ∧
  #{j ∈ p.committee s | p.party s j ∈ σ.corrupt ∨ (s, v, j) ∈ σ.votes} ≤ p.T s
/-- Safe, but with f + 1 exposed parties allowed. -/
def OneExposedMore {F S U V P K : Type} [Field F] {p : Setup F S U V P} (σ : p.State K) (s : S) (v : V) (tail : Bool) :
    Prop := #(if tail then σ.exposedTail s else σ.exposed s) ≤ p.f s + 1 ∧
  #{j ∈ p.committee s | p.party s j ∈ σ.corrupt ∨ (s, v, j) ∈ σ.votes} < p.T s

theorem deal_ok (σ : (text row keyed c).State Key) : DealOk σ () deal :=
  ⟨pts_mono (by norm_num), pts_mono (by norm_num), card_pts (by norm_num), empty_subset _⟩
theorem files_ok (σ : (text row keyed c).State Key) : FixOk σ () files :=
  ⟨pts_mono (by norm_num), card_pts (by norm_num), empty_subset _⟩
theorem start_empty {α : Type} {rule real} {ω : (text row keyed c).Draws Key Key} {k : Adv row keyed c α} {r}
    (h : Runs (host rule real ω) k (started () deal files {}) r) : Runs (host rule real ω) (start () deal files k) {} r :=
  start_runs rfl rfl rfl rfl (deal_ok _) (files_ok _) (by simp [corruptIn]) h
theorem count {n : ℕ} (hn : n ≤ 25) {G : Zp → Prop} (h : ∀ j, G j ↔ j ∈ pts n) (_ : DecidablePred G) :
    #{j ∈ pts 25 | G j} = n := by
  rw [← card_pts hn]
  exact congrArg card (Finset.ext fun j => by rw [mem_filter, h]; exact ⟨(·.2), fun a => ⟨pts_mono hn a, a⟩⟩)
theorem voters {n : ℕ} (hn : n ≤ 20) : ∀ j ∈ (pts n).toList, j ∈ pts 25 ∧ j ∈ pts 20 := fun _ hj =>
  ⟨pts_mono (by omega) (mem_toList.1 hj), pts_mono hn (mem_toList.1 hj)⟩
theorem point_zero (ω : (text row keyed c).Draws Key Key) (v : V) :
    point ω () deal v 0 = (through (pts 17) (fun i => truePad ω () v i 0) 0).1 :=
  congrArg Prod.fst (through_congr (fun i _ => by
    rw [dealt, if_neg (show i ∉ deal.forged from notMem_empty i), honest_zero]) 0)

variable [Fintype U] [Fintype V]
theorem probe_play {n : ℕ} (hn : n ≤ 20) (real : Bool) :
    play Safe real (probe (row := row) (keyed := keyed) (c := c) u n) (fun b _ _ => b = true) = share fun _ : (text row keyed c).Draws Key Key => n < 17 := by
  refine chance_of_runs fun ω => ?_
  obtain ⟨g, σ, ha, -, hr⟩ := collect_runs (α := Bool) () (row u) 0 Safe real ω (D := deal) (X := files) (pts n).toList 0
    (started () deal files {}) (started_deal _) (started_fix _) rfl rfl (voters hn)
  obtain ⟨r, h1, h2⟩ := answered_runs (rule := Safe) (real := real) (ω := ω) (u := u) (D := deal)
    ((congrFun ha.deal ()).trans (started_deal _)) ha.seedTests ha.tailTests
  refine ⟨r, start_empty (hr _ r h1), h2.trans ?_⟩
  have e := count (n := n) (by omega) (G := fun j => j ∈ σ.corrupt ∨ ((), row u, j) ∈ σ.votes) fun j => by
    rw [ha.corrupt, ha.votes]; simp [started]
  exact ⟨fun h => (e _).symm.trans_lt h.2, fun h => ⟨by simp [ha.exposed, started], (e _).trans_lt h⟩⟩

/-- After T - 1 votes a test of the seed is answered. -/
theorem test_answered (real : Bool) : play Safe real (probe (row := row) (keyed := keyed) (c := c) u 16)
    (fun b _ _ => b = true) = 1 := by
  rw [probe_play u (by norm_num)]; simpa using share_true
/-- After T votes it is refused. -/
theorem test_refused (real : Bool) : play Safe real (probe (row := row) (keyed := keyed) (c := c) u 17)
    (fun b _ _ => b = true) = 0 := by
  rw [probe_play u (by norm_num)]; simpa using share_false
/-- After T - 1 = 16 parties, twice f, are corrupted after their erasure, a test is still answered. -/
theorem test_after_erasure (real : Bool) : play Safe real (late (row := row) (keyed := keyed) (c := c) u 16)
    (fun b _ _ => b = true) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun ω => ?_).trans share_true
  obtain ⟨σ, a1, a2, a3, a4, a5, a6, hr⟩ := seize_runs (α := Bool) (s := ()) (rule := Safe) (real := real) (ω := ω)
    (fun _ _ _ _ e => e) (pts 16).toList (started () deal files {}) rfl rfl fun j hj => (voters (by norm_num) j hj).1
  obtain ⟨r, h1, h2⟩ := answered_runs (rule := Safe) (real := real) (ω := ω) (u := u) (D := deal)
    ((congrFun a1 ()).trans (started_deal _)) a4 a5
  refine ⟨r, start_empty (hr _ r h1), h2.trans (iff_true_intro ?_)⟩
  have e := count (n := 16) (by omega) (G := fun j => j ∈ σ.corrupt ∨ ((), row u, j) ∈ σ.votes) fun j => by
    rw [a6, a2]; simp [started, text]
  exact ⟨by simp [a3, started], (e _).trans_lt (by norm_num : 16 < 17)⟩

theorem not_hidden {rule} {A : Adv row keyed c Bool} {n : ℕ} (hn : n ≤ 17)
    (h1 : A.Calls keyOrPad n) (h2 : A.Calls seedCall 1)
    (h : ∀ real (ω : (text row keyed c).Draws Key Key), ∃ r, Runs (host rule real ω) A {} r ∧ (r.1 = true ↔
      real = true ∨ ω.freshSeed () u = ω.seed () u (point ω () deal (row u) 0).1)) :
    ¬ (text row keyed c).Hidden Key Key 25 rule := fun hh => by
  have := (gap_of_compare (D := deal) h).trans (hh A n 1
    (calls_congr (fun x => by cases x <;> rfl) h1) (calls_congr (fun x => by cases x <;> rfl) h2))
  have hn' : (n : ℝ) ≤ 17 := by exact_mod_cast hn
  simp only [Fintype.card_fin, Fintype.card_unit, ZMod.card, text] at this
  have e : ((n : ℝ) + (1 : ℕ) * (25 : ℕ) ^ 2) / (2 ^ 256 : ℕ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  norm_num at this e
  linarith

/-- Secrecy fails if a tested view may take T votes. -/
theorem needs_threshold (u : U) : ¬ (text row keyed c).Hidden Key Key 25 OneVoteMore := by
  have hl : (pts 17).toList.length = 17 := by rw [length_toList, card_pts (by norm_num)]
  refine not_hidden u (A := fromVotes u) le_rfl ?_ ?_ fun real ω => ?_
  · refine start_calls rfl rfl ?_
    have := collect_calls (p := text row keyed c) () (row u) (0 : Key) keyOrPad 1 (fun _ => rfl) (fun _ _ => rfl) 0
      (fun g => compare (Y := Key) () u (through (pts 17) g 0).1.1) (fun _ => (compare_calls ..).1) (pts 17).toList 0
    rwa [hl] at this
  · refine start_calls rfl rfl ?_
    have := collect_calls (p := text row keyed c) () (row u) (0 : Key) seedCall 0 (fun _ => rfl) (fun _ _ => rfl) 1
      (fun g => compare (Y := Key) () u (through (pts 17) g 0).1.1) (fun _ => (compare_calls ..).2) (pts 17).toList 0
    rwa [hl] at this
  · obtain ⟨g, σ, ha, hg, hr⟩ := collect_runs (α := Bool) () (row u) 0 OneVoteMore real ω (D := deal) (X := files)
      (pts 17).toList 0 (started () deal files {}) (started_deal _) (started_fix _) rfl rfl (voters (by norm_num))
    have e := count (n := 17) (by omega) (G := fun j => j ∈ σ.corrupt ∨ ((), row u, j) ∈ σ.votes) fun j => by
      rw [ha.corrupt, ha.votes]; simp [started]
    obtain ⟨r, h1, h2⟩ := compare_runs (rule := OneVoteMore) (real := real) (ω := ω) (u := u) (D := deal)
      ((congrFun ha.deal ()).trans (started_deal _)) ha.seedTests ha.tailTests ⟨by simp [ha.exposed, started], (e _).le⟩
    refine ⟨r, start_empty (hr _ r ?_), h2⟩
    rw [through_congr (y' := fun i => truePad ω () (row u) i 0) (fun i hi => by rw [hg, if_pos (mem_toList.2 hi)]),
      ← point_zero]
    exact h1

/-- Secrecy fails, with no vote at all, if f + 1 parties may be corrupted before they erase. -/
theorem needs_erasure (u : U) : ¬ (text row keyed c).Hidden Key Key 25 OneExposedMore := by
  refine not_hidden u (A := fromPoints u) (n := 0) (by norm_num) ?_ ?_ fun real ω => ?_
  · exact start_calls rfl rfl (peek_calls _ (fun _ => rfl) (fun _ => rfl) _ _ (fun _ => (compare_calls ..).1) _ _)
  · exact start_calls rfl rfl (peek_calls _ (fun _ => rfl) (fun _ => rfl) _ _ (fun _ => (compare_calls ..).2) _ _)
  · obtain ⟨g, σ, a1, a2, a3, a4, a5, a6, a7, hr⟩ := peek_runs (α := Bool) (s := ()) (rule := OneExposedMore)
      (real := real) (ω := ω) (fun _ _ _ _ e => e) (pts 9).toList 0 (started () deal files {}) rfl rfl rfl
      fun j hj => (voters (by norm_num) j hj).1
    have e := count (n := 9) (by omega) (G := fun j => j ∈ σ.corrupt ∨ ((), row u, j) ∈ σ.votes) fun j => by
      rw [a6, a2]; simp [started, text]
    have e' : σ.exposed () = pts 9 := Finset.ext fun j => by rw [a3]; simp [started]
    obtain ⟨r, h1, h2⟩ := compare_runs (rule := OneExposedMore) (real := real) (ω := ω) (u := u) (D := deal)
      ((congrFun a1 ()).trans (started_deal _)) a4 a5
      ⟨(congrArg card e').trans_le (card_pts (by norm_num)).le, (e _).trans_lt (by norm_num : 9 < 17)⟩
    refine ⟨r, start_empty (hr _ r ?_), h2⟩
    rw [through_congr (y' := fun i => truePad ω () (row u) i 0) (fun i hi => ?_), ← point_zero]
    · exact h1
    · have hd : ∀ x, dealt ω () deal i x = honest ω () i x := fun x => if_neg (notMem_empty i)
      rw [through_congr (y' := dealt ω () deal i) (fun h hh => by
        rw [a7, if_pos (mem_toList.2 hh), hd]; exact if_pos (pts_mono (by norm_num) hi)),
        through_poly (J := pts 9) (poly_dealt ω () deal i) (card_pts (n := 9) (by norm_num)).ge, hd, honest_zero]

theorem one_mem : (1 : Zp) ∈ pts 17 := mem_image.2 ⟨0, by simp, by simp⟩
theorem falseKey_wins (v : V) (rule) (real : Bool) :
    play rule real (falseKey (row := row) (keyed := keyed) (c := false) v) (fun _ ω σ => OtherValue σ ω) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun ω => ?_).trans share_true
  set y := ω.pad () v 1 0 0 with hy
  set σ₀ := move (move ({} : (text row keyed false).State Key) (.corrupt 1)) (.hashPad () v 1 0 0) with hσ₀
  have hc : corruptIn σ₀ () = {1} := Finset.ext fun j => by
    simp only [corruptIn, hσ₀, move, mem_filter, text, mem_insert, notMem_empty, or_false, mem_singleton]
    exact ⟨(·.2), fun e => ⟨e ▸ pts_mono (by norm_num) one_mem, e⟩⟩
  obtain ⟨g, σ, ha, -, hr⟩ := collect_runs (α := Unit) () v 0 rule real ω (D := moved v y) (X := files)
    ((pts 17).erase 1).toList 0 (started () (moved v y) files σ₀) (started_deal _) (started_fix _) rfl rfl
    fun j hj => voters (n := 17) (by norm_num) j (mem_toList.2 (mem_of_mem_erase (mem_toList.1 hj)))
  refine ⟨((), σ), Runs.ask (Runs.ask ?_), iff_true_intro ?_⟩
  · dsimp only [host]
    rw [step_free (x := .corrupt 1) rfl rfl, step_free (σ := move {} (.corrupt 1)) (x := .hashPad () v 1 0 0) rfl rfl]
    exact start_runs rfl rfl rfl rfl ⟨pts_mono (by norm_num), pts_mono (by norm_num), card_pts (by norm_num), hc.ge⟩
      (files_ok _) (by rw [hc]; simp [text]) (hr _ _ (Runs.ret ..))
  · have d1 : (dealt ω () (moved v y) 1 0).1 v = y + ((1, 0), 0) := by
      rw [dealt, if_pos (show 1 ∈ (moved v y).forged from mem_singleton_self _), sum_range_succ']
      simp [moved]
    have d2 : ∀ j, j ≠ 1 → (dealt ω () (moved v y) j 0).1 v = truePad ω () v j 0 := fun j hj => by
      rw [dealt, if_neg (show j ∉ (moved v y).forged from fun e => hj (mem_singleton.1 e)), honest_zero]
    have hg : ∀ j, gives ω () (moved v y) files v j 0 (if j = 1 then 0 else trueKey ω () v j 0) =
        point ω () (moved v y) v j - if j = 1 then (1, 0) else 0 := fun j => by
      by_cases e : j = 1
      · subst e; simp only [gives, entry, if_true, d1, ← hy, Prod.fst_add]; abel
      · simp only [gives, entry, if_true, if_neg e, d2 j e, truePad]; abel
    refine ⟨(), ha.sound ▸ started_sound _, moved v y, (congrFun ha.deal ()).trans (started_deal _), files,
      (congrFun ha.fix ()).trans (started_fix _), v, pts 17, fun _ => {0}, fun j _ => if j = 1 then 0 else trueKey ω () v j 0,
      pts_mono (by norm_num), card_pts (by norm_num), fun j hj => ?_, ?_⟩
    · have hd : j ∈ (moved v y).dealers := pts_mono (by norm_num) hj
      refine ⟨⟨by simp [places, hd], by simp [hd], fun h hh => ?_⟩, fun h hh => ?_⟩ <;> obtain rfl := mem_singleton.1 hh
      · by_cases e : j = 1
        · subst e; simp only [Fits, entry, if_true, d1, ← hy, check]
          show y.2 + 0 = (y.2 + 0) + 0
          rw [add_zero, add_zero]
        · simp only [Fits, entry, if_true, if_neg e, d2 j e, truePad]
      · by_cases e : j = 1
        · subst e; exact ha.asked _ (.inl (by simp [started, hσ₀, move]))
        · simp only [if_neg e]; exact ha.asked _ (.inr ⟨j, mem_toList.2 (mem_erase.2 ⟨e, hj⟩), rfl⟩)
    · simp only [opened, Setup.read, through_singleton, hg]
      rw [through_sub, through_poly (J := pts 17) (poly_point ω () (moved v y) v) le_rfl, Ne, sub_eq_self, through,
        sum_eq_single_of_mem 1 one_mem (fun j _ e => by simp [e]), if_pos rfl, smul_eq_zero, not_or]
      refine ⟨prod_ne_zero_iff.2 fun l hl => ?_, fun e => ?_⟩
      · have hl' : l ≠ 1 ∧ l ∈ pts 17 := by simpa using hl
        exact div_ne_zero (sub_ne_zero.2 fun e => zero_notMem_pts (e ▸ pts_mono (by norm_num) hl'.2))
          (sub_ne_zero.2 hl'.1.symm)
      · exact one_ne_zero (congrFun (congrArg Prod.fst e) (0 : Fin 21))

/-- Uniqueness fails with no MAC: all of Ok but universality holds (text_counts), and a false key fits on every draw. -/
theorem needs_mac (v : V) (hV : Fintype.card V ≤ 2 ^ 20) :
    ¬ (text row keyed false).Unique Key Key 25 (1 / 3329 ^ 21) := fun h => by
  have hl : ((pts 17).erase 1).toList.length = 16 := by
    rw [length_toList, card_erase_of_mem one_mem, card_pts (by norm_num)]
  have hc := collect_calls (p := text row keyed false) (Y := Key) () v (0 : Key) padCall 1 (fun _ => rfl)
    (fun _ _ => rfl) 0 (fun _ => .ret ()) (fun _ => trivial) ((pts 17).erase 1).toList 0
  rw [hl] at hc
  have := h Safe true (falseKey v) 17 (calls_congr (mark := padCall) (fun x => by cases x <;> rfl)
    ⟨Nat.zero_le _, fun _ => ⟨(by norm_num : 1 ≤ 17), fun _ => start_calls rfl rfl hc⟩⟩)
  rw [falseKey_wins] at this
  have hV' : (Fintype.card V : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hV
  simp only [Fintype.card_unit] at this
  norm_num at this
  linarith
end Seed.Witness
