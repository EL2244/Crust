import ExactSeeds.SlotSpecified.Proof.CoreStep
import ExactSeeds.SlotBatch.Proof.Joined.KeysHit
/-! # Many keys: a seed is seldom drawn under which an oracle was called before -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)
open Joined.Proof.Keys (Upper Kept desk₀)
open Joined.Proof.Keys.Early (Seeds base_step card_rho)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  (F : Family Z) {φ : Type} (Φ : Filter Z P RB φ)
/-- The keys with a world and with no seed drawn for their name. -/
def waiting (w : F.All) (v : Seeds S) : Finset S.Kid := {kid | w kid ≠ none ∧ v kid.1 = none}
def worth (z : Ground F) : ℝ≥0∞ := ind z.2.2 + #(waiting F z.2.1 z.1.1.1.2) * (1 / 2 ^ 256)

theorem low_ask (k : ℕ) (c : Joined.Proof.Keys.Ask S) (z : Ground F) :
    mean (low F none k (.inl c) z) (fun r => worth F r.2) ≤ worth F z := by
  obtain ⟨d, w, hit⟩ := z
  simp only [low, mean_map, worth]
  set v := d.1.1.2
  rcases base_step k c d with e | ⟨rid, hv, e⟩
  · refine (e fun v' => ind (hit ∨ Hit F w v v') + #(waiting F w v') * (1 / 2 ^ 256)).trans_le ?_
    refine add_le_add (ind_mono fun h => h.resolve_right ?_) le_rfl
    rintro ⟨kid, y, -, a, b, -⟩
    cases a.symm.trans b
  · refine (e fun v' => ind (hit ∨ Hit F w v v') + #(waiting F w v') * (1 / 2 ^ 256)).trans_le ?_
    let A : Finset S.Kid := {kid ∈ waiting F w v | kid.1 = rid}
    let B : Finset S.Kid := {kid ∈ waiting F w v | ¬ kid.1 = rid}
    have split : #A + #B = #(waiting F w v) := card_filter_add_card_filter_not _
    have rest (y : Rho × Pair) : waiting F w (update v rid (some y)) = B := by
      ext kid
      by_cases c : kid.1 = rid <;> simp [waiting, B, c, update_of_ne]
    calc _ ≤ mean (unif Rho) fun rho => ind (rho ∈ (A.image (·.2.1) : _root_.Set Rho)) + (ind hit + #B * (1 / 2 ^ 256)) := by
          refine mean_mono _ fun rho _ => mean_le _ fun s _ => ?_
          rw [rest, ← add_assoc, add_comm (ind _) (ind hit)]
          refine add_le_add ((ind_or_le _ _).trans (add_le_add le_rfl (ind_mono ?_))) le_rfl
          rintro ⟨kid, y, a, b, c, e⟩
          have here : kid.1 = rid := by
            by_contra n
            rw [update_of_ne n] at c; cases b.symm.trans c
          rw [here, update_self] at c
          obtain rfl := Option.some.inj c
          exact mem_coe.2 (mem_image.2 ⟨kid, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, a, b⟩, here⟩, e.symm⟩)
      _ ≤ #A / 2 ^ 256 + (ind hit + #B * (1 / 2 ^ 256)) := by
          rw [mean_add_const, ← card_rho]
          exact add_le_add (mean_unif_set _ _ (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast card_image_le)) le_rfl
      _ = _ := by rw [← split, Nat.cast_add, add_mul, mul_one_div (#A : ℝ≥0∞), add_left_comm]

theorem low_key (k : ℕ) (y : Lodged Z) (z : Ground F) : mean (low F none k (.inr y) z) (fun r => worth F r.2) ≤
    worth F z + if z.1.1.1.2 y.1.1 = none then 1 / 2 ^ 256 else 0 := by
  obtain ⟨d, w, hit⟩ := z
  obtain ⟨kid, x⟩ := y
  simp only [low, Family.call, mean_map, worth]
  refine mean_le _ fun r _ => ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have sub : waiting F (update w kid (some r.2)) d.1.1.2 ⊆ if d.1.1.2 kid.1 = none then insert kid (waiting F w d.1.1.2)
      else waiting F w d.1.1.2 := by
    intro j hj
    by_cases e : j = kid
    · subst e
      simp [(mem_filter.1 hj).2.2]
    · have : j ∈ waiting F w d.1.1.2 := by simpa [waiting, update_of_ne e] using hj
      split <;> simp [this]
  split <;> rename_i e
  · rw [if_pos e] at sub
    rw [← add_one_mul]
    gcongr
    exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
  · rw [if_neg e] at sub
    rw [add_zero]
    gcongr

theorem eng_step (k : ℕ) (c : S.E.Call) (u : Upper S × Ground F) :
    mean (eng (low F none k) c u) (fun r => worth F r.2.2) ≤ worth F u.2 := by
  obtain ⟨u, z⟩ := u
  rw [eng, under_upper, mean_map]
  exact mean_lawWith_le_potential (Ψ := worth F) (low_ask F k) _ z
theorem mid_step (k : ℕ) (c : Below Z P B) (u : φ × Upper S × Ground F) :
    mean (mid (low F none k) Φ c u) (fun r => worth F r.2.2.2) ≤ worth F u.2.2 + c.isRight.toNat * (1 / 2 ^ 256) := by
  obtain ⟨f, u, z⟩ := u
  rcases c with c | ⟨kid, key, x⟩
  · rw [mid_up, mean_map]
    exact (mean_lawWith_le_potential (Ψ := fun u : Upper S × Ground F => worth F u.2) (eng_step F k) _ (u, z)).trans le_self_add
  · rw [mid_key, mean_map]
    refine (low_key F k _ z).trans (add_le_add le_rfl ?_)
    split <;> simp

theorem atop_quiet (C : Finset G.H) (x : Act Z P B) (m : S.Memory × Unit) (h : ∀ kid y, x ≠ .under kid y) :
    (atop RB C x m).Calls Sum.isRight 0 := by
  cases x with
  | under kid y => exact absurd rfl (h kid y)
  | setup | admit | hash | draw | start => exact (Prog.Calls.call_zero rfl _).map
  | clock i n =>
    simp only [atop, parties]
    cases (m.1.runs i)[n]?
    exacts [trivial, (Prog.Calls.call_zero rfl _).map]
  | join | round =>
    simp only [atop, parties, host]
    split
    exacts [(Prog.Calls.call_zero rfl _).map, trivial]
  | verdict =>
    simp only [atop, parties, host]
    split
    · refine Prog.Calls.bind_le (.call_zero rfl 0) (fun _ => Prog.Calls.bind_le (b := 0) (.call_zero rfl 0) (fun a => ?_) le_rfl) le_rfl
      cases a <;> trivial
    · trivial

theorem left_step (C : Finset G.H) (k : ℕ) (x : Act Z P B) (u : Left φ F) (K : Kept u.1.1 u.2.2.2.1.1) :
    mean (left Φ C F none k x u) (fun r => worth F r.2.2.2.2) ≤ worth F u.2.2.2 + (Act.oracles x).toNat * (1 / 2 ^ 256) := by
  obtain ⟨⟨m, _⟩, f, u, z⟩ := u
  simp only [left, under.eq_1 (mid (low F none k) Φ), mean_map]
  by_cases h : ∀ kid y, x ≠ .under kid y
  · have := mean_lawWith_le_calls (Ψ := fun u : φ × Upper S × Ground F => worth F u.2.2) (δ := 1 / 2 ^ 256) (Inv := fun _ _ => True)
      (c := fun _ => false) (n := 0) (fun _ _ _ _ _ _ _ => trivial) (fun c u _ _ _ => mid_step F Φ k c u)
      (atop_quiet C x (m, ()) h).law (Prog.Calls.none _ _).law (s := (f, u, z)) trivial
    exact this.trans (add_le_add le_rfl (by simp))
  · push Not at h
    obtain ⟨kid, y, rfl⟩ := h
    simp only [atop, parties]
    split
    · rename_i takes
      simp only [mean_lawWith_map, lawWith_call, mid_key, mean_map]
      refine (low_key F k ⟨kid, _, _, y⟩ z).trans (add_le_add le_rfl ?_)
      obtain ⟨a, -⟩ | ⟨⟨i, hi⟩, -⟩ := taken_cases (P := P) (B := B) takes
      · split <;> simp [a]
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
        obtain ⟨_, κ, -, hκ, -⟩ := K.keys i kid p hp
        rw [if_neg (by simp [show z.1.1.1.2 kid.1 = some κ from hκ])]
        exact zero_le
    · exact (mean_lawWith_pure _ _ _ _).trans_le le_self_add

theorem hit_rare {C : Finset G.H} {k : ℕ} {f : φ} (first : Good F ∅ (Left.start F f))
    (stays : ∀ (x : Act Z P B) (u : Left φ F) N, Good F N u →
      ∀ r ∈ (left Φ C F none k x u).support, Good F (N ∪ (Act.taken x r.1).toFinset) r.2)
    {α : Type} {A : Prog (Act Z P B) (Act.Ans RB) α} {q : ℕ} (hq : A.Calls Act.oracles q) :
    mean (lawWith (left Φ C F none k) A (Left.start F f)) (fun r => ind r.2.2.2.2.2.2) ≤ q / 2 ^ 256 := by
  have := mean_lawWith_le_calls (Ψ := fun u : Left φ F => worth F u.2.2.2) (δ := 1 / 2 ^ 256) (Inv := fun _ u => ∃ N, Good F N u)
    (c := fun _ => false) (n := 0) (fun x u _ _ ⟨N, h⟩ r hr => ⟨_, stays x u N h r hr⟩)
    (fun x u _ _ ⟨_, h⟩ => left_step F Φ C k x u h.2) hq.law (Prog.Calls.none _ _).law (s := Left.start F f) ⟨_, first⟩
  refine (mean_mono _ fun r _ => le_self_add).trans (this.trans_eq ?_)
  simp [worth, waiting, Left.start, ind, div_eq_mul_inv]
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
