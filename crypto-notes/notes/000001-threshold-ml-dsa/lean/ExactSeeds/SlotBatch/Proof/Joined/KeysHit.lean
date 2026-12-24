import ExactSeeds.SlotBatch.Proof.Joined.KeysShape
/-! # Many keys: a seed is seldom drawn under which an oracle was called before -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open Prep.Key (generating)
open scoped ENNReal

namespace Early
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
abbrev Seeds (S : Suite Γ G) := S.E.Dg → Option (Rho × Pair)
/-- A test of the seeds after a step reads the old seeds, or these with one new uniform seed. -/
def Step (v : Seeds S) (m : (Seeds S → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  (∀ ψ, m ψ = ψ v) ∨ ∃ rid, v rid = none ∧ ∀ ψ, m ψ = mean (unif Rho) fun rho => mean Stock.key fun s => ψ (update v rid (some (rho, s)))

section Oracle
variable {τ : Type} (g : (z : S.E.Hash) → τ → PMF (SeedEngine.Setting.Hash.Ans S.E z × τ))
theorem generating_step (c : Prep.Key.Ask S.E) (s : S.E.Func) (v : Seeds S) (T : τ) :
    Step v fun ψ => mean (lawWith g (generating S.π.matching S.K.reading S.K.expandA c (s, v)) T) fun r => ψ r.1.2.2 := by
  have keep {α β : Type} (p : Prog S.E.Hash (SeedEngine.Setting.Hash.Ans S.E) α) (f : α → β × Prep.Key.State S.E)
      (e : ∀ a, (f a).2.2 = v) (ψ : Seeds S → ℝ≥0∞) :
      mean (lawWith g (f <$> p) T) (fun r => ψ r.1.2.2) = ψ v := by
    simp only [mean_lawWith_map, e, mean_const]
  cases c with
  | hash | fix | points | go => exact .inl (keep _ _ fun _ => rfl)
  | look | take | judge => exact .inl fun ψ => mean_lawWith_pure _ _ _ _
  | draw rid =>
    simp only [generating]
    split
    · cases e : v rid with
      | none => exact .inr ⟨rid, e, fun ψ => by simp only [Option.elim, bind_assoc, pure_bind, mean_lawWith_sample_seq, mean_lawWith_pure]⟩
      | some y => exact .inl fun ψ => by simp only [Option.elim, pure_bind, mean_lawWith_pure, ← e, update_eq_self]
    · exact .inl fun ψ => mean_lawWith_pure _ _ _ _
  | spoil rid =>
    simp only [generating]
    split
    · split
      · cases e : v rid with
        | none =>
          exact .inr ⟨rid, e, fun ψ => by simp only [Option.elim, bind_assoc, pure_bind, mean_lawWith_sample_seq, mean_lawWith_pure]⟩
        | some y => exact .inl fun ψ => by simp only [Option.elim, pure_bind, mean_lawWith_pure, ← e, update_eq_self]
      · exact .inl fun ψ => mean_lawWith_pure _ _ _ _
    · exact .inl fun ψ => mean_lawWith_pure _ _ _ _

theorem under_step (k : ℕ) (c : Ask S) (d : Desk S × τ) :
    Step d.1.1.2 fun ψ => mean (under g (stepWith none k) c d) fun r => ψ r.2.1.1.2 := by
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  rcases c with c | c
  · exact .inl fun ψ => by simp only [under, mean_map, stepWith, mean_lawWith_map, mean_const]
  · have q := generating_step g c s v T
    simp only [under, mean_map, stepWith]
    split
    · rename_i h
      have e : (if l.length = k then update v h.choose none else v) = v := by
        split
        · exact update_eq_self_iff.2 h.choose_spec.2.1.symm
        · rfl
      simpa only [e, mean_lawWith_map] using q
    · simpa only [mean_lawWith_map] using q
end Oracle
theorem base_step (k : ℕ) (c : Ask S) (d : Desk S × Tape S) :
    Step d.1.1.2 fun ψ => mean (base none k c d) fun r => ψ r.2.1.1.2 := under_step _ k c d

variable (F : Family S)
/-- The keys with a world and with no seed drawn for their name. -/
def waiting (w : F.All) (v : Seeds S) : Finset S.Kid := {kid | w kid ≠ none ∧ v kid.1 = none}
def worth (z : Ground F) : ℝ≥0∞ := ind z.2.2 + #(waiting F z.2.1 z.1.1.1.2) * (1 / 2 ^ 256)

theorem card_rho : (Fintype.card Rho : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card Rho = 256 ^ 32 := by simp [Rho]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

theorem low_ask (k : ℕ) (c : Ask S) (z : Ground F) : mean (low F none k (.inl c) z) (fun r => worth F r.2) ≤ worth F z := by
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

theorem low_key (k : ℕ) (y : Under S) (z : Ground F) : mean (low F none k (.inr y) z) (fun r => worth F r.2) ≤
    worth F z + if z.1.1.1.2 y.1.1 = none then 1 / 2 ^ 256 else 0 := by
  obtain ⟨d, w, hit⟩ := z
  obtain ⟨kid, key, x⟩ := y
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

theorem down_step (k : ℕ) (c : S.Down) (u : Upper S × Ground F) :
    mean (under (low F none k) upper c u) (fun r => worth F r.2.2) ≤ worth F u.2 + c.isRight.toNat * (1 / 2 ^ 256) := by
  obtain ⟨u, z⟩ := u
  rcases c with c | y
  · rw [under_upper, mean_map]
    exact (mean_lawWith_le_potential (Ψ := worth F) (low_ask F k) _ z).trans le_self_add
  · rw [under_upper_key, mean_map]
    refine (low_key F k y z).trans (add_le_add le_rfl ?_)
    split <;> simp

theorem parties_quiet (C : Finset G.H) (x : S.Calls) (m : S.Memory × Unit) (h : ∀ kid y, x ≠ .inr (.under kid y)) :
    (parties C x m).Calls Sum.isRight 0 := by
  rcases x with z | x
  · exact (Prog.Calls.call_zero rfl _).map
  cases x with
  | under kid y => exact absurd rfl (h kid y)
  | fix | draw | start => exact (Prog.Calls.call_zero rfl _).map
  | join | round =>
    simp only [parties, host]
    split
    exacts [(Prog.Calls.call_zero rfl _).map, trivial]
  | verdict =>
    simp only [parties, host]
    split
    · refine Prog.Calls.bind_le (.call_zero rfl 0) (fun _ => Prog.Calls.bind_le (b := 0) (.call_zero rfl 0) (fun a => ?_) le_rfl) le_rfl
      cases a <;> trivial
    · trivial

theorem left_step (C : Finset G.H) (k : ℕ) (x : S.Calls) (u : Left F) (K : Kept u.1.1 u.2.2.1.1) :
    mean (left F C none k x u) (fun r => worth F r.2.2.2) ≤ worth F u.2.2 + (onKeys Sum.isLeft x).toNat * (1 / 2 ^ 256) := by
  obtain ⟨⟨m, _⟩, u, z⟩ := u
  simp only [left, under.eq_1 (under (low F none k) upper), mean_map]
  by_cases h : ∀ kid y, x ≠ .inr (.under kid y)
  · have := mean_lawWith_le_calls (Ψ := fun u : Upper S × Ground F => worth F u.2) (δ := 1 / 2 ^ 256) (Inv := fun _ _ => True)
      (c := fun _ => false) (n := 0) (fun _ _ _ _ _ _ _ => trivial) (fun c u _ _ _ => down_step F k c u)
      (parties_quiet C x (m, ()) h).law (Prog.Calls.none _ _).law (s := (u, z)) trivial
    exact this.trans (add_le_add le_rfl (by simp))
  · push Not at h
    obtain ⟨kid, y, rfl⟩ := h
    simp only [parties, host]
    split
    · rename_i takes
      simp only [mean_lawWith_map, lawWith_call, under_upper_key, mean_map]
      refine (low_key F k ⟨kid, _, y⟩ z).trans (add_le_add le_rfl ?_)
      rcases y with y | y
      · split <;> simp [onKeys]
      · have : ∃ i, m.keys i kid ≠ none := by
          simp only [Memory.Takes] at takes
          cases e : y.party with
          | none => rw [e] at takes; exact takes.imp fun _ h => h.2
          | some i => rw [e] at takes; exact ⟨i, takes⟩
        obtain ⟨i, hi⟩ := this
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
        obtain ⟨_, κ, -, hκ, -⟩ := K.keys i kid p hp
        rw [if_neg (by simp [show z.1.1.1.2 kid.1 = some κ from hκ])]
        exact zero_le
    · exact (mean_lawWith_pure _ _ _ _).trans_le le_self_add
end Early

theorem hitRare_of (good : GoodStays) : HitRare := by
  intro Γ G S E C k' f g F k α B q hq
  obtain ⟨first, stays⟩ := good Γ G S E C k' f g F none k
  have := mean_lawWith_le_calls (Ψ := fun u : Left F => Early.worth F u.2.2) (δ := 1 / 2 ^ 256) (Inv := fun _ u => ∃ N, Good F N u)
    (c := fun _ => false) (n := 0) (fun x u _ _ ⟨N, h⟩ r hr => ⟨_, stays x u N h r hr⟩)
    (fun x u _ _ ⟨_, h⟩ => Early.left_step F C k x u h.2) hq.law (Prog.Calls.none _ _).law (s := Left.start F) ⟨_, first⟩
  refine (mean_mono _ fun r _ => le_self_add).trans (this.trans_eq ?_)
  simp [Early.worth, Early.waiting, Left.start, ind, div_eq_mul_inv]
end ExactSeeds.SlotBatch.Joined.Proof.Keys
