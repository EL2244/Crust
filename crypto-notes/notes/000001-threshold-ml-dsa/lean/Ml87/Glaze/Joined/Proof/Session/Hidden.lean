import Ml87.Glaze.Joined.Proof.Session.Late
import Ml87.Glaze.Joined.Proof.Session.HiddenOnce
import Ml87.Glaze.Joined.Proof.Session.HiddenTable
-- A copy of `Glaze.Joined.Proof.Session.Hidden` at the constants of ML-DSA-87.
/-! # Sessions: hidden seeds and keys are rarely met -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

/-- The chance of one value of 32 bytes. -/
def guessed : ℝ≥0∞ := (Fintype.card B32 : ℝ≥0∞)⁻¹
theorem guessed_eq : guessed = (2 ^ 256)⁻¹ := by
  have : Fintype.card B32 = 256 ^ 32 := by simp [B32]
  rw [guessed, this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
/-- The union bound over a set. -/
theorem mean_exists_le {ι α : Type} (p : PMF α) (T : Set ι) (E : ι → α → Prop) (h : ∀ i ∈ T, mean p (fun a => ind (E i a)) ≤ guessed) :
    mean p (fun a => ind (∃ i ∈ T, E i a)) ≤ T.encard * guessed := by
  rcases T.finite_or_infinite with f | f
  · lift T to Finset ι using f
    refine (mean_ind_exists_le T p E).trans ((sum_le_sum h).trans ?_)
    rw [sum_const, nsmul_eq_mul, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  · rw [f.encard_eq, ENat.toENNReal_top, ENNReal.top_mul (by simp [guessed_eq])]; exact le_top
theorem one_guess (y : B32) : mean (Common.unif B32) (fun x => ind (x = y)) ≤ guessed := by rw [mean_ind_eq, unif_apply, guessed]
theorem mean_mem_le (S : Set B32) : mean (Common.unif B32) (fun x => ind (x ∈ S)) ≤ S.encard * guessed :=
  le_trans (mean_ind_mono _ fun x _ h => ⟨x, h, rfl⟩) (mean_exists_le _ S (fun y x => x = y) fun y _ => one_guess y)

variable {Γ : Setting} (U : PieceSet Γ.ρ)
/-- One key falls in a set that does not depend on it. -/
theorem mean_key_le (i l : Party Γ.ρ) (S : Keys Γ → Set B32) (h : ∀ K v, S (update K i (update (K i) l v)) = S K) {k : ℕ∞}
    (hk : ∀ K, (S K).encard ≤ k) : mean (Common.unif (Keys Γ)) (fun K => ind (K i l ∈ S K)) ≤ k * guessed := by
  have := mean_unif_swap (A := Keys Γ) (B := B32) (fun x => (update x.1 i (update (x.1 i) l x.2), x.1 i l)) (fun x => by simp)
    fun x => ind (x.1 i l ∈ S x.1)
  simp only [h, update_self, mean_const] at this
  rw [← this]
  exact mean_le _ fun K _ => (mean_mem_le _).trans (by gcongr; exact hk K)
/-- The pairs of hidden parties. -/
def pairs : Finset (Party Γ.ρ × Party Γ.ρ) := {x ∈ U.1ᶜ ×ˢ U.1ᶜ | x.1 < x.2}
theorem mem_pairs {i l} : (i, l) ∈ pairs U ↔ i < l ∧ i ∉ U.1 ∧ l ∉ U.1 := by simp [pairs, and_comm]
theorem card_pairs (h : Γ.OnLines) : #(pairs U) = Γ.ρ.m.choose 2 ∧ #(pairs U) * Γ.ρ.N ^ 2 ≤ Γ.ρ.m * 2 ^ 12 := by
  have e : #(pairs U) = (Γ.ρ.N - (Γ.ρ.T - 1)).choose 2 := by rw [pairs, card_product_filter_lt, card_compl, U.2, Fintype.card_fin]
  rw [e]
  exact (by decide +kernel : ∀ L ∈ lines, (L.N - (L.T - 1)).choose 2 = L.m.choose 2 ∧ (L.N - (L.T - 1)).choose 2 * L.N ^ 2 ≤ L.m * 2 ^ 12) _ (h.2 0)
theorem lone_le (K : Keys Γ) :
    mean (Common.unif (Keys Γ)) (fun K' => ind ¬ Lone U (mixed U K K')) ≤ (#(pairs U) * Γ.ρ.N ^ 2 : ℕ) * guessed := by
  calc _ ≤ mean (Common.unif (Keys Γ)) fun K' => ind (∃ x ∈ pairs U ×ˢ (univ : Finset (Party Γ.ρ × Party Γ.ρ)),
        K' x.1.1 x.1.2 ∈ {v | x.1 ≠ x.2 ∧ v = mixed U K K' x.2.1 x.2.2}) := mean_ind_mono _ fun K' _ h => by
        simp only [Lone, not_forall] at h
        obtain ⟨i, l, i', l', h1, -, h2, h3, h4, h5⟩ := h
        exact ⟨((i, l), (i', l')), mem_product.2 ⟨(mem_pairs U).2 ⟨h1, h2, h3⟩, mem_univ _⟩, fun e => h5 (Prod.ext_iff.1 e),
          (if_pos ⟨h2, h3⟩).symm.trans h4⟩
    _ ≤ _ := mean_ind_exists_le ..
    _ ≤ ∑ _x ∈ pairs U ×ˢ (univ : Finset (Party Γ.ρ × Party Γ.ρ)), ((1 : ℕ∞) : ℝ≥0∞) * guessed := sum_le_sum fun x _ => by
        refine mean_key_le x.1.1 x.1.2 (fun K' => {v | x.1 ≠ x.2 ∧ v = mixed U K K' x.2.1 x.2.2}) (fun K' v => ?_)
          fun K' => Set.encard_le_one_iff.2 fun _ _ e e' => e.2.trans e'.2.symm
        refine Set.ext fun w => and_congr_right fun ne => Eq.congr_right ?_
        simp only [mixed]; split_ifs
        · by_cases c : x.2.1 = x.1.1
          · rw [c, update_self, update_of_ne fun e => ne (Prod.ext c.symm e.symm)]
          · rw [update_of_ne c]
        · rfl
    _ = _ := by simp [sq]

/-- The seeds in the table under blocks that were not opened, and the keys in the table. -/
def seedsIn (t : Table Γ) (O : Set (Place Γ)) : Set (Place Γ × B32) := {y | y.1 ∉ O ∧ .inl y ∈ guesses t}
def keysIn (t : Table Γ) : Set B32 := {y | .inr y ∈ guesses t}
theorem seedsIn_le {t t' : Table Γ} {F} (h : guesses t' ⊆ guesses t ∪ F) (O) : (seedsIn t' O).encard ≤ (seedsIn t O).encard + F.encard :=
  (Set.encard_le_encard (t := seedsIn t O ∪ Sum.inl ⁻¹' F) fun _ e => (h e.2).imp (⟨e.1, ·⟩) id).trans ((Set.encard_union_le ..).trans
    (add_le_add le_rfl (Set.encard_le_encard_of_injOn (fun _ e => e) Sum.inl_injective.injOn)))
theorem keysIn_le {t t' : Table Γ} {F} (h : guesses t' ⊆ guesses t ∪ F) : (keysIn t').encard ≤ (keysIn t).encard + F.encard :=
  (Set.encard_le_encard (t := keysIn t ∪ Sum.inr ⁻¹' F) fun _ e => h e).trans ((Set.encard_union_le ..).trans
    (add_le_add le_rfl (Set.encard_le_encard_of_injOn (fun _ e => e) Sum.inr_injective.injOn)))
theorem seedsIn_open (t : Table Γ) {O x} (h : x ∉ O) :
    {sd | .inl (x, sd) ∈ guesses t}.encard + (seedsIn t (insert x O)).encard ≤ (seedsIn t O).encard := by
  rw [← (Prod.mk_right_injective x).encard_image, ← Set.encard_union_eq]
  · refine Set.encard_le_encard ?_
    rintro _ (⟨sd, e, rfl⟩ | e)
    exacts [⟨h, e⟩, ⟨fun c => e.1 (.inr c), e.2⟩]
  · exact Set.disjoint_left.2 fun _ ⟨sd, _, e⟩ e' => e'.1 (.inl (e ▸ rfl))

variable (Z : ℝ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat) (j : Party Γ.ρ) (K : Keys Γ)
/-- The cells are tracked, and the seeds of opened blocks are gone. -/
def Gone (O : Set (Place Γ)) (u : (Core U Z × Track Γ) × Laws Γ) : Prop :=
  Tracks u.1.2 u.2 ∧ Finite u.2 ∧ ∀ x ∈ O, u.1.2.law (.seed x) ≠ some ((Common.unif B32).map .seed)
theorem seed_gone (x : Place Γ) (c : Core U Z × Track Γ) :
    Runs (fun _ => True) (fun r => r.2.2.law (.seed x) ≠ some ((Common.unif B32).map .seed)) (celled U Z g N d a (.seed x) c) :=
  Runs.map (Runs.ite (fun _ => ⟨trivial, fun _ e => by cases (update_self (Name.seed x) none c.2.law).symm.trans e⟩) fun e _ => e)
theorem gone_low {O} (x : Low U Z) (hx : ∀ y ∈ O, x ≠ .arm y) (u) (h : Gone U Z O u) :
    ∀ r ∈ (lowLater U Z g N d a x u).support, Gone U Z O r.2 := by
  intro r hr
  refine ⟨low_tracks U Z g N d a x u h.1 r hr, ?_⟩
  obtain ⟨w, hw, rfl⟩ := mem_under.1 hr
  refine ⟨lawWith_inv later_finite _ h.2.1 w hw, fun y hy => ?_⟩
  by_cases c : x = .seed y
  · subst c; exact ((seed_gone U Z g N d a y u.1).law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial w hw).1
  · exact ((seed_celled U Z g N d a y x ⟨hx y hy, c⟩ u.1).law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial w hw).1 ▸ h.2.2 y hy
theorem gone_run {β : Type} {O y} (ok : OpensNew y O) {P : β → Prop} {p : OnLow U Z β} (hp : Runs (Arms U Z y) P p) {u} (h : Gone U Z O u) :
    ∀ r ∈ (lawWith (lowLater U Z g N d a) p u).support, P r.1 ∧ Gone U Z O r.2 :=
  hp.law (fun x u hx => gone_low U Z g N d a x (fun z hz e => by subst e; obtain ⟨S, B, rfl⟩ := hx; exact ok hz) u) h
theorem not_open {y : Inner Γ} (hy : ∀ i id b m e, y ≠ .act i (.open id b m e)) (O) : opened y O = O := by
  rcases y with _ | _ | _ | ⟨i, x⟩
  any_goals rfl
  cases x <;> first | rfl | exact absurd rfl (hy _ _ _ _ _)
theorem gone_step (y : Inner Γ) (O) (R : LaterSt U Z) (ok : OpensNew y O) (h : Gone U Z O R.2) :
    ∀ r ∈ (laterHost U Z g N d a j K y R).support, Gone U Z (opened y O) r.2.2 := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := mem_under.1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
  by_cases op : ∃ i id b m v, y = .act i (.open id b m v)
  · obtain ⟨i, id, b, m, v, rfl⟩ := op
    obtain ⟨f, e, hf⟩ := open_guesses U Z j ((Γ.test U Z).seen d) K i id b m v R.1.1
    rw [e] at hw
    obtain ⟨u, hu, hw⟩ := mem_lawWith_seq.1 hw
    rw [low, lawWith_call] at hu
    have h1 := gone_low U Z g N d a (.seed (id, b, i)) (fun _ _ => nofun) _ h u hu
    refine ((hf u.1).law (fun x u hx => gone_low U Z g N d a x (fun z hz e => by subst e; obtain ⟨S, B, e⟩ := hx; cases e) u)
      ⟨h1.1, h1.2.1, ?_⟩ w hw).2
    rintro _ (rfl | hy)
    · obtain ⟨t, ht, rfl⟩ := mem_under.1 hu
      exact ((seed_gone U Z g N d a _ _).law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial t ht).1
    · exact h1.2.2 _ hy
  · push Not at op
    rw [not_open op]
    exact (gone_run U Z g N d a ok (other_guesses U Z j _ K y op R.1.1) h w hw).2
/-- The potential: the mark, and the chances that a seed or a key in the table is a hidden one. -/
def risk (O : Set (Place Γ)) (s : Sim Γ × Marks) : ℝ≥0∞ :=
  ind s.2.late + (seedsIn s.1.table O).encard * guessed + #(pairs U) * ((keysIn s.1.table).encard * guessed)
theorem risk_step (y : Inner Γ) (O) (R : LaterSt U Z) (ok : OpensNew y O) (h : Gone U Z O R.2) :
    mean (laterHost U Z g N d a j K y R) (fun r => risk U (opened y O) r.2.1) ≤ risk U O R.1 + y.cost * ((1 + #(pairs U)) * guessed) := by
  simp only [laterHost, under.eq_1 _ (mid U Z j _ K), mid, mean_map, mean_lawWith_map]
  by_cases op : ∃ i id b m v, y = .act i (.open id b m v)
  · obtain ⟨i, id, b, m, v, rfl⟩ := op
    obtain ⟨f, e, hf⟩ := open_guesses U Z j ((Γ.test U Z).seen d) K i id b m v R.1.1
    rw [e, mean_lawWith_seq, low, lawWith_call]
    refine le_trans (mean_mono _ fun u _ => mean_le _ (c := ind (u.1 ∈ {sd | Sum.inl ((id, b, i), sd) ∈ guesses R.1.1.table}) +
      risk U (insert (id, b, i) O) R.1) fun w hw => ?_) (le_trans ?_ le_self_add)
    · obtain ⟨e1, e2⟩ := ((hf u.1).law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial w hw).1
      simp only [risk, ← add_assoc, opened]
      gcongr
      · exact (ind_or_le ..).trans (by rw [add_comm, e1, touched_iff]; rfl)
      · exact fun x hx => ⟨hx.1, (e2 hx.2).resolve_left fun e => hx.1 (.inl (by cases e; rfl))⟩
      · exact fun x hx => (e2 hx).resolve_left nofun
    · rw [mean_add_const, low_later_plain U Z g N d a (.seed (id, b, i)) h.1 fun sd _ =>
        ind (sd ∈ {sd | Sum.inl ((id, b, i), sd) ∈ guesses R.1.1.table})]
      simp only [under, plain, mean_map, mean_lawWith_map, mean_lawWith_sample, risk, ← add_assoc]
      rw [add_comm _ (ind _), add_assoc (ind _)]
      gcongr
      refine (add_le_add (mean_mem_le _) le_rfl).trans ?_
      rw [← add_mul, ← ENat.toENNReal_add]; gcongr; exact seedsIn_open _ ok
  · push Not at op
    refine mean_le _ fun w hw => ?_
    have e := (gone_run U Z g N d a ok (other_guesses U Z j _ K y op R.1.1) h w hw).1
    have e1 : ((seedsIn w.1.2.table O).encard : ℝ≥0∞) ≤ (seedsIn R.1.1.table O).encard + y.cost := by
      exact_mod_cast (seedsIn_le e O).trans (add_le_add le_rfl (added_le K y))
    have e2 : ((keysIn w.1.2.table).encard : ℝ≥0∞) ≤ (keysIn R.1.1.table).encard + y.cost := by
      exact_mod_cast (keysIn_le e).trans (add_le_add le_rfl (added_le K y))
    simp only [risk, not_open op, late_other _ _ _ y op]
    refine (add_le_add (add_le_add le_rfl (mul_le_mul_left e1 _)) (mul_le_mul_right (mul_le_mul_left e2 _) _)).trans_eq ?_
    ring
theorem risk_last (O) (R : LaterSt U Z) (h : Gone U Z O R.2) :
    mean (drawnFrom R.2.2) (fun st => mean (Common.unif (Keys Γ)) fun K' => ind (Hit U Z K' (R.1, R.2.1, st))) ≤ risk U O R.1 := by
  refine le_trans (mean_mono _ fun st _ => mean_mono _ fun K' _ => (ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..))) ?_
  simp only [mean_add, mean_const, risk, ← add_assoc]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · refine le_trans (mean_ind_mono _ fun st _ ⟨id, b, i, sd, _, h1, h2, h3⟩ => ?_) (mean_exists_le _ (seedsIn R.1.1.table O)
      (fun y st => R.2.1.2.law (.seed y.1) = some ((Common.unif B32).map .seed) ∧ st (.seed y.1) = some (.seed y.2)) fun y _ => ?_)
    · by_cases c : R.2.1.2.law (.seed y.1) = some ((Common.unif B32).map .seed)
      · simp only [c, true_and]
        rw [mean_filled h.2.1 (h.1 _ _ c) fun o => ind (o = some (.seed y.2)), mean_map]
        simp only [Option.some.injEq, Cell.seed.injEq]
        exact one_guess _
      · simp [c]
    · exact ⟨((id, b, i), sd), ⟨fun c => h.2.2 _ c h2, touched_iff.1 h3⟩, h2, h1⟩
  · calc _ ≤ mean (Common.unif (Keys Γ)) fun K' => ind (∃ x ∈ pairs U, K' x.1 x.2 ∈ keysIn R.1.1.table) :=
          mean_ind_mono _ fun K' _ ⟨i, l, lab, h1, h2, h3, h4⟩ => ⟨(i, l), (mem_pairs U).2 ⟨h1, h2, h3⟩, _, h4, rfl⟩
      _ ≤ _ := mean_ind_exists_le ..
      _ ≤ ∑ _x ∈ pairs U, (keysIn R.1.1.table).encard * guessed :=
          sum_le_sum fun x _ => mean_key_le x.1 x.2 (fun _ => keysIn R.1.1.table) (fun _ _ => rfl) fun _ => le_rfl
      _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Hidden seeds and keys are rarely met.** -/
theorem hidden : Hidden := fun Γ n U B fits cheap g j d a K => by
  obtain ⟨e1, e2⟩ := card_pairs U fits.lines
  have h1 := mean_le_abides (h := laterHost U n.Z g n.counts d a j K) (Inv := fun O R => Gone U n.Z O R.2) (Ψ := fun O R => risk U O R.1)
    (φ := fun r => mean (drawnFrom r.2.2.2) fun st => mean (Common.unif (Keys Γ)) fun K' => ind (Hit U n.Z K' (r.2.1, r.2.2.1, st)))
    (gone_step U n.Z g n.counts d a j K) (risk_step U n.Z g n.counts d a j K) (fun _ => risk_last U n.Z)
    (abides_outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) (cheap ..) (s := later₀ U n.Z)
    ⟨nofun, finite_none, fun _ e => e.elim⟩
  have h0 : risk U ∅ (later₀ U n.Z).1 = 0 := by
    have e : guesses (later₀ U n.Z).1.1.table = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h rfl
    simp only [risk, seedsIn, keysIn, e]; simp [later₀]
  rw [h0, zero_add, ← now_later U n.Z g n.counts d a j K _ fun _ s c st =>
    mean (Common.unif (Keys Γ)) fun K' => ind (Hit U n.Z K' (s, c, st)), mean_comm] at h1
  rw [mean_add]
  refine (add_le_add h1 ((lone_le U K).trans (mul_le_mul_left (Nat.cast_le.2 (e2.trans (Nat.mul_le_mul_left _
    (show 2 ^ 12 ≤ n.calls by simp only [Numbers.calls]; omega)))) _))).trans_eq ?_
  rw [e1, guessed_eq, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv,
    show ((Γ.ρ.m : ℝ) + 1 + Γ.ρ.m.choose 2) * n.calls = ((Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls : ℕ) by push_cast; rfl,
    ENNReal.ofReal_natCast]
  push_cast; ring

end Glaze.Game.Joined.Sess
