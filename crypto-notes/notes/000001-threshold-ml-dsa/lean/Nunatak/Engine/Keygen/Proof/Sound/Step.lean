import Nunatak.Engine.Keygen.Proof.Sound.History
import Nunatak.Engine.Keygen.Proof.Sound.Count
/-! # One step of an honest party under the game's answers

The answers of the game to an honest party keep the tables growing and explain the party's step. Along the step the
potential rises by at most the cost of each call of an oracle, which the budget `B` sums. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb : Type} [Fintype Yb] [Nonempty Yb]

/-- No outer calls. -/
abbrev NoOuter : Empty → Type := fun e => e.elim
/-- The oracles, drawn as they are asked, below a game with no outer calls. -/
def base : (x : Call G κ ⊕ Empty) → Table G κ → PMF (Two Call.Reply NoOuter x × Table G κ)
  | .inl x, T => ro Call.law x T
  | .inr e, _ => e.elim
theorem base_oracle (x : Call G κ) (T : Table G κ) : lawWith base (oracle (RX := NoOuter) x) T = ro Call.law x T :=
  lawWith_call base (.inl x) T

theorem mean_lookup {N : Type} [inst : DecidableEq N] (L : N → Option (Yb × KRec G)) (x : N) (T : Table G κ) (φ) :
    mean (lawWith base (lookupRec L x) T) φ =
      (L x).elim (mean (unif (Yb × KRec G)) fun v => φ ((v, update L x (some v)), T)) fun v => φ ((v, L), T) := by
  obtain rfl : inst = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  unfold lookupRec
  cases L x with
  | none => simp only [mean_lawWith_sample_seq, mean_lawWith_pure, Option.elim]
  | some v => simp only [mean_lawWith_pure, Option.elim]
theorem mem_lookup {N : Type} {L : N → Option (Yb × KRec G)} {x : N} {T : Table G κ} {r}
    (h : r ∈ (lawWith base (lookupRec L x) T).support) :
    r.2 = T ∧ r.1.2 x = some r.1.1 ∧ ∀ y v, L y = some v → r.1.2 y = some v := by
  unfold lookupRec at h
  split at h
  next v e => obtain rfl := mem_lawWith_pure.1 h; exact ⟨rfl, e, fun _ _ e => e⟩
  next e =>
    obtain ⟨⟨v, T'⟩, h1, h2⟩ := mem_lawWith_seq.1 h
    obtain rfl := mem_lawWith_pure.1 h2
    refine ⟨(mem_lawWith_sample.1 h1).2, by simp, fun y w e' => ?_⟩
    have : y ≠ x := fun e'' => by rw [e'', e] at e'; cases e'
    simp [update_of_ne this, e']

variable {F : Str32 → Name → Yb × KRec G} {c : Party}
theorem Grows.refl (a : Tables G Yb × Table G κ) : Grows a a := ⟨fun _ _ e => e, fun _ _ _ e => e⟩
theorem Grows.trans (a b d : Tables G Yb × Table G κ) (h : Grows a b) (h' : Grows b d) : Grows a d :=
  ⟨fun x y e => h'.1 x y (h.1 x y e), fun s x y e => h'.2 s x y (h.2 s x y e)⟩
theorem ro_grows {x : Call G κ} {T : Table G κ} {r} (h : r ∈ (ro Call.law x T).support) :
    r.2 x = some r.1 ∧ ∀ y v, T y = some v → r.2 y = some v := by
  obtain ⟨h1, h2⟩ := mem_ro _ h
  rw [h1]
  refine ⟨update_self .., fun y v e => ?_⟩
  by_cases ey : y = x
  · subst ey; rw [update_self, h2 v e]
  · rw [update_of_ne ey, e]
theorem mem_vals {k : Str32} {s : Str64} {x : Name} {tb : Tables G Yb} {T : Table G κ} {r}
    (h : r ∈ (lawWith base (valsRec (κ := κ) (RX := NoOuter) F .random k s x tb) T).support) :
    r.2 = T ∧ r.1.2.2 s x = some r.1.1 ∧ Grows (tb, T) (r.1.2, r.2) := by
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 h
  obtain ⟨h1, h2, h3⟩ := mem_lookup hu
  refine ⟨h1, by simpa using h2, fun y v e => h1 ▸ e, fun s' y v e => ?_⟩
  by_cases es : s' = s
  · subst es; simpa using h3 y v e
  · simpa [update_of_ne es] using e
theorem Φ_vals {vs : List (View G κ Yb)} {j : ℕ} (hj : j < vs.length) (v : View G κ Yb) (k : Str32) (s : Str64) (x : Name)
    (tb : Tables G Yb) (T : Table G κ) :
    mean (lawWith base (valsRec (κ := κ) (RX := NoOuter) F .random k s x tb) T)
      (fun r => Φ F c (vs.set j { v with vals := r.1.2.2 }) r.2) ≤ Φ F c (vs.set j { v with vals := tb.2 }) T := by
  unfold valsRec
  rw [mean_lawWith_map, mean_lookup]
  rcases e : tb.2 s x with _ | y
  · have := Φ_draw (F := F) (c := c) (T := T) (List.getElem?_set_self (a := { v with vals := tb.2 }) hj) s x e
    simpa only [List.set_set, Option.elim] using this
  · simp only [Option.elim, update_eq_self, le_refl]

/-- The game's answers to honest party `i` of the run `r`, on the run's tables and the oracles' table. -/
def ans (F : Str32 → Name → Yb × KRec G) (c : Party) (r : Run G κ Yb) (i : Party) (x : PCall G κ)
    (u : Tables G Yb × Table G κ) : PMF (x.Reply × Tables G Yb × Table G κ) :=
  under base (answer (RX := NoOuter) F c .sim r i) x u
theorem mem_ans {r : Run G κ Yb} {i : Party} (x : PCall G κ) (u : Tables G Yb × Table G κ) :
    ∀ o ∈ (ans F c r i x u).support, (Grows u o.2 ∧ allowed F c r.coins i o.2.1.2 o.2.2 x o.1) ∧
      Tab.size o.2.2 ≤ Tab.size u.2 + (1 * (isOracle x).toNat : ℕ) := by
  intro o ho
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  cases x with
  | oracle x =>
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
    rw [base_oracle] at hb
    exact ⟨⟨⟨(ro_grows hb).2, fun _ _ _ e => e⟩, (ro_grows hb).1⟩, ro_size _ hb⟩
  | keypair j => obtain rfl := mem_lawWith_pure.1 ha; exact ⟨⟨Grows.refl _, trivial⟩, le_self_add⟩
  | encaps j ek => obtain rfl := mem_lawWith_pure.1 ha; exact ⟨⟨Grows.refl _, fun h => if_neg h⟩, le_self_add⟩
  | decaps j ct =>
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
    by_cases h : third i j = c
    · rw [if_pos h] at hb; obtain rfl := mem_lawWith_pure.1 hb; exact ⟨⟨Grows.refl _, fun h' => absurd h h'⟩, le_self_add⟩
    · rw [if_neg h] at hb; obtain rfl := mem_lawWith_pure.1 hb; exact ⟨⟨Grows.refl _, fun _ => rfl⟩, le_self_add⟩
  | derive p ss s =>
    by_cases h : p = c
    · simp only [answer, if_pos h] at ha
      obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_lawWith_map.1 hb
      obtain ⟨h1, -⟩ := mem_lookup hb'
      exact ⟨⟨⟨fun y v e => h1 ▸ e, fun _ _ _ e => e⟩, fun h' => absurd h h'⟩, h1 ▸ le_self_add⟩
    · simp only [answer, if_neg h] at ha
      obtain rfl := mem_lawWith_pure.1 ha; exact ⟨⟨Grows.refl _, fun _ => rfl⟩, le_self_add⟩
  | seed p k s =>
    by_cases h : p = c
    · simp only [answer, if_pos h] at ha
      obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
      obtain ⟨h1, h2, h3⟩ := mem_vals hb
      exact ⟨⟨h3, (if_pos h).mpr ⟨_, h2, rfl⟩⟩, h1 ▸ le_self_add⟩
    · simp only [answer, if_neg h] at ha
      obtain rfl := mem_lawWith_pure.1 ha; exact ⟨⟨Grows.refl _, (if_neg h).mpr rfl⟩, le_self_add⟩

/-- The cost of one call on tables of at most `m` points. -/
def cost (G : FieldQ) (m : ℕ) : ℝ≥0∞ := ε G + (6 * m : ℕ) / 2 ^ 512
/-- The cost of the last `x` of `t` calls. -/
def B (G : FieldQ) (t x : ℕ) : ℝ≥0∞ := ∑ j ∈ range x, cost G (t - (j + 1))
theorem B_mono {t x y : ℕ} (h : x ≤ y) : B G t x ≤ B G t y := sum_le_sum_of_subset (range_subset_range.2 h)
theorem B_step {t x y : ℕ} (h : y < x) : cost G (t - x) + B G t y ≤ B G t x := by
  obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  rw [B, B, sum_range_succ, add_comm]
  exact add_le_add_left (B_mono (by omega)) _
theorem size_le {T : Table G κ} {a t : ℕ} (h : Tab.size T + a ≤ t) {x : ℕ} (l : x ≤ a) : Tab.size T ≤ (t - x : ℕ) := by
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top t) (le_self_add.trans h))
  rw [← hb] at h ⊢
  norm_cast at h ⊢
  omega

theorem Φ_ans (hE : 2 ^ 16 < Fintype.card G.E) {vs : List (View G κ Yb)} {j : ℕ} (hj : j < vs.length) (v : View G κ Yb)
    {r : Run G κ Yb} {i : Party} (x : PCall G κ) (u : Tables G Yb × Table G κ) {m : ℕ} (hm : Tab.size u.2 ≤ m) :
    mean (ans F c r i x u) (fun o => Φ F c (vs.set j { v with vals := o.2.1.2 }) o.2.2) ≤
      Φ F c (vs.set j { v with vals := u.1.2 }) u.2 + (isOracle x).toNat * cost G m := by
  rw [ans, under, mean_map]
  cases x with
  | oracle x =>
    simp only [answer, mean_lawWith_map, base_oracle, isOracle, Bool.toNat_true, Nat.cast_one, one_mul]
    exact Φ_oracle hE hm x
  | keypair j => exact (mean_lawWith_pure _ _ _ _).le.trans le_self_add
  | encaps j ek => exact (mean_lawWith_pure _ _ _ _).le.trans le_self_add
  | decaps j ct =>
    simp only [answer, mean_lawWith_map]
    split_ifs <;> exact (mean_lawWith_pure _ _ _ _).le.trans le_self_add
  | derive p ss s =>
    simp only [answer]
    split_ifs
    · simp only [Mode.sim, pairRec, mean_lawWith_map]
      exact mean_le _ fun b hb => le_trans ((mem_lookup hb).1 ▸ le_rfl) le_self_add
    · exact (mean_lawWith_pure _ _ _ _).le.trans le_self_add
  | seed p k s =>
    simp only [answer]
    split_ifs
    · simp only [Mode.sim, mean_lawWith_map]
      exact (Φ_vals hj v k s _ u.1 u.2).trans le_self_add
    · exact (mean_lawWith_pure _ _ _ _).le.trans le_self_add

/-- **Along a step** of at most `a` calls, with `M` calls left after it, the potential rises by at most their cost. -/
theorem Φ_step (hE : 2 ^ 16 < Fintype.card G.E) {vs : List (View G κ Yb)} {j : ℕ} (hj : j < vs.length) (v : View G κ Yb)
    {r : Run G κ Yb} {i : Party} {α : Type} {p : Prog (PCall G κ) PCall.Reply α} {a t M : ℕ} (hp : p.Calls isOracle a)
    (u : Tables G Yb × Table G κ) (hu : Tab.size u.2 + (a + M : ℕ) ≤ t) :
    mean (lawWith (ans F c r i) p u) (fun o => Φ F c (vs.set j { v with vals := o.2.1.2 }) o.2.2 + B G t M) ≤
      Φ F c (vs.set j { v with vals := u.1.2 }) u.2 + B G t (a + M) := by
  obtain ⟨Φr, hΦ⟩ : ∃ Φr : Tables G Yb × Table G κ → ℝ≥0∞, ∀ u, Φr u = Φ F c (vs.set j { v with vals := u.1.2 }) u.2 :=
    ⟨_, fun _ => rfl⟩
  have step : ∀ x u (m : ℕ), Tab.size u.2 ≤ m →
      mean (ans F c r i x u) (fun o => Φr o.2) ≤ Φr u + (isOracle x).toNat * cost G m := fun x u m hm => by
    simp only [hΦ]; exact Φ_ans hE hj v x u hm
  simp only [← hΦ]
  refine mean_le_budget (h := ans F c r i) (w := fun x => (isOracle x).toNat)
    (Inv := fun m u => Tab.size u.2 + (m + M : ℕ) ≤ t) (Ψ := fun m u => Φr u + B G t (m + M)) (fun x u m l h o ho => ?_)
    (fun x u m l h => ?_) (fun m a u _ => add_le_add_right (B_mono (Nat.le_add_left _ _)) _) (Prog.Spent.of_calls hp) hu
  · refine le_trans ?_ h
    calc _ ≤ Tab.size u.2 + (1 * (isOracle x).toNat : ℕ) + (m - (isOracle x).toNat + M : ℕ) := by
          gcongr; exact (mem_ans x u o ho).2
      _ = _ := by rw [add_assoc, ← Nat.cast_add]; congr 2; omega
  · rw [mean_add_const]
    refine (add_le_add_left (step x u _ (size_le h le_rfl)) _).trans ?_
    rw [add_assoc]
    refine add_le_add_right ?_ _
    cases e : isOracle x
    · simp
    · rw [e] at l
      simp only [Bool.toNat_true, Nat.cast_one, one_mul] at l ⊢
      exact B_step (by omega)

end Nunatak.Engine.Keygen.Sound
