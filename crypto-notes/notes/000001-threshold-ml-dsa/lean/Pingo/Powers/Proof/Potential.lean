import Pingo.Powers.Proof.Fresh
import Pingo.Powers.Proof.Words
/-! The chance of a collision, a lucky call, an early name or a test that passes by chance. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {s s' : Mid G} {i i' : G.Party} {ν ν' : G.Nonce} {m m' n n' : ℕ}

/-- The run has its test to come. -/
def Pending (x : G.Run) : Prop := x = .drawn ∨ ∃ L j v, x = .live L j v

/-- The number of runs that have their test to come. -/
def live (r : G.Runs) : ℕ := #{p : G.Party × G.Nonce | Pending (r p.1 p.2)}

theorem live_count_set (r : G.Runs) (i : G.Party) (ν : G.Nonce) (x : G.Run) : live (r.set i ν x) ≤ live r + 1 := by
  refine le_trans (card_le_card fun p hp => ?_) (card_insert_le (i, ν) _)
  by_cases k : p.1 = i ∧ p.2 = ν
  · exact mem_insert.2 (.inl (Prod.ext k.1 k.2))
  · exact mem_insert_of_mem (by simpa only [mem_filter, set_ne _ _ k] using hp)

theorem live_end {r : G.Runs} {x : G.Run} (h : Pending (r i ν)) (hx : ¬ Pending x) : live (r.set i ν x) + 1 ≤ live r := by
  refine Nat.succ_le_of_lt (card_lt_card ⟨fun p hp => ?_, fun k => ?_⟩)
  · by_cases k : p.1 = i ∧ p.2 = ν
    · have e := (mem_filter.1 hp).2
      rw [k.1, k.2, set_self] at e
      exact absurd e hx
    · simpa only [mem_filter, set_ne _ _ k] using hp
  · have e := (mem_filter.1 (k (show (i, ν) ∈ _ from mem_filter.2 ⟨mem_univ _, h⟩))).2
    rw [set_self] at e
    exact hx e

theorem live_keep {r : G.Runs} {x : G.Run} (h : Pending x → Pending (r i ν)) : live (r.set i ν x) ≤ live r := by
  refine card_le_card fun p hp => ?_
  by_cases k : p.1 = i ∧ p.2 = ν
  · have e := (mem_filter.1 hp).2
    rw [k.1, k.2, set_self] at e
    exact mem_filter.2 ⟨mem_univ _, by rw [k.1, k.2]; exact h e⟩
  · simpa only [mem_filter, set_ne _ _ k] using hp

theorem not_pending_stopped : ¬ Pending (.stopped : G.Run) := by rintro (e | ⟨_, _, _, e⟩) <;> cases e
theorem not_pending_passed {p o} : ¬ Pending (.passed p o : G.Run) := by rintro (e | ⟨_, _, _, e⟩) <;> cases e

/-- A bound on the chance that the holder has a run on these bytes, now or within `n` more draws. -/
def chance (s : Mid G) (n : ℕ) (i : G.Party) (ν : G.Nonce) : ℝ≥0∞ :=
  if s.runs i ν = .drawn ∨ (s.hist i ν).isSome then 1 else if s.runs i ν = .unused then n / Fintype.card G.Nonce else 0

theorem chance_mono (h : n' ≤ n) : chance s n' i ν ≤ chance s n i ν := by
  unfold chance; split_ifs <;> gcongr

theorem chance_congr (h : s'.runs i ν = s.runs i ν) (h' : s'.hist i ν = s.hist i ν) : chance s' n i ν = chance s n i ν := by
  simp only [chance, h, h']

/-- A run that has an entry, or that stops, does not raise a chance. -/
theorem chance_set {x : G.Run} (hh : s'.hist = s.hist) (hr : s'.runs = s.runs.set i ν x)
    (hx : (s.hist i ν).isSome ∨ x = .stopped) : chance s' n i' ν' ≤ chance s n i' ν' := by
  by_cases k : i' = i ∧ ν' = ν
  · obtain ⟨rfl, rfl⟩ := k
    by_cases a : (s.hist i' ν').isSome
    · simp [chance, hh, a]
    · simp [chance, hh, hr, set_self, a, hx.resolve_left a]
  · exact (chance_congr (by rw [hr, set_ne _ _ k]) (by rw [hh])).le

/-- The state after the draw of `ν`. -/
def drew (s : Mid G) (i : G.Party) (ν : G.Nonce) : Mid G :=
  { s with runs := if s.runs i ν = .unused then s.runs.set i ν .drawn else s.runs }

theorem chance_other (ne : ¬ (i' = i ∧ ν' = ν)) : chance (drew s i ν) n i' ν' = chance s n i' ν' :=
  chance_congr (by simp only [drew]; split_ifs; exact set_ne _ _ ne; rfl) rfl

theorem chance_draw (hn : 1 ≤ n) : mean (unif G.Nonce) (fun ν => chance (drew s i ν) (n - 1) i' ν') ≤ chance s n i' ν' := by
  by_cases a : s.runs i' ν' = .drawn ∨ (s.hist i' ν').isSome
  · rw [chance, if_pos a]
    refine mean_le _ fun ν _ => ?_
    by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      rw [chance, if_pos]
      refine a.imp_left fun a => ?_
      simp [drew, a]
    · rw [chance_other k, chance, if_pos a]
  by_cases b : s.runs i' ν' = .unused
  · rw [chance, if_neg a, if_pos b]
    refine (mean_mono _ (g' := fun ν => ind (ν = ν') + (n - 1 : ℕ) / Fintype.card G.Nonce) fun ν _ => ?_).trans ?_
    · by_cases k : i' = i ∧ ν' = ν
      · obtain ⟨rfl, rfl⟩ := k
        rw [ind_pos rfl, chance, if_pos (.inl (by simp [drew, b, set_self]))]
        exact le_self_add
      · rw [chance_other k, chance, if_neg a, if_pos b]; exact le_add_self
    · rw [mean_add_const, mean_ind_eq, unif_apply, ← one_div, ← ENNReal.add_div, ← Nat.cast_one, ← Nat.cast_add,
        Nat.add_sub_cancel' hn]
  · refine mean_le _ fun ν _ => ?_
    by_cases k : i' = i ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := k
      exact (chance_congr (s := s) (s' := drew s i' ν') (by simp [drew, b]) rfl).le.trans (chance_mono (Nat.sub_le _ _))
    · rw [chance_other k]; exact chance_mono (Nat.sub_le _ _)

/-- A bound on the chance that two fixed honest holders of the input both have a run on its bytes. -/
def both (ok : G.Ok) (s : Mid G) (n : ℕ) (x : G.Name) : ℝ≥0∞ :=
  match G.parse x with
  | none => 0
  | some (L, list) =>
    let j := (exists_two_honest ok L).choose
    let l := (exists_two_honest ok L).choose_spec.choose
    chance s n (L.S j) (list j) * chance s n (L.S l) (list l)

theorem both_mono (ok : G.Ok) (h : ∀ i ν, chance s' n' i ν ≤ chance s n i ν) (x : G.Name) : both ok s' n' x ≤ both ok s n x := by
  unfold both
  split
  · rfl
  · exact mul_le_mul' (h _ _) (h _ _)

theorem both_draw (ok : G.Ok) (hn : 1 ≤ n) (x : G.Name) :
    mean (unif G.Nonce) (fun ν => both ok (drew s i ν) (n - 1) x) ≤ both ok s n x := by
  unfold both
  split
  · exact (mean_const _ _).le
  · next L list _ =>
    have ne := (exists_two_honest ok L).choose_spec.choose_spec.1
    have other : ∀ {i' ν' ν}, i' ≠ i → chance (drew s i ν) (n - 1) i' ν' ≤ chance s n i' ν' := fun k =>
      (chance_other fun e => k e.1).le.trans (chance_mono (Nat.sub_le _ _))
    by_cases k : L.S (exists_two_honest ok L).choose = i
    · refine (mean_mono _ fun ν _ => mul_le_mul' le_rfl (other fun e => ne (L.S.injective (k.trans e.symm)))).trans ?_
      rw [mean_mul_const]
      exact mul_le_mul' (chance_draw hn) le_rfl
    · refine (mean_mono _ fun ν _ => mul_le_mul' (other k) le_rfl).trans ?_
      rw [mean_mul]
      exact mul_le_mul' le_rfl (chance_draw hn)

theorem both_started (ok : G.Ok) (hs : Inv s) {x : G.Name} {L : G.Lay} {list} (hp : G.parse x = some (L, list))
    (st : Started s x L) : both ok s n x = 1 := by
  have one : ∀ j, Honest L j → chance s n (L.S j) (list j) = 1 := fun j hj => by
    obtain ⟨ν, h, hh, rfl⟩ := st j hj
    obtain ⟨list', a, b, c⟩ := opens_spec (hs.entry _ _ _ hh).2.2.1
    rw [hp] at a
    cases a
    rw [← h.L.S.injective b, c, b, chance, if_pos (.inr (by simp [hh]))]
  have := (exists_two_honest ok L).choose_spec.choose_spec
  simp only [both, hp, one _ this.2.1, one _ this.2.2, mul_one]

/-- The term for early names. -/
def early (ok : G.Ok) (s : Mid G) (m n : ℕ) : ℝ≥0∞ :=
  if s.known = none then (sz s.tab + m) * (n / Fintype.card G.Nonce) ^ 2 else ∑' x, ind (s.early x) * both ok s n x

/-- The potential, with `m` calls of the hash and `n` draws to come. -/
def pot (ok : G.Ok) (s : Mid G) (m n : ℕ) : ℝ≥0∞ :=
  m / 2 ^ 254 + (n + live s.runs) / Fintype.card G.F + m * (2 * sz s.tab + m) / Fintype.card G.Dg + early ok s m n

theorem early_mono (ok : G.Ok) (hk : s'.known = s.known) (he : s'.early = s.early) (hz : sz s'.tab + m' ≤ sz s.tab + m)
    (hn : n' ≤ n) (h : ∀ i ν, chance s' n' i ν ≤ chance s n i ν) : early ok s' m' n' ≤ early ok s m n := by
  unfold early
  rw [hk, he]
  split_ifs
  · gcongr
  · exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (both_mono ok h x)

theorem no_entry (hs : Inv s) (e : s.known = none) (i ν h) : s.hist i ν ≠ some h := fun hh => by
  have := (hs.entry _ _ _ hh).2.1; simp [e] at this

theorem not_started (ok : G.Ok) (hs : Inv s) (e : s.known = none) (x : G.Name) (L : G.Lay) : ¬ Started s x L := fun st => by
  obtain ⟨j, -, -, hj, -⟩ := exists_two_honest ok L
  obtain ⟨ν, h, hh, -⟩ := st j hj
  exact no_entry hs e _ _ _ hh

/-- An early name with all its honest holders is paid for by the potential. -/
theorem if_le (ok : G.Ok) {hid : G.Table} (hs : Clean s.tab → Inv s) {d : Decidable (Clean s.tab ∧ Alert s hid)} :
    (if Clean s.tab ∧ Alert s hid then pot ok s m n else 1) ≤
      ind (¬ (Clean s.tab ∧ Safe s.tab (Early s) fun L => values L (mix hid s.table))) + pot ok s m n := by
  split_ifs with k
  · exact le_add_self
  by_cases a : Clean s.tab ∧ Safe s.tab (Early s) fun L => values L (mix hid s.table)
  · have : ¬ ∀ x L list, G.parse x = some (L, list) → Early s x → ¬ Started s x L := fun b => k ⟨a.1, a.2, b⟩
    push Not at this
    obtain ⟨x, L, list, hp, e, st⟩ := this
    have kn : s.known ≠ none := fun e => not_started ok (hs a.1) e x L st
    refine le_trans ?_ (le_add_self.trans (le_add_self : pot ok s m n ≤ _))
    rw [early, if_neg kn]
    refine le_trans ?_ (ENNReal.le_tsum x)
    rw [ind_pos (e.resolve_left kn), both_started ok (hs a.1) hp st, one_mul]
  · rw [ind_pos a]; exact le_self_add

/-- What a call that may reach the hash does to the state. -/
structure Plain (s s' : Mid G) : Prop where
  known : s'.known = s.known
  early : s'.early = s.early
  live : live s'.runs ≤ live s.runs
  chance : ∀ n i ν, chance s' n i ν ≤ chance s n i ν

theorem plain_at (T : Tb G) : Plain s (s.at T) := ⟨rfl, rfl, le_rfl, fun _ _ _ => le_rfl⟩
theorem plain_stop (T : Tb G) : Plain s ((s.at T).stop i ν) :=
  ⟨rfl, rfl, live_keep fun k => absurd k not_pending_stopped, fun _ _ _ => chance_set (s := s) rfl rfl (.inr rfl)⟩
theorem plain_after {T : Tb G} {h : Entry G} (hr : s.runs i ν = .drawn ∨ (s.hist i ν).isSome) (hp : Pending (s.runs i ν))
    (l : G.Log) :
    Plain s ((s.at T).after i ν h l) := by
  refine ⟨rfl, rfl, live_keep fun _ => hp, fun n i' ν' => ?_⟩
  by_cases k : i' = i ∧ ν' = ν
  · obtain ⟨rfl, rfl⟩ := k
    rw [chance, if_pos (.inr (by rw [hist_self]; rfl)), chance, if_pos hr]
  · exact (chance_congr (set_ne _ _ k) (hist_ne _ _ k)).le

theorem hash_step {ρ : Rules G} {c : G.Call} (hc : c.hashes = true) :
    (∀ o ∈ (gen ρ c s).support, Plain s o.2) ∧
    ((gen ρ c s).map (·.2.tab) = .pure s.tab ∨ ∃ z, (gen ρ c s).map (·.2.tab) = (ro (Hash.law G) z s.tab).map Prod.snd) := by
  have pure : ∀ (a : Call.Ans G c × Mid G), Plain s a.2 → a.2.tab = s.tab → gen ρ c s = .pure a →
      (∀ o ∈ (gen ρ c s).support, Plain s o.2) ∧ ((gen ρ c s).map (·.2.tab) = .pure s.tab ∨
        ∃ z, (gen ρ c s).map (·.2.tab) = (ro (Hash.law G) z s.tab).map Prod.snd) := fun a h1 h2 e => by
    rw [e]
    exact ⟨fun o ho => by rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact h1, .inl (by rw [PMF.pure_map, h2])⟩
  have sends : ∀ (T : Tb G) i ν h (f : Tb G → ℝ≥0∞), mean ((s.at T).sends ρ i ν h) (fun o => f o.2.tab) = f T :=
    fun T i ν h f => (mean_map _ _ _).trans (mean_const _ (f T))
  cases c with
  | hash z =>
    refine ⟨fun o ho => ?_, .inr ⟨z, PMF.map_comp _ _ _⟩⟩
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact plain_at _
  | plain A x =>
    refine ⟨fun o ho => ?_, .inr ⟨.name x, PMF.map_comp _ _ _⟩⟩
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact plain_at _
  | start i ν x =>
    by_cases k : s.runs i ν = .drawn
    · cases e : opens i ν x with
      | none => exact pure (none, s.stop i ν) (plain_stop s.tab) rfl (by simp only [gen, k, e, if_true])
      | some y =>
        simp only [gen, k, e, if_true]
        refine ⟨fun o ho => ?_, .inr ⟨.name x, ext_mean fun f => ?_⟩⟩
        · obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
          obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
          obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
          exact plain_after (.inl k) (.inl k) _
        · refine (mean_map _ _ _).trans ((mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm))
          exact mean_congr _ fun r _ => (mean_map _ _ _).trans (sends _ _ _ _ f)
    · exact pure (none, s) (plain_at s.tab) rfl (by simp only [gen, if_neg k])
  | reply i ν e =>
    cases k : s.runs i ν with
    | live L j v =>
      cases hh : s.hist i ν with
      | none => exact pure (.stop, s) (plain_at s.tab) rfl (by simp only [gen, k, hh])
      | some h =>
        by_cases lt : v.len < 31
        · have tab : ∀ f : Tb G → ℝ≥0∞, mean (gen ρ (.reply i ν e) s) (fun o => f o.2.tab) =
              mean (lawWith (ro (Hash.law G)) (advance call L v e) s.tab) fun r => f r.2 := fun f => by
            simp only [gen, k, hh, if_pos lt]
            refine (mean_bind _ _ _).trans (mean_congr _ fun r _ => ?_)
            cases r.1 with
            | none => exact mean_pure _ _
            | some v' => exact sends _ _ _ _ f
          refine ⟨fun o ho => ?_, ?_⟩
          · simp only [gen, k, hh, if_pos lt] at ho
            obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
            split at ho
            · rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact plain_stop _
            · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
              exact plain_after (.inr (by simp [hh])) (.inr ⟨_, _, _, k⟩) _
          · simp only [advance_eq] at tab
            cases hm : G.read L (v.len + 1) e with
            | none => exact .inl (ext_mean fun f => by rw [mean_map, tab f, hm, mean_pure, mean_pure])
            | some y => exact .inr ⟨_, ext_mean fun f => by rw [mean_map, tab f, hm, mean_map, mean_map]⟩
        · exact pure (.stop, s) (plain_at s.tab) rfl (by simp only [gen, k, hh, if_neg lt])
    | _ => exact pure (.stop, s) (plain_at s.tab) rfl (by simp only [gen, k])
  | _ => cases hc

theorem pot_hash (ok : G.Ok) (p : Plain s s') (hz : sz s'.tab ≤ sz s.tab + 1) :
    1 / 2 ^ 254 + 2 * sz s.tab / Fintype.card G.Dg + pot ok s' m n ≤ pot ok s (m + 1) n := by
  have a : (1 : ℝ≥0∞) / 2 ^ 254 + m / 2 ^ 254 = (m + 1 : ℕ) / 2 ^ 254 := by
    rw [← ENNReal.add_div, Nat.cast_succ, add_comm]
  have b : ((n : ℝ≥0∞) + live s'.runs) / Fintype.card G.F ≤ (n + live s.runs) / Fintype.card G.F := by
    gcongr ?_ / _
    exact_mod_cast (by have := p.live; omega : n + live s'.runs ≤ n + live s.runs)
  have c : 2 * sz s.tab / Fintype.card G.Dg + m * (2 * sz s'.tab + m) / Fintype.card G.Dg ≤
      (m + 1 : ℕ) * (2 * sz s.tab + (m + 1 : ℕ)) / Fintype.card G.Dg := by
    rw [← ENNReal.add_div]
    gcongr ?_ / _
    calc 2 * sz s.tab + m * (2 * sz s'.tab + m) ≤ 2 * sz s.tab + m * (2 * (sz s.tab + 1) + m) + 1 := by
          refine le_trans ?_ le_self_add; gcongr
      _ = _ := by push_cast; ring
  have d := early_mono ok p.known p.early (m' := m) (m := m + 1) (n' := n)
    (by push_cast; rw [add_comm (m : ℝ≥0∞), ← add_assoc]; gcongr) le_rfl (p.chance n)
  calc _ = (1 / 2 ^ 254 + m / 2 ^ 254) + (n + live s'.runs) / Fintype.card G.F +
        (2 * sz s.tab / Fintype.card G.Dg + m * (2 * sz s'.tab + m) / Fintype.card G.Dg) + early ok s' m n := by
        unfold pot; ring
    _ ≤ _ := by unfold pot; rw [a]; gcongr

theorem pot_test (ok : G.Ok) (hs : Inv s) {L j v} (hl : s.runs i ν = .live L j v) {x : G.Run} (hx : ¬ Pending x)
    (h1 : s'.runs = s.runs.set i ν x) (h2 : s'.hist = s.hist) (h3 : s'.tab = s.tab) (h4 : s'.known = s.known)
    (h5 : s'.early = s.early) : pot ok s' m n + 1 / Fintype.card G.F ≤ pot ok s m n := by
  obtain ⟨y, hy⟩ := hs.live _ _ _ _ _ hl
  have b : ((n : ℝ≥0∞) + live s'.runs) / Fintype.card G.F + 1 / Fintype.card G.F ≤ (n + live s.runs) / Fintype.card G.F := by
    rw [← ENNReal.add_div]
    gcongr ?_ / _
    exact_mod_cast (by have := live_end (.inr ⟨L, j, v, hl⟩) hx; rw [h1]; omega : n + live s'.runs + 1 ≤ n + live s.runs)
  have d := early_mono ok h4 h5 (m' := m) (m := m) (n' := n) (by rw [h3]) le_rfl
    fun _ _ => chance_set h2 h1 (.inl (by simp [hy]))
  calc _ = m / 2 ^ 254 + ((n + live s'.runs) / Fintype.card G.F + 1 / Fintype.card G.F) +
        m * (2 * sz s.tab + m) / Fintype.card G.Dg + early ok s' m n := by unfold pot; rw [h3]; ring
    _ ≤ _ := by unfold pot; gcongr

theorem pot_first (ok : G.Ok) (pr : G.Printed) (cf : (1 : ℝ≥0∞) / Fintype.card G.F ≤ 1 / 2 ^ 254) (Q N : ℕ) :
    pot ok (Mid.first G) Q N ≤ Q / 2 ^ 254 + N / 2 ^ 254 + Q * N ^ 2 / 2 ^ 512 + Q ^ 2 / 2 ^ 512 := by
  have l : live (Mid.first G).runs = 0 := by simp [live, Mid.first, Pending]
  have z : sz (Mid.first G).tab = 0 := sz_empty
  have a : (N : ℝ≥0∞) / Fintype.card G.F ≤ N / 2 ^ 254 := by
    rw [← mul_one_div, ← mul_one_div (N : ℝ≥0∞) (2 ^ 254)]; gcongr
  have b : ((N : ℝ≥0∞) / (2 ^ 256 : ℕ)) ^ 2 = N ^ 2 / 2 ^ 512 := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, Nat.cast_pow, ← pow_mul, div_eq_mul_inv]; rfl
  rw [pot, early, if_pos (show (Mid.first G).known = none from rfl), l, z, pr.nonce, pr.digest, b, Nat.cast_zero, add_zero,
    mul_zero, zero_add, Nat.cast_pow, Nat.cast_ofNat, ← sq, mul_div_assoc, add_right_comm _ (_ ^ 2 / _)]
  exact add_le_add_left (add_le_add_left (add_le_add_right a _) _) _

theorem potential' (ok : G.Ok) (pr : G.Printed) (rr : Rounds G) (cf : (1 : ℝ≥0∞) / Fintype.card G.F ≤ 1 / 2 ^ 254)
    (hid : G.Table) : ∃ Φ : Mid G → ℕ → ℕ → ℝ≥0∞,
    (∀ (ρ : Rules G) (c : G.Call) (s : Mid G) (m n : ℕ), c.hashes.toNat ≤ m → c.draws.toNat ≤ n → Inv s → Alert s hid →
      mean (gen ρ c s) (fun r => if Clean r.2.tab ∧ Alert r.2 hid then
        Φ r.2 (m - c.hashes.toNat) (n - c.draws.toNat) else 1) + hit c s ≤ Φ s m n) ∧
    ∀ Q N : ℕ, Φ (Mid.first G) Q N ≤ Q / 2 ^ 254 + N / 2 ^ 254 + Q * N ^ 2 / 2 ^ 512 + Q ^ 2 / 2 ^ 512 := by
  refine ⟨pot ok, fun ρ c s m n hm hn hs ha => ?_, pot_first ok pr cf⟩
  refine le_trans (add_le_add_left (mean_mono _ fun r hr => if_le ok fun k => hs.step hr k) _) ?_
  have good : ∀ s' : Mid G, s'.tab = s.tab → s'.known = s.known → s'.early = s.early →
      ind (¬ (Clean s'.tab ∧ Safe s'.tab (Early s') fun L => values L (mix hid s'.table))) = 0 := fun s' a b c =>
    ind_neg fun k => k (by unfold Early Mid.table; rw [a, b, c]; exact ⟨hs.clean, ha.1⟩)
  by_cases hc : c.hashes = true
  · obtain ⟨plain, tab⟩ := hash_step (ρ := ρ) (s := s) hc
    have h0 : hit c s = 0 := by cases c <;> first | rfl | cases hc
    have d0 : c.draws = false := by cases c <;> first | rfl | cases hc
    rw [hc] at hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
    simp only [h0, d0, hc, Bool.toNat_true, Bool.toNat_false, add_zero, Nat.add_sub_cancel, Nat.sub_zero]
    have bad : mean (gen ρ c s) (fun r => ind (¬ (Clean r.2.tab ∧ Safe r.2.tab (Early s) fun L => values L (mix hid s.table)))) ≤
        1 / 2 ^ 254 + 2 * sz s.tab / Fintype.card G.Dg := by
      rw [← mean_map (gen ρ c s) (·.2.tab) fun T => ind (¬ (Clean T ∧ Safe T (Early s) fun L => values L (mix hid s.table)))]
      rcases tab with e | ⟨z, e⟩ <;> rw [e]
      · rw [mean_pure, good s rfl rfl rfl]; exact zero_le
      · rw [mean_map]; exact fresh_call rr hs.clean ha.1 z
    have size : ∀ r ∈ (gen ρ c s).support, sz r.2.tab ≤ sz s.tab + 1 := fun r hr => by
      have : r.2.tab ∈ ((gen ρ c s).map (·.2.tab)).support := (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
      rcases tab with e | ⟨z, e⟩ <;> rw [e] at this
      · rw [(PMF.mem_support_pure_iff _ _).1 this]; exact le_self_add
      · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
        rw [← e]; exact sz_ro ha
    rw [mean_add]
    refine le_trans (add_le_add_left (le_trans (mean_congr _ fun r hr => ?_).le bad) _) ?_
    · unfold Early Mid.table; rw [(plain r hr).known, (plain r hr).early]
    · rw [add_comm, ← mean_add_const]
      exact mean_le _ fun r hr => (add_comm _ _).le.trans (pot_hash ok (plain r hr) (size r hr))
  have same : ind (¬ (Clean s.tab ∧ Safe s.tab (Early s) fun L => values L (mix hid s.table))) + pot ok s m n + 0 ≤
      pot ok s m n := by rw [good s rfl rfl rfl, zero_add, add_zero]
  cases c with
  | fix k =>
    refine (add_le_add_left (mean_pure _ _).le _).trans ?_
    cases e : s.known with
    | some k' => simp only [Option.isSome_some, if_true]; exact same
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      rw [ind_neg fun a => a ⟨hs.clean, fun x L v c n => absurd (.inr (by simp [c.name])) n⟩, zero_add]
      refine (add_zero _).le.trans (add_le_add_right ?_ _)
      rw [early, if_neg (by simp), early, if_pos e]
      refine le_trans (ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (?_ : _ ≤ (n / Fintype.card G.Nonce : ℝ≥0∞) ^ 2)) ?_
      · have : ∀ i ν, chance s n i ν ≤ n / Fintype.card G.Nonce := fun i ν => by
          rw [chance, if_neg]
          · split_ifs; rfl; exact zero_le
          · rintro (a | a)
            · have := (hs.drawn _ _ a).2; simp [e] at this
            · obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 a; exact no_entry hs e _ _ _ hh
        unfold both
        split
        · exact zero_le
        · rw [sq]; exact mul_le_mul' (this _ _) (this _ _)
      · rw [ENNReal.tsum_mul_right]
        exact mul_le_mul' ((names_le_sz _).trans le_self_add) le_rfl
  | draw i =>
    have hn : 1 ≤ n := hn
    simp only [gen]
    split_ifs with k
    · refine (add_zero _).le.trans ((mean_map _ _ _).le.trans ?_)
      refine (mean_mono _ (g' := fun ν => m / 2 ^ 254 + (n + live s.runs) / Fintype.card G.F +
        m * (2 * sz s.tab + m) / Fintype.card G.Dg + early ok (drew s i ν) m (n - 1)) fun ν _ => ?_).trans ?_
      · refine (add_le_add_left (good (drew s i ν) rfl rfl rfl).le _).trans ((zero_add _).le.trans ?_)
        have : live (drew s i ν).runs ≤ live s.runs + 1 := by
          simp only [drew]; split_ifs; exact live_count_set ..; exact Nat.le_succ _
        have : (((n - 1 : ℕ) : ℝ≥0∞) + live (drew s i ν).runs) ≤ n + live s.runs := by
          exact_mod_cast (by omega : n - 1 + live (drew s i ν).runs ≤ n + live s.runs)
        show pot ok (drew s i ν) m (n - 1) ≤ _
        unfold pot
        gcongr ?_ + ?_ / _ + ?_ + ?_ <;> rfl
      · have kn : s.known ≠ none := by simpa [Option.isSome_iff_ne_none] using k.2
        rw [mean_add, mean_const]
        refine add_le_add_right ?_ _
        simp only [early, show ∀ ν, (drew s i ν).known = s.known from fun _ => rfl, if_neg kn]
        rw [mean_tsum]
        exact ENNReal.tsum_le_tsum fun x => (mean_mul _ (ind (s.early x)) _).le.trans (mul_le_mul' le_rfl (both_draw ok hn x))
    · refine (add_le_add_left (mean_pure _ _).le _).trans (le_trans ?_ same)
      refine add_le_add_left (add_le_add_right ?_ _) _
      have := early_mono ok (s := s) (m := m) rfl rfl le_rfl (Nat.sub_le n 1) fun _ _ => chance_mono (Nat.sub_le _ _)
      have : ((n - 1 : ℕ) : ℝ≥0∞) ≤ n := Nat.cast_le.2 (Nat.sub_le _ _)
      show pot ok s m (n - 1) ≤ _
      unfold pot
      gcongr
  | verdict i ν y =>
    simp only [gen, hit]
    cases k : s.runs i ν with
    | live L j v =>
      simp only
      split_ifs with lt p
      · exact (add_le_add_left (mean_pure _ _).le _).trans same
      · refine (add_le_add_left (mean_pure _ _).le _).trans ?_
        rw [good (s.pass i ν L j v _) rfl rfl rfl, zero_add]
        exact pot_test ok hs k not_pending_passed rfl rfl rfl rfl rfl
      · refine (add_le_add_left (mean_pure _ _).le _).trans ?_
        rw [good (s.stop i ν) rfl rfl rfl, zero_add]
        exact pot_test ok hs k not_pending_stopped rfl rfl rfl rfl rfl
    | _ => exact (add_le_add_left (mean_pure _ _).le _).trans same
  | result i ν => exact (add_le_add_left (mean_pure _ _).le _).trans same
  | pieces A pid => exact (add_le_add_left (mean_pure _ _).le _).trans same
  | _ => exact absurd rfl hc

theorem potential (ok : G.Ok) (pr : G.Printed) (hid : G.Table) : ∃ Φ : Mid G → ℕ → ℕ → ℝ≥0∞,
    (∀ (ρ : Rules G) (c : G.Call) (s : Mid G) (m n : ℕ), c.hashes.toNat ≤ m → c.draws.toNat ≤ n → Inv s → Alert s hid →
      mean (gen ρ c s) (fun r => if Clean r.2.tab ∧ Alert r.2 hid then
        Φ r.2 (m - c.hashes.toNat) (n - c.draws.toNat) else 1) + hit c s ≤ Φ s m n) ∧
    ∀ Q N : ℕ, Φ (Mid.first G) Q N ≤ Q / 2 ^ 254 + N / 2 ^ 254 + Q * N ^ 2 / 2 ^ 512 + Q ^ 2 / 2 ^ 512 :=
  potential' ok pr (fun _ _ _ m lt h => roundByRound pr lt h m) (card_le pr) hid

theorem Alert.first (ok : G.Ok) (hid : G.Table) : Alert (Mid.first G) hid :=
  ⟨fun _ _ _ _ n => absurd (.inl rfl) n, fun x L _ _ _ => not_started ok Inv.first rfl x L⟩

end Pingo.Powers.Proof
