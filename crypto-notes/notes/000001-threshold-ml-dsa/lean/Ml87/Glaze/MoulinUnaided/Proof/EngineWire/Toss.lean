import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.TossBind
-- A copy of `MoulinUnaided.Proof.EngineWire.Toss`, cut to what is used here, with no constant changed.
/-! # The proof for tosses -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses
open Common Common.Channels Classical Function Finset
open scoped ENNReal
variable {P : Plan} {z : State P} {t : ℕ}

theorem size_com (ht : size z + (1 : ℕ) ≤ t) : sz z.com + 1 ≤ t := (add_le_add_left le_self_add _).trans ht
theorem step (x : Call P) (h : Good z) (ht : size z + weight x ≤ t) : Coupled (fun a b => a = b ∧ Good a.2) 1
    (weight x * (phi P t + t / Fintype.card P.M)) (hostB x z) (host false x z) := by
  have w : (1 : ℝ≥0∞) ≤ weight x := by exact_mod_cast one_le_weight x
  have h1 : sz z.com + 1 ≤ t := size_com (le_trans (by gcongr; exact one_le_weight x) ht)
  have up {a : ℝ≥0∞} (ha : a ≤ phi P t + t / Fintype.card P.M) : a ≤ weight x * (phi P t + t / Fintype.card P.M) :=
    ha.trans (le_mul_of_one_le_left zero_le w)
  have still {a} : Coupled (fun a b : Call.Ans P x × State P => a = b ∧ Good a.2) 1 (weight x * (phi P t + t / Fintype.card P.M))
      (.pure (a, z)) (.pure (a, z)) := (Coupled.pure ⟨rfl, h⟩).mono (fun _ _ => id) le_rfl zero_le
  cases x with
  | G x =>
    cases x with
    | commit s j r => exact coupled_of_bad ((bad_com h h1 s j r).trans (up le_self_add))
    | toss s m => exact (coupled_self fun a ha => by
        obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        exact h.tables (fun _ _ => value_keeps hb) fun _ _ => id).mono (fun _ _ => id) le_rfl zero_le
    | crs m => exact (coupled_self fun a ha => by
        obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
        exact h.tables (fun _ _ => id) fun _ _ => value_keeps hb).mono (fun _ _ => id) le_rfl zero_le
  | read s k r =>
    refine (step_read h (le_trans ?_ ht) r).mono (fun _ _ => id) le_rfl ?_
    · exact add_le_add le_self_add (Nat.cast_le.2 (Nat.le_add_right ..))
    · exact mul_le_mul' (Nat.cast_le.2 (Nat.le_add_right ..)) le_self_add
  | reveal s j k =>
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | r⟩
    · simp only [hostB, host, e]; exact still
    · exact (step_reveal h (le_self_add.trans ht) e).mono (fun _ _ => id) le_rfl (up le_add_self)
    · simp only [hostB, host, e]; exact still
  | commit s j =>
    refine coupled_of_bad (p := host false (.commit s j) z) (P := fun a => Good a.2) (up (le_trans ?_ le_self_add))
    rcases e : z.vowed (s, j) with _ | c
    swap
    · simp only [host, e]; rw [mean_pure, ind_neg (not_not.2 h)]; exact zero_le
    by_cases l : j ∈ P.late s
    · simp only [host, e, l, not_true, or_false, Bool.false_eq_true, if_false, mean_map]
      exact (mean_ind_mono _ fun c _ b => by_contra fun m => b (h.vowed e fun _ =>
        ⟨l, by_contra fun d => h.shut s d j l e, fun r y a f => m (.inl ⟨r, y, a, f⟩)⟩)).trans (mean_seen (s := s) (j := j) h1)
    · simp only [host, e, l, not_false_eq_true, or_true, if_true, vow_eq, mean_bind, mean_pure]
      refine mean_le _ fun x _ => mean_le _ fun r _ => (mean_ind_mono _ fun y hy => mt fun g => ?_).trans (bad_com h h1 s j r)
      exact g.vowed ((congrFun (mem_hash hy).1 _).trans e) nofun
theorem grows (x : Call P) (h : Good z) {y} (hy : y ∈ (host false x z).support) : size y.2 ≤ size z + weight x := by
  have still {a} (hy : y ∈ (PMF.pure (a, z) : PMF (Call.Ans P x × State P)).support) : size y.2 ≤ size z + weight x := by
    cases (PMF.mem_support_pure_iff ..).1 hy; exact le_self_add
  cases x with
  | G x =>
    cases x <;> obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy <;> have := sz_value hb <;>
      simp only [size, weight, Nat.cast_one]
    · rw [add_right_comm]; gcongr
    · rw [add_assoc, add_right_comm]; gcongr
    · rw [add_assoc, add_assoc]; gcongr
  | read s k r =>
    obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨h1, h2, -⟩ := mem_total ha
    have h2 := h2.trans (add_le_add_right (Nat.cast_le.2 (length_who s)) _)
    have h3 : sz a.2.toss + sz a.2.crs = sz z.toss + sz z.crs := by rw [h1]
    have key (hy : sz y.2.com = sz a.2.com ∧ sz y.2.toss + sz y.2.crs ≤ sz a.2.toss + sz a.2.crs + 2) :
        size y.2 ≤ size z + weight (.read s k r) := by
      simp only [size, weight]; push_cast
      rw [hy.1]; exact (add_le_add h2 (h3 ▸ hy.2)).trans_eq (by ring)
    have ex {m} (hy : y ∈ (expand s m a.2).support) := key ⟨by rw [(mem_expand hy).1], (mem_expand hy).2.1⟩
    split at hy
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact key ⟨rfl, le_self_add⟩
    · split_ifs at hy
      · cases (PMF.mem_support_pure_iff ..).1 hy; exact key ⟨rfl, le_self_add⟩
      · exact ex hy
    · exact ex hy
  | commit s j =>
    rcases e : z.vowed (s, j) with _ | c
    swap; · simp only [host, e] at hy; exact still hy
    by_cases l : j ∈ P.late s
    swap
    · simp only [host, e, l, not_false_eq_true, or_true, if_true] at hy
      obtain ⟨r, v, -, a⟩ := mem_vow hy
      rw [a]; simp only [size, weight]
      rw [add_right_comm]
      exact add_le_add_left ((sz_update ..).trans (by gcongr; exact_mod_cast Nat.le_add_left 1 _)) _
    · simp only [host, e, l, not_true, or_false, Bool.false_eq_true, if_false] at hy
      obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact le_self_add
  | reveal s j k =>
    rcases e : z.vowed (s, j) with _ | ⟨c, _ | r⟩ <;> simp only [host, e] at hy
    · exact still hy
    swap; · exact still hy
    obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨u, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [opening_eq] at hy
    obtain ⟨r, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨pad, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have one : (1 : ℕ∞) ≤ P.N := by exact_mod_cast (card_pos.2 ⟨j, P.among s (h.pend _ _ _ e).1⟩).trans_le (P.few s)
    have a : sz (z.opens s j k c r pad).com ≤ sz z.com + P.N := (sz_update ..).trans (by gcongr)
    simp only [size, weight]; push_cast
    split_ifs
    · exact (add_le_add a (add_le_add (sz_update ..) (sz_update ..))).trans_eq (by
        rw [← one_add_one_eq_two]; simp only [State.opens, State.set]; ac_rfl)
    · exact (add_le_add a (add_le_add (sz_update ..) (le_self_add (b := 1)))).trans_eq (by
        rw [← one_add_one_eq_two]; simp only [State.opens, State.set]; ac_rfl)
    · exact (add_le_add_left a _).trans ((le_self_add (b := 2)).trans_eq (by simp only [State.opens, State.set]; ring))
theorem _root_.Common.Coupled.supp {α β : Type} {Rel : α → β → Prop} {k ε} {p : PMF α} {p' : PMF β} (c : Coupled Rel k ε p p')
    {Q : β → Prop} (h : ∀ b ∈ p'.support, Q b) : Coupled (fun a b => Rel a b ∧ Q b) k ε p p' := fun F F' h1 hF => by
  rw [mean_congr p' (g' := fun b => if Q b then F' b else ⊤) fun b hb => (if_pos (h b hb)).symm]
  exact c F _ h1 fun a b r => by split_ifs with q; exacts [hF a b ⟨r, q⟩, le_top]
theorem hopC (A : Prog (Call P) (Call.Ans P) Prop) (hA : A.Spent weight t) :
    win hostB A (.init P) ≤ win (host false) A (.init P) + t * (phi P t + t / Fintype.card P.M) := by
  have := Coupled.run_mean (h := hostB) (h' := host false) (Inv := fun n z z' => z = z' ∧ Good z' ∧ size z' + n ≤ t) (c := weight)
    (κ := 1) (δ := phi P t + t / Fintype.card P.M) le_rfl (fun x z z' n hn ⟨e, g, le⟩ => ?_) hA (s := .init P) (t := .init P)
    ⟨rfl, ⟨nofun, nofun, fun _ h => absurd rfl h, nofun, fun _ h => absurd rfl h⟩, by simp [size, State.init, sz_none]⟩ ind_le_one
  · rwa [one_pow, one_mul] at this
  subst e
  have split : (n : ℕ∞) = weight x + (n - weight x : ℕ) := by rw [← Nat.cast_add, Nat.add_sub_cancel' hn]
  rw [split, ← add_assoc] at le
  refine ((step x g (le_self_add.trans le)).supp fun y hy => grows x g hy).mono ?_ (one_pow _).ge le_rfl
  rintro a _ ⟨⟨rfl, g⟩, s⟩
  exact ⟨rfl, rfl, g, (add_le_add_left s _).trans le⟩
theorem claim : Claim := fun P A q n hq hn => by
  have hA := spent hq hn
  generalize q + n * (P.N + 2) = t at hA
  rw [wins_eq_t, wins_eq_t]
  refine (hopA A hA (t := t) ⟨fun _ => rfl, fun _ _ h => by cases h⟩ (by simp [State.init, sz_none])).trans ?_
  rw [hopB]
  refine (add_le_add_left (hopC A hA) _).trans ?_
  rw [add_assoc]
  refine add_le_add_right ?_ _
  simp only [guesses, phi, eps, div_eq_mul_inv]
  calc _ = 2 * t ^ 2 * (Fintype.card P.Rnd : ℝ≥0∞)⁻¹ + 2 * t ^ 2 * (Fintype.card P.Fp : ℝ≥0∞)⁻¹ + 1 * t ^ 2 * (Fintype.card P.M : ℝ≥0∞)⁻¹ := by ring
    _ ≤ _ := by gcongr; exact one_le_two
end MoulinUnaided.EngineWire.Tosses
