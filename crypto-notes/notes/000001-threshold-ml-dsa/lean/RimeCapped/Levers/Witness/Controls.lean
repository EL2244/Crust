import RimeCapped.Levers.Witness.ZeroPath
import RimeCapped.Levers.Proof.Rows.All
/-! # Offsets that read the scored rows, arming above M, and a known rank -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
open scoped ENNReal
variable {ρ : Row}

/-- A fixed image passes (C4) with a chance of at most p_ok. -/
theorem passes_le (o : Vec 6 Fq) (keys : ρ.Keys) : ρ.J * ((unif ρ.Low).toOuterMeasure {x | (places o x keys).isSome}).toReal ≤ offers ρ := by
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (event_ne_top _ _) ?_) (Nat.cast_nonneg _)
  let v : ρ.Low := fun p => (((o p).val + ρ.dA p / 2) / ρ.dA p : ℕ)
  rw [← mean_ind, ← mean_ind]
  conv_rhs => rw [← unif_map_add v, mean_map]
  refine mean_mono _ fun x _ => ind_mono fun h => ?_
  rw [places] at h
  split_ifs at h with c
  · simpa only [Pi.add_apply, add_comm (v _)] using c.1
  · cases h
theorem steered : Steered := fun r hr t => by
  obtain ⟨-, -, hm, hA, hW⟩ := (Rows.plain r hr).1
  have hL : (r.row t).Divides := divides ((Dvd.intro _ rfl).trans hA) hW
  refine ⟨fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩, fun o => ?_, fun x p => ((r.row t).dA p * (-x p).val : ℕ), fun x => ?_⟩
  · have := passes_le (ρ := r.row t) o fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩
    have h := Rows.offers_le r hr t
    rw [show (((r.row t).J : ℕ) : ℝ) = 2 ^ 16 by norm_num] at this
    linarith
  · obtain ⟨I, e, -⟩ := places_first (ρ := r.row t) hm (x := x) (o := fun p => ((r.row t).dA p * (-x p).val : ℕ))
      (keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩) (fun _ => rfl) (by simp [Ints.edge]) fun p => by
        have d := dA_pos hL p; have m := dA_mul hL p; have v := (-x p).val_lt
        rw [ZMod.val_cast_of_lt (by calc _ < (r.row t).dA p * (r.row t).Ls p := by gcongr
                                      _ < q := by rw [m]; decide),
          Nat.mul_add_div d, Nat.div_eq_of_lt (Nat.div_lt_self d one_lt_two), add_zero, ZMod.natCast_zmod_val, add_neg_cancel]
    rw [e]; rfl

theorem ranked_iff {cs : Fin ρ.G → Challenge} {s n u} (hg : #(firsts cs) = ρ.g) : Sim.ranked cs s n = some u ↔ pick cs s u = some n := by
  refine ⟨fun h => by simpa using List.find?_some h, fun h => ?_⟩
  rcases e : Sim.ranked cs s n with _ | u'
  · exact absurd (by simpa using h) (List.find?_eq_none.1 e u (List.mem_finRange u))
  · have h' : pick cs s u' = some n := by simpa using List.find?_some e
    exact congrArg some (Fin.ext (((numbers_rank.among_iff hg).1 h').2.symm.trans ((numbers_rank.among_iff hg).1 h).2))
theorem planted_eq (hk : ρ.k ≤ ρ.g) {cs : Fin ρ.G → Challenge} (s u) (hg : #(firsts cs) = ρ.g) :
    planted cs s u = (coin (ρ.g / ρ.k / ρ.M) true).toReal / ρ.g := by
  obtain ⟨n, hn⟩ : ∃ n, pick cs s u = some n := numbers_rank.exists_among hg (u.2.trans_le hk)
  have mem := (among_some hn).2.1
  let i : Fin ρ.g := ⟨earlier cs n, hg ▸ numbers_earlier.2 n mem⟩
  have one (j : Fin ρ.g) : (among cs (earlier cs) j).bind (Sim.ranked cs s) = some u ↔ j = i := by
    rw [Option.bind_eq_some_iff]
    refine ⟨fun ⟨m, a, b⟩ => ?_, fun e => ⟨n, (numbers_earlier.among_iff hg).2 ⟨mem, e ▸ rfl⟩, (ranked_iff hg).2 hn⟩⟩
    cases hn.symm.trans ((ranked_iff hg).1 b)
    exact Fin.ext (among_some a).2.2.symm
  rw [planted, ← mean_ind_true, mean_bind, mean_bool]
  simp only [mean_map, Bool.false_eq_true, false_and, true_and, ind_neg not_false, mean_const, mul_zero, add_zero]
  rw [mean_congr _ fun j _ => ind_congr (one j), mean_ind_eq]
  simp [unif, div_eq_mul_inv]
theorem armed : Armed := fun ρ M hk cs s u hg => by
  have g0 : (0 : ℝ) < ρ.g := by exact_mod_cast ρ.g.pos
  have k0 : (0 : ℝ) < ρ.k := by exact_mod_cast ρ.k.pos
  rw [planted_eq hk s u hg]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [coin_true ((div_le_one M).2 h), ENNReal.toReal_ofReal (by positivity)]; field_simp
  · refine (div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)) g0.le).trans_lt ?_
    exact one_div_lt_one_div_of_lt (by positivity) ((lt_div_iff₀ k0).1 h)

theorem known : Known := fun ρ hk cs n hg => by
  refine ⟨fun s => ?_, fun hn u => ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← mean_ind]
    refine (mean_unif_set {u | pick cs s u = some n} 1 (Set.encard_le_one_iff.2 fun a b ha hb =>
      Fin.ext ((among_some ha).2.2.symm.trans (among_some hb).2.2))).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast ρ.k.pos)]; simp
  · obtain ⟨A, sub, cA⟩ := exists_subset_card_eq (s := (firsts cs).erase n) (n := u) (by
      have : (u : ℕ) < ρ.g := u.2.trans_le hk
      rw [card_erase_of_mem hn, hg]; omega)
    have nA : n ∉ A := fun c => notMem_erase n _ (sub c)
    refine ⟨fun m => if m ∈ A then 0 else if m = n then 1 else 2, (numbers_rank.among_iff hg).2 ⟨hn, cA ▸ congrArg card (Finset.ext fun m => ?_)⟩⟩
    simp only [mem_filter, if_neg nA, if_true, Prod.Lex.toLex_lt_toLex]
    by_cases a : m ∈ A
    · simp [a, mem_of_mem_erase (sub a)]
    · by_cases b : m = n <;> simp [a, b, nA]
end RimeCapped.Levers.Wit
