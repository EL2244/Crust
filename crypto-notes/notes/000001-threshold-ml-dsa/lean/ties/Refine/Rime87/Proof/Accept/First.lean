import Refine.Rime87.Proof.Accept.Square
/-! # accept.rs: the first power, and the list of the game by its entries -/
namespace Rime.Mldsa87.MaskedForm.Tie.Powers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

/-- The pair (p, u) of the game's series after i terms. -/
def series (z : ℕ) : ℕ → ℤ × ℤ
  | 0 => (2 ^ 256, 2 ^ 256)
  | i + 1 => ((series z i).1 + -(series z i).2 / (z * (i + 1 : ℕ)), -(series z i).2 / (z * (i + 1 : ℕ)))
/-- The p of the game's second loop before its turn j. -/
def power (z : ℕ) : ℕ → ℤ
  | 0 => (series z 8).1 - 32
  | j + 1 => power z j * power z j / 2 ^ 256

theorem series_eq (z : ℕ) : ∀ n, (List.range' 1 n).foldl
    (fun (pu : ℤ × ℤ) (i : ℕ) => (pu.1 + -pu.2 / (z * i), -pu.2 / (z * i))) (2 ^ 256, 2 ^ 256) = series z n
  | 0 => rfl
  | n + 1 => by rw [List.range'_1_concat, List.foldl_append, series_eq z n, Nat.add_comm 1 n]; rfl
theorem squares_eq (z s : ℕ) : ∀ n, (List.range n).foldl
    (fun (st : ℤ × List ℤ) _ => (st.1 * st.1 / 2 ^ 256, st.1 / 2 ^ s :: st.2)) (power z 0, []) =
      (power z n, ((List.range n).map fun j => power z j / 2 ^ s).reverse)
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldl_append, squares_eq z s n]; simp [power]
theorem powers_getD (z n s j : ℕ) (h : j < n) : (powers z n s).getD j 0 = power z j / 2 ^ s := by
  have := squares_eq z s n
  rw [power] at this
  simp only [powers, series_eq]
  rw [this]; simp [h]

theorem neg_ediv_nat (a D : ℕ) (h : 0 < D) : -(a : ℤ) / D = -((a / D + if 0 < a % D then 1 else 0 : ℕ) : ℤ) := by
  have e : (a : ℤ) = D * (a / D : ℕ) + (a % D : ℕ) := by exact_mod_cast (Nat.div_add_mod a D).symm
  have := Nat.mod_lt a h
  generalize a / D = q at *
  generalize a % D = r at *
  split_ifs with hr
  · refine ((Int.ediv_emod_unique (r := D - r) (by omega)).2 ⟨?_, by omega, by omega⟩).1
    rw [e]; push_cast; ring
  · refine ((Int.ediv_emod_unique (r := 0) (by omega)).2 ⟨?_, by omega, by omega⟩).1
    rw [e, show r = 0 by omega]; push_cast; ring

/-- A loop for i in a..n over u64 whose state meets I i before the turn i. -/
theorem range_loop64 {σ β : Type} (body : core.ops.range.Range U64 × σ → Result (ControlFlow (core.ops.range.Range U64 × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range U64) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : U64) it it' s, i.val < n → core.iter.range.IteratorRange.next core.iter.range.StepU64 it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it s, core.iter.range.IteratorRange.next core.iter.range.StepU64 it = ok (none, it) → I n s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val) (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ I x.1.start.val x.2)
    _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U64_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨by rw [← h1, ← e2], by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U64_none_spec it (by omega))
    refine spec_mono (hd _ s e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem pl_four : pl 4 = 2 ^ 256 := by norm_num [pl]
theorem pl_five : pl 5 = 2 ^ 256 * 2 ^ 64 := by norm_num [pl]
theorem num_one (a : U64) : num 5 (Array.make 5#usize [a, 0#u64, 0#u64, 0#u64, 0#u64]) = a.val := by simp [num_make]
/-- The sizes p and u of the code after i terms, for the game's divisor Z. -/
def Term (Z i p u : ℕ) : Prop :=
  series Z i = ((p : ℤ), if i % 2 = 0 then (u : ℤ) else -u) ∧ u ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ p + i * 2 ^ 227 ∧
    p + (if i % 2 = 0 then 0 else u) ≤ 2 ^ 256
theorem div_small {u D : ℕ} (hu : u ≤ 2 ^ 256) (hD : 2 ^ 30 ≤ D) : u / D ≤ 2 ^ 226 :=
  (Nat.div_le_div hu hD (by norm_num)).trans (by norm_num)
theorem Term.even {Z i p u p' u' : ℕ} (h : Term Z i p u) (hZ : 2 ^ 30 ≤ Z) (hi : i % 2 = 0)
    (hu : u' = u / (Z * (i + 1)) + if 0 < u % (Z * (i + 1)) then 1 else 0) (hp : p' + u' = p) : Term Z (i + 1) p' u' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hD : 2 ^ 30 ≤ Z * (i + 1) := hZ.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  have := div_small h2 hD
  have hb : u' ≤ 2 ^ 226 + 1 := by rw [hu]; split_ifs <;> omega
  have e : ¬(i + 1) % 2 = 0 := by omega
  rw [if_pos hi] at h1 h4
  rw [Term, if_neg e, if_neg e, series, h1, ← Nat.cast_mul, neg_ediv_nat _ _ (by omega), ← hu, ← hp]
  exact ⟨by simp, by omega, by omega, by omega⟩
theorem Term.odd {Z i p u : ℕ} (h : Term Z i p u) (hi : ¬i % 2 = 0) :
    Term Z (i + 1) (p + u / (Z * (i + 1))) (u / (Z * (i + 1))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := Nat.div_le_self u (Z * (i + 1))
  have e : (i + 1) % 2 = 0 := by omega
  rw [if_neg hi] at h1 h4
  rw [Term, if_pos e, if_pos e, series, h1]
  refine ⟨by simp, ?_⟩
  generalize u / (Z * (i + 1)) = q at *
  omega

theorem first_power_spec (z unit : U64) (h0 : 2 ^ 30 ≤ z.val) (h1 : z.val < 2 ^ 60) (hu : 0 < unit.val) :
    accept.first_power z unit ⦃ p => (num 5 p : ℤ) = power (unit.val * z.val) 0 ∧ num 5 p < pl 4 ⦄ := by
  have hZ : 2 ^ 30 ≤ unit.val * z.val := h0.trans (Nat.le_mul_of_pos_left _ hu)
  unfold accept.first_power accept.first_power_loop
  have top : 1#u64 <<< 61#i32 ⦃ y => y.val = 2 ^ 61 ⦄ := by
    step as ⟨y, hy⟩
    rw [hy]; simp [U64.size, U64.numBits]
  refine spec_bind top fun y hy => spec_bind (massert_spec _ (show z.val < y.val by omega)) fun _ _ => ?_
  refine spec_bind (range_loop64 _ 8 (fun i (s : Array U64 5#usize × Array U64 5#usize) =>
    Term (unit.val * z.val) i (num 5 s.1) (num 5 s.2)) (fun p => ∃ u, Term (unit.val * z.val) 8 (num 5 p) u)
    _ _ rfl (by simp) ?_ ?_ ?_) ?_
  · have : num 5 (Array.make 5#usize [0#u64, 0#u64, 0#u64, 0#u64, 1#u64]) = 2 ^ 256 := by rw [num_make, pl_four]; simp
    show Term _ 0 _ _
    rw [this]
    exact ⟨by simp [series], le_rfl, by omega, by simp⟩
  · rintro i it it' ⟨p, u⟩ hi e h
    unfold accept.first_power_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (wide_div_spec u unit hu) ?_
    rintro ⟨sh, lost⟩ ⟨hs, hl⟩
    dsimp only at hs hl ⊢
    step as ⟨i1, hi1⟩
    have hm : z.val * i1.val ≤ 2 ^ 60 * 8 := Nat.mul_le_mul h1.le (by omega)
    step as ⟨d, hd⟩
    have hd0 : 0 < d.val := by rw [hd]; exact Nat.mul_pos (by omega) (by omega)
    refine spec_bind (wide_div_spec sh d hd0) ?_
    rintro ⟨q, more⟩ ⟨hq, hm⟩
    dsimp only at hq hm ⊢
    have hD : unit.val * d.val = unit.val * z.val * (i.val + 1) := by rw [hd, hi1, Nat.mul_assoc]
    rw [hs, Nat.div_div_eq_div_mul, hD] at hq
    have hr := Nat.mod_mul (x := num 5 u) (a := unit.val) (b := d.val)
    rw [hD, ← hl, ← hs, ← hm] at hr
    have b1 : lost.val < unit.val := hl ▸ Nat.mod_lt _ hu
    have b2 : more.val < d.val := hm ▸ Nat.mod_lt _ hd0
    have b3 := div_small h.2.1 (hZ.trans (Nat.le_mul_of_pos_right _ i.val.succ_pos))
    have b4 := h.2.2.1
    have b5 := h.2.2.2
    rw [Nat.succ_eq_add_one, ← hq] at b3
    step as ⟨par, hpar⟩
    split
    · next h2 =>
      have h2 : i.val % 2 = 0 := by rw [← hpar, h2]; rfl
      step as ⟨t, ht⟩
      have hup : (if t > 0#u128 then ok 1#u64 else ok 0#u64 : Result U64) ⦃ up =>
          up.val = if 0 < num 5 u % (unit.val * z.val * (i.val + 1)) then 1 else 0 ⦄ := by
        have := Nat.mul_le_mul_right more.val hu
        rw [hr]
        split
        · rw [spec_ok, if_pos (by scalar_tac)]; rfl
        · have : more.val = 0 := by scalar_tac
          rw [spec_ok, this, if_neg (by scalar_tac)]; rfl
      refine spec_bind hup fun up hup => ?_
      have b6 : up.val ≤ 1 := by rw [hup]; split_ifs <;> omega
      refine spec_bind (wide_add_spec _ _ (by rw [num_one, pl_five]; omega)) fun u1 hu1 => ?_
      rw [num_one] at hu1
      refine spec_bind (wide_sub_spec _ _ (by omega)) fun p1 hp1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      exact h.even hZ h2 (by rw [hu1, hq, hup]) hp1
    · next h2 =>
      have h2 : ¬i.val % 2 = 0 := fun h => h2 (by scalar_tac)
      refine spec_bind (wide_add_spec _ _ (by rw [pl_five]; omega)) fun p1 hp1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      dsimp only
      rw [hp1, hq]
      exact h.odd h2
  · rintro it ⟨p, u⟩ e h
    unfold accept.first_power_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, _, h⟩
  · rintro p ⟨u, g1, -, g3, g4⟩
    have e : (32#u64).val = 32 := rfl
    refine spec_mono (wide_sub_spec _ _ (by rw [num_one, e]; omega)) fun r hr => ?_
    rw [num_one, e] at hr
    rw [power, g1, pl_four]
    simp only [if_true] at g4
    omega
end Rime.Mldsa87.MaskedForm.Tie.Powers
