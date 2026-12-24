import Freshet.Dealing.Witness.Committee
import Freshet.Dealing.Witness.Design
/-! # Each committee meets the premises (proof of `CommitteeFit`) -/
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

/-! ## The rows and the packing -/
theorem rowOf_mem (f : ℕ) : rowOf f ∈ Rows.rows := by
  unfold rowOf
  split_ifs
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
theorem rows_facts : ∀ w ∈ Rows.rows, 256 ≤ w.L ∧ w.L ≤ 1024 ∧ w.s1.length ≤ 5 ∧ w.s2.length ≤ 4 ∧ w.y1.length ≤ 5 ∧
    w.y2.length ≤ 4 := by decide
theorem rows_reached : ∀ w ∈ Rows.rows, ∃ N, 4 ≤ N ∧ N ≤ 128 ∧ rowOf ((N - 1) / 3) = w := by
  intro w hw
  simp only [Rows.rows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨25, by norm_num, by norm_num, rfl⟩
  · exact ⟨37, by norm_num, by norm_num, rfl⟩
  · exact ⟨64, by norm_num, by norm_num, rfl⟩
  · exact ⟨128, by norm_num, by norm_num, rfl⟩
theorem nuOf_facts {N : ℕ} (h : 4 ≤ N) :
    1 ≤ nuOf ((N - 1) / 3) ∧ nuOf ((N - 1) / 3) ≤ 5 ∧ nuOf ((N - 1) / 3) ≤ N - 2 * ((N - 1) / 3) := by
  unfold nuOf; split_ifs <;> omega

variable {N : ℕ} {C : Finset (Fin N)} {U K : ℕ} {pre : Bytes} {start : ℕ} {first : Fin U → ℕ}

theorem committee_f : (committee N C U K pre start first).f = (N - 1) / 3 := rfl
theorem committee_L : (committee N C U K pre start first).L = (rowOf ((N - 1) / 3)).L := rfl

/-- The points of the parties are distinct in the lock's field. -/
theorem committee_x_injective (hN : N ≤ 128) : Function.Injective (committee N C U K pre start first).x := by
  intro i j h
  have h' := (algebraMap Fq Field9).injective h
  have hi : (i : ℕ) < N := i.isLt
  have hj : (j : ℕ) < N := j.isLt
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h'
  have e1 : ((i : ℕ) + 1) % Common.q = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by norm_num [Common.q]; omega)
  have e2 : ((j : ℕ) + 1) % Common.q = (j : ℕ) + 1 := Nat.mod_eq_of_lt (by norm_num [Common.q]; omega)
  exact Fin.ext (by omega)
/-- The points of the parties are nonzero. -/
theorem committee_x_ne (hN : N ≤ 128) (i : Fin N) : (committee N C U K pre start first).x i ≠ 0 := by
  intro h
  have h' : (((i : ℕ) + 1 : ℕ) : Fq) = 0 := (algebraMap Fq Field9).injective (h.trans (map_zero _).symm)
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (Nat.succ_pos _) h'
  have hi := i.isLt
  norm_num [Common.q] at this
  omega

/-- The sampler has the lots' distributions on each row. -/
theorem committee_sampler (a : Fin (committee N C U K pre start first).Λ) :
    (PMF.uniformOfFintype (committee N C U K pre start first).Bits).map
        ((committee N C U K pre start first).shape a) =
      if a.val < (committee N C U K pre start first).ks then (committee N C U K pre start first).share
      else (committee N C U K pre start first).nonce := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := rows_facts _ (rowOf_mem ((N - 1) / 3))
  show (unif RangeKeys.Sampler.Blocks).map (if a.val < keyLots K then _ else _) = if a.val < keyLots K then _ else _
  split
  · exact RangeKeys.Sampler.shape_law _ _ h1 h2
  · exact RangeKeys.Sampler.shape_law _ _ h3 h4

theorem committee_valid (h4 : 4 ≤ N) (hN : N ≤ 128) (hC : #C = (N - 1) / 3) (hK : 1 ≤ K) :
    (committee N C U K pre start first).Valid := by
  obtain ⟨n1, n2, -⟩ := nuOf_facts h4
  have hL := (rows_facts _ (rowOf_mem ((N - 1) / 3))).1
  refine ⟨show 1 ≤ N by omega, hN, hC, hK, n1, n2, ?_, show 1 ≤ (rowOf ((N - 1) / 3)).L by omega,
    field9Basis.equivFun.injective, committee_sampler, layOf_rows _ _ _⟩
  show N + nuOf ((N - 1) / 3) + (N - 1) / 3 + 1 < 8380417
  omega

theorem committee_views_valid (h4 : 4 ≤ N) (hN : N ≤ 128) (hC : #C = (N - 1) / 3) :
    (committee N C U K pre start first).views.Valid := by
  obtain ⟨n1, n2, n3⟩ := nuOf_facts h4
  have hL := (rows_facts _ (rowOf_mem ((N - 1) / 3))).1
  refine ⟨show 3 * ((N - 1) / 3) + 1 ≤ N by omega, hC, committee_x_injective hN, committee_x_ne hN, n1, n2, n3, ?_,
    show 1 ≤ (rowOf ((N - 1) / 3)).L by omega⟩
  show N + nuOf ((N - 1) / 3) < 8380417
  omega

theorem committee_str (pk : PK) (terms : Bytes) (pk' : PK) (terms' : Bytes)
    (h : (committee N C U K pre start first).str pk terms = (committee N C U K pre start first).str pk' terms') :
    pk.encode = pk'.encode ∧ terms = terms' := by
  have h0 : pre ++ pk.encode ++ terms = pre ++ pk'.encode ++ terms' := h
  have h1 : pk.encode ++ terms = pk'.encode ++ terms' := by simpa using h0
  exact List.append_inj h1 (by rw [PK.length_encode, PK.length_encode])

/-- The terms of a key cover exactly the views of its range. -/
theorem committee_covers (s : Fin U) (k : Fin K) (tab : Dig) (v : ℕ) :
    (committee N C U K pre start first).covers (List.ofFn tab ++ (committee N C U K pre start first).terms s k) v ↔
      v / (committee N C U K pre start first).L = (committee N C U K pre start first).first s + k.val := by
  change v / (rowOf ((N - 1) / 3)).L = numOf ((List.ofFn tab ++ bytesOf (first s + k.val)).drop 64) ↔ _
  rw [List.drop_left' (List.length_ofFn), numOf_bytesOf]; rfl

theorem committee_calls : (committee N C U K pre start first).SchemeCalls 2002 :=
  ⟨fun _ _ => trivial, fun k m => Prog.Calls.sign (k := 1) (fun x => Prog.Calls.call_one x) 55 1000 k.1 k.2 m⟩

theorem committee_fits (h4 : 4 ≤ N) (hN : N ≤ 128) (hC : #C = (N - 1) / 3) (hK : 1 ≤ K) :
    (committee N C U K pre start first).Fit :=
  ⟨committee_valid h4 hN hC hK, committee_views_valid h4 hN hC, committee_str,
    fun s k tab v => (committee_covers s k tab v).1⟩

/-! ## A plan that supplies each view -/
/-- A deal that counts all dealers, keeps the first lot of group `k` for key `k`, and the first nonce lots in order. -/
def allDeal : Deal (committee N C U K pre start first) :=
  ⟨univ, 0, 0, fun _ k => ⟨k.val * (1 + 15), by
      have : k.val < K := k.isLt
      change _ < keyLots K + keptAt N K + 48; unfold keyLots; omega⟩,
    fun _ n => ⟨keyLots K + n.val, by
      have : n.val < keptAt N K + 1 := n.isLt
      change _ < keyLots K + keptAt N K + 48; omega⟩⟩
theorem allDeal_ok : (allDeal : Deal (committee N C U K pre start first)).Ok := by
  refine ⟨show N - (N - 1) / 3 ≤ (univ : Finset (Fin N)).card by simp, fun i => ⟨fun k => ?_, fun k k' e => ?_,
    fun n => by change keyLots K ≤ keyLots K + _; omega, fun n hn n' hn' e => ?_⟩⟩
  · have : k.val < K := k.isLt
    change k.val * (1 + 15) < keyLots K; unfold keyLots; omega
  · have e' : k.val * (1 + 15) = k'.val * (1 + 15) := congrArg Fin.val e
    exact Fin.ext (by omega)
  · have e' : keyLots K + min n (keptAt N K) = keyLots K + min n' (keptAt N K) := congrArg Fin.val e
    have h1 : n < keptAt N K := hn
    have h2 : n' < keptAt N K := hn'
    omega
theorem le_mul_ceil (X : ℕ) {N : ℕ} (h : 1 ≤ N) : X ≤ (N - 1 + 1) * ((X + (N - 1)) / N) := by
  have e := Nat.div_add_mod (X + (N - 1)) N
  have l := Nat.mod_lt (X + (N - 1)) (show 0 < N by omega)
  rw [Nat.sub_add_cancel h]
  generalize N * ((X + (N - 1)) / N) = Y at *
  omega
/-- All dealers pass, and the first `f + 1` make each key. -/
theorem committee_plan (h4 : 4 ≤ N) : ∃ π : Plan (committee N C U K pre start first),
    π.Ok ∧ π.deal.Ok ∧ π.size = (committee N C U K pre start first).V := by
  have e : N - 1 + 1 = N := by omega
  refine ⟨⟨allDeal, N - 1, (finCongr e).toEmbedding, fun _ => Fin.castLEEmb (show (N - 1) / 3 + 1 ≤ N by omega), 0, 0⟩,
    ⟨fun _ => mem_univ _, fun _ i => (finCongr e).surjective _⟩, allDeal_ok, min_eq_left ?_⟩
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 (le_mul_ceil _ (by omega))

/-- **Each committee meets the premises of the joined claims.** -/
theorem committee_fit : CommitteeFit :=
  ⟨fun _ _ _ _ _ _ _ h4 hN hC hK => ⟨rowOf_mem _, committee_fits h4 hN hC hK, committee_calls, rfl,
    (Rows.rowsFit_core _ (rowOf_mem _)).1, Rows.rowsImageNear_core _ (rowOf_mem _),
    Rows.rowsRawNear_core.1 _ (rowOf_mem _), ⟨(0, 0)⟩, committee_plan h4,
    committee_covers⟩, rows_reached, fun _ _ _ _ => rfl⟩

end Freshet.Dealing.Witness
