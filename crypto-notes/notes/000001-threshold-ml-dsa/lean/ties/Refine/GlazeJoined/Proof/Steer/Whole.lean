import Refine.GlazeJoined.Proof.Steer.Choose
import Refine.GlazeJoined.Proof.Steer.New
/-! # SteerJ as a whole -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

variable {S : Key} {T : steer.Table} {Φ : File} {n : ℕ}
theorem placed_lt (S Φ W k i) : 0 ≤ (placedAt S Φ W).2 k i ∧ (placedAt S Φ W).2 k i < q := Glaze.Steer.mod_range (W k i + _ + _)
theorem with_image_spec (h : TableIs T S Φ n) (mu) (x : Slice (Std.Array U16 256#usize)) : steer.steer_with_image T mu x ⦃ r =>
    r.map (pickOf ·.1) = (steering S Φ (bytes mu.val) (cellsOf x.val) n).map (·.1) ∧
    ∀ y ∈ r, ∀ z ∈ steering S Φ (bytes mu.val) (cellsOf x.val) n, Has u32 y.2.val S.P.k z.2 ∧ ∀ k i, 0 ≤ z.2 k i ∧ z.2 k i < q ⦄ := by
  have k6 := h.1.k.1
  unfold steer.steer_with_image
  step as ⟨k, ek⟩
  rw [← h.1.format.1] at ek
  split
  · rename_i c
    have c : x.val.length ≠ S.P.k := fun d => by simp [← ek, UScalar.eq_equiv] at c d; exact c d
    rw [steering, if_pos (by rw [Glaze.Steer.cells_length]; omega)]
    exact (spec_ok _).2 ⟨rfl, nofun⟩
  rename_i c
  have c : x.val.length = S.P.k := by simpa [← ek, UScalar.eq_equiv] using c
  step with summed_spec h.1 x as ⟨w, hw⟩
  step with offset_spec h.1 w.deref (by rw [deref_val, ← c]; exact hw) (fun _ _ => (Glaze.Steer.image_range _ _ _ _ _).2) as ⟨u, v, e1, e2⟩
  step with slice_read x 0#usize (by show 0 < _; omega) as ⟨a, ea⟩
  step with read_spec a 0#usize (by decide) as ⟨y, ey⟩
  have y0 : (cellsOf x.val)[0]! = y.val := by rw [ey, ea]; exact Glaze.Steer.cells_get x.val 0 0 (by omega) (by decide)
  obtain ⟨b, eb, hb⟩ : ∃ b, core.num.U16.is_multiple_of y 256#u16 = ok b ∧ (b = true ↔ y.val % 256 = 0) :=
    ⟨_, rfl, by simp [Nat.dvd_iff_mod_eq_zero]⟩
  rw [eb, bind_tc_ok]
  step with choose_spec h mu v.deref (by rw [deref_val]; exact e2) (fun k i => (placed_lt _ _ _ k i).2) b u as ⟨o, ho⟩
  rw [steering_eq _ _ _ _ _ (by rw [Glaze.Steer.cells_length, c]), y0, ← propext hb]
  rw [e1] at ho
  dsimp only
  generalize chosen S _ _ _ = ch at ho ⊢
  rcases o with _ | p <;> rcases ch with _ | ch <;> simp only [Option.map_some, Option.map_none, reduceCtorEq] at ho
  · simp
  · simp only [branch_some, bind_tc_ok, spec_ok, Option.map_some]
    exact ⟨ho, fun y hy z hz => by cases hy; cases hz; exact ⟨e2, placed_lt _ _ _⟩⟩
theorem steer_spec (h : TableIs T S Φ n) : SteersAs T S Φ n := fun mu x => by
  unfold steer.steer
  step with with_image_spec h mu x as ⟨o, ho, _⟩
  rw [GlazeJoined.steer, ← ho]
  rcases o with _ | ⟨p, v⟩ <;> simp

theorem picks_ok (S : Key) (ht : S.P.tau ≤ 64) (hl : S.P.lambda / 4 ≤ 64) (Φ mu x T) : ∀ y ∈ GlazeJoined.steer S Φ mu x T, y.Ok S.P.l S.P.k ∧ Admits S y.c ∧
    y.c = challenge S y.ct ∧ y.ct = real.h (mu ++ w1Encode S.P (.ofFn fun k => y.w1[k.val]!)) (S.P.lambda / 4) ++ zeros (64 - S.P.lambda / 4) ∧
    ∀ c ∈ Fips204.sampleInBall S.P real used (y.ct.take (S.P.lambda / 4)), y.c = c := by
  intro y hy
  by_cases c : x.length = S.P.k * 256
  swap
  · rw [GlazeJoined.steer, steering, if_pos c] at hy; cases hy
  rw [GlazeJoined.steer, steering_eq _ _ _ _ _ c] at hy
  obtain ⟨_, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨ch, e, rfl⟩ := Option.map_eq_some_iff.1 hz
  generalize Glaze.Steering.image S x T = W at e ⊢
  have ad : ch ∈ admitted S mu (placedAt S Φ W).2 1024 := by
    unfold chosen at e
    split at e
    · exact List.mem_of_mem_head? e
    · exact List.argmin_mem e
  refine ⟨⟨by simp [pickAt, placedAt], fun u hu v hv => ?_, Vector.length_toList, ?_, Glaze.Steer.ball_small _ _ _ ht _⟩,
    of_decide_eq_true (List.mem_filter.1 ad).2, by simp only [pickAt], ?_, fun a ha => ?_⟩
  · simp only [pickAt, placedAt] at hu
    generalize Option.getD _ _ = o at hu
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    simp only [Vector.getElem_ofFn, modpm, q_eq, abs_lt]
    split_ifs <;> omega
  · simp only [pickAt, hashed, commitment, List.length_append, Fips204.h_length, List.length_replicate]; omega
  · have : (Vector.ofFn fun k : Fin S.P.k => (pickAt S mu (placedAt S Φ W).2 (placedAt S Φ W).1 ch).w1[k.val]!) = point S (placedAt S Φ W).2 ch :=
      Vector.ext fun k hk => by rw [Vector.getElem_ofFn, pickAt, getElem!_pos _ _ (by simpa using hk), Vector.getElem_toList]
    dsimp only
    rw [this]; rfl
  · rw [Option.mem_def, Mldsa.sampleInBall_total] at ha
    split at ha
    · rw [← Option.some.inj ha]; simp only [pickAt, challenge]
    · cases ha

end Refine.GlazeJoined.Steers
