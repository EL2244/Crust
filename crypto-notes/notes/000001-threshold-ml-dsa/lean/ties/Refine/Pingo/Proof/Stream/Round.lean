import Refine.Pingo.Statement.Values
import Refine.Mldsa.Proof.Keccak
/-! # A round and the permutation on four lanes -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (State keccakP constant offset)
open Mldsa.Round (lane_ext prt_at chi_at dcol parity_lt rounds rounds_succ rotl_bv)
namespace Four

abbrev Table := Std.Array Lanes 25#usize
theorem idx {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec a i (by simpa using h))
  rw [e, getElem!_pos]
theorem upd {T : Type} {N : Usize} (a : Std.Array T N) (i : Usize) (v : T) (h : i.val < N.val) : Array.update a i v = ok (a.set i v) := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.update_spec a i v (by simpa using h))
  exact e
theorem idx_mut {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]!, a.set i) := by
  simp only [Array.index_mut_usize, idx a i h, bind_tc_ok]
theorem get_set {T : Type} [Inhabited T] {N : Usize} (w : Std.Array T N) (i : Usize) (v : T) (j : ℕ) (h : i.val < N.val) :
    (w.set i v).val[j]! = if j = i.val then v else w.val[j]! := by
  have hs : w.val.length = N.val := by simp
  rw [Array.set_val_eq]
  by_cases e : j = i.val
  · subst e; rw [if_pos rfl, getElem!_pos _ _ (by simpa using h)]; simp
  · rw [if_neg e]; simp [List.getElem!_eq_getElem?_getD, Ne.symm e]

/-- The word of lane l at place i, and the table with this word replaced. -/
def get (s : Table) (i l : ℕ) : U64 := (s.val[i]!).val[l]!
def put (s : Table) (i l : Usize) (v : U64) : Table := s.set i ((s.val[i.val]!).set l v)
theorem put_def (s : Table) (i l : Usize) (v : U64) : s.set i ((s.val[i.val]!).set l v) = put s i l v := rfl
theorem get_def (s : Table) (i l : ℕ) : (s.val[i]!).val[l]! = get s i l := rfl
theorem get_put (s : Table) (i l : Usize) (v : U64) (j m : ℕ) (hi : i.val < 25) (hl : l.val < 4) :
    get (put s i l v) j m = if j = i.val ∧ m = l.val then v else get s j m := by
  unfold get put
  rw [get_set _ _ _ _ hi]
  by_cases e : j = i.val
  · rw [if_pos e, get_set _ _ _ _ hl, e]; simp
  · simp [e]
theorem lane_get (s : Table) (l j : ℕ) (h : j < 25) : Fips204.Keccak.lane (lane s l) j = (get s j l).bv := by
  simp [Fips204.Keccak.lane, lane, get, h]
theorem lane_of {s : Table} {l : ℕ} {A : State} (h : ∀ j < 25, (get s j l).bv = Fips204.Keccak.lane A j) : lane s l = A :=
  lane_ext fun j hj => by rw [lane_get _ _ _ hj, h j hj]
theorem lane_put (s : Table) (i l : Usize) (v : U64) (m : ℕ) (hi : i.val < 25) (hl : l.val < 4) :
    lane (put s i l v) m = if m = l.val then (lane s m).setIfInBounds i.val v.bv else lane s m := by
  refine lane_of fun j hj => ?_
  rw [get_put _ _ _ _ _ _ hi hl]
  by_cases e : m = l.val
  · rw [if_pos e, Mldsa.Round.lane_set, lane_get _ _ _ hj]
    by_cases f : j = i.val
    · simp [e, f, hi]
    · simp [f, Ne.symm f]
  · simp [e, lane_get _ _ _ hj]

/-- theta, rho and pi at one place. -/
def turned (A : State) (x y : ℕ) : BitVec 64 :=
  (Fips204.Keccak.lane A ((x + 3 * y) % 5 + 5 * x) ^^^ dcol A ((x + 3 * y) % 5)).rotateLeft (offset ((x + 3 * y) % 5) x)
theorem round_at (A : State) (c : BitVec 64) (j : ℕ) (h : j < 25) : Fips204.Keccak.lane (Fips204.Keccak.round A c) j =
    let v := turned A (j % 5) (j / 5) ^^^ (~~~turned A ((j % 5 + 1) % 5) (j / 5) &&& turned A ((j % 5 + 2) % 5) (j / 5))
    if j = 0 then v ^^^ c else v := by
  have e := chi_at (Fips204.Keccak.pi (Fips204.Keccak.rho (Fips204.Keccak.theta A))) (j % 5) (j / 5) (by omega) (by omega)
  rw [prt_at _ _ _ _ (by omega) (by omega) rfl, prt_at _ _ _ _ (by omega) (by omega) rfl, prt_at _ _ _ _ (by omega) (by omega) rfl,
    show j % 5 + 5 * (j / 5) = j by omega] at e
  simp only [turned, ← e, Fips204.Keccak.round, Fips204.Keccak.iota]
  split_ifs with z
  · subst z; simp [Fips204.Keccak.lane]
  · simp [Fips204.Keccak.lane, h, Ne.symm z]
theorem offsets : ∀ x y, x < 5 → y < 5 → offset x y = (([[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]] : List (List ℕ)).getD x []).getD y 0 := fun x y hx hy => by
  interval_cases x <;> interval_cases y <;> decide +kernel

theorem head {α β : Type} {m : Result α} {x : α} {f : α → Result β} {P : β → Prop} (h : m = ok x) (k : f x ⦃ P ⦄) :
    (m >>= f) ⦃ P ⦄ := by rw [h, bind_tc_ok]; exact k
theorem head2 {α γ β : Type} {m : Result (α × γ)} {x : α} {y : γ} {f : α → γ → Result β} {P : β → Prop} (h : m = ok (x, y))
    (k : f x y ⦃ P ⦄) : (m >>= uncurry f) ⦃ P ⦄ := by rw [h, bind_tc_ok]; exact k

theorem rot_zero (x : BitVec 64) : x.rotateLeft 0 = x := by
  simp [BitVec.rotateLeft, BitVec.rotateLeftAux, BitVec.ushiftRight_eq_zero (x := x) (le_refl 64)]
theorem lift_eq {α : Type} (x : α) : lift x = ok x := rfl
theorem idx_put (s : Table) (i l j : Usize) (v : U64) (h : j.val < 25) : Array.index_mut_usize (s.set i ((s.val[i.val]!).set l v)) j =
    ok ((put s i l v).val[j.val]!, (put s i l v).set j) := idx_mut _ j h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem body_spec (a o : Table) (c : U64) (l : Usize) (hl : l.val < 4) {it it'} (e : nextOf it = ok (some l, it')) :
    stream.round_loop.body a c it o ⦃ r => ∃ o', r = .cont (it', o') ∧
      ∀ m, lane o' m = if m = l.val then Fips204.Keccak.round (lane a m) c.bv else lane o m ⦄ := by
  have hl' : l.val < (4#usize : Usize).val := hl
  unfold stream.round_loop.body
  refine head2 e ?_
  dsimp only
  repeat first
    | with_reducible refine head (lift_eq _) ?_
    | with_reducible refine head (idx _ l hl') ?_
    | with_reducible refine head (idx a _ (by with_unfolding_all decide)) ?_
    | with_reducible refine head (upd _ l _ hl') ?_
    | with_reducible refine head2 (idx_put _ _ _ _ _ (by with_unfolding_all decide)) ?_
    | with_reducible refine head2 (idx_mut o _ (by with_unfolding_all decide)) ?_
  rw [put_def]
  simp only [get_def]
  refine (spec_ok _).2 ⟨_, rfl, fun m => lane_of fun j hj => ?_⟩
  iterate 25 rw [get_put _ _ _ _ j m (by decide) hl]
  by_cases hm : m = l.val
  · subst hm
    simp only [and_true, if_true]
    rw [round_at _ _ _ hj]
    interval_cases j <;>
      simp (config := {maxSteps := 1000000}) (disch := decide) only [turned, dcol, parity_lt, offsets, lane_get, rotl_bv, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd,
        Nat.reduceMul, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one,
        reduceIte, List.getD_cons_succ, List.getD_cons_zero, UScalar.bv_xor, UScalar.bv_and, UScalar.bv_not,
        UScalar.ofNatCore_val_eq, rot_zero]
  · simp only [hm, and_false, if_false, lane_get _ _ _ hj]

set_option maxRecDepth 20000 in
theorem body_done (a o : Table) (c : U64) {it it'} (e : nextOf it = ok (none, it')) :
    stream.round_loop.body a c it o ⦃ r => r = .done o ⦄ := by
  unfold stream.round_loop.body
  exact head2 e ((spec_ok _).2 rfl)
theorem round_spec (a o : Table) (c : U64) :
    stream.round a o c ⦃ r => ∀ m < 4, lane r m = Fips204.Keccak.round (lane a m) c.bv ⦄ := by
  unfold stream.round stream.round_loop
  have e4 : stream.LANES.val = 4 := by simp [stream.LANES]
  refine index_loop _ (fun k s => ∀ m < k, lane s m = Fips204.Keccak.round (lane a m) c.bv) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    refine spec_mono (body_spec a s c i (by omega) e) ?_
    rintro _ ⟨o', rfl, h⟩
    refine ⟨o', rfl, fun m hm => ?_⟩
    rw [h m]; split_ifs with z
    · rfl
    · exact hs m (by omega)
  · intro it it' s e hs
    exact spec_mono (body_done a s c e) fun r hr => ⟨s, hr, by rwa [e4] at hs⟩

theorem rc_get (i : ℕ) (h : i < 24) : (stream.RC.val[i]!).bv = constant i := by
  have : ∀ i < 24, (stream.RC.val[i]!).bv = constant i := by unfold stream.RC; decide +kernel
  exact this i h
theorem permute_spec (a b : Table) : stream.permute a b ⦃ a' _ => ∀ l < 4, lane a' l = keccakP 24 (lane a l) ⦄ := by
  unfold stream.permute stream.permute_loop
  refine index_loop _ (fun k (q : Table × Table) => ∀ l < 4, lane q.1 l = rounds 0 (2 * k) (lane a l)) _ _ _ _ (by simp)
    (fun l _ => rfl) ?_ ?_
  · rintro i it it' ⟨a1, e1⟩ hi e h
    simp only [stream.permute_loop.body, e, bind_tc_ok]
    have hi' : i.val < 12 := by simpa using hi
    step as ⟨i1, hi1⟩
    rw [idx _ _ (by simp; omega), bind_tc_ok]
    step with round_spec a1 e1 as ⟨e2, he2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    rw [idx _ _ (by simp; omega), bind_tc_ok]
    step with round_spec e2 a1 as ⟨a2, ha2⟩
    refine ⟨(a2, e2), rfl, fun l hl => ?_⟩
    rw [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega, rounds_succ, rounds_succ, ← h l hl, ha2 l hl, he2 l hl,
      rc_get _ (by omega), rc_get _ (by omega), show 0 + 2 * i.val = i1.val by omega, show 0 + (2 * i.val + 1) = i4.val by omega]
  · rintro it it' ⟨a1, e1⟩ e h
    simp only [stream.permute_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨(a1, e1), rfl, fun l hl => (h l hl).trans (Fips204.Keccak.keccakP_form le_rfl _).symm⟩

end Four
end Refine.Pingo
