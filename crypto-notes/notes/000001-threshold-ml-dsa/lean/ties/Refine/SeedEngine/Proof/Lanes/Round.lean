import Refine.SeedEngine.Statement.Long
import Refine.Mldsa.Proof.KeccakRound
import Fips204.Proof.Keccak
/-! # The permutation on each lane -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open Fips204.Keccak (Lane offset)
open Refine.Mldsa.Round (dcol prt_at chi_at parity_lt lane_ext)
namespace Round

abbrev Words := Array (Array U64 4#usize) 25#usize
/-- Word w of state l. -/
def rd (a : Words) (l w : ℕ) : U64 := (a.val[w]!).val[l]!
def sideOf (a : Words) (l : ℕ) : State := Vector.ofFn fun i => (rd a l i.val).bv
theorem lane_sideOf (a : Words) (l w : ℕ) (h : w < 25) : Fips204.Keccak.lane (sideOf a l) w = (rd a l w).bv := by simp [Fips204.Keccak.lane, sideOf, h]
/-- A write of word w of state l. -/
def put (o : Words) (w l : Usize) (v : U64) : Words := o.set w ((o.val[w.val]!).set l v)
theorem rd_put (o : Words) (w l : Usize) (v : U64) (hw : w.val < 25) (hl : l.val < 4) (l' w' : ℕ) :
    rd (put o w l v) l' w' = if w' = w.val ∧ l' = l.val then v else rd o l' w' := by
  have h1 : w.val < o.val.length := by simpa using hw
  have h2 : l.val < (o.val[w.val]!).val.length := by simpa using hl
  unfold rd put
  rw [Array.set_val_eq]
  by_cases e : w' = w.val
  · subst e
    rw [getElem!_pos (o.val.set _ _) _ (by simpa using hw), List.getElem_set_self, Array.set_val_eq]
    by_cases e' : l' = l.val
    · subst e'; rw [getElem!_pos (List.set _ _ _) _ (by simpa using hl), List.getElem_set_self, if_pos ⟨rfl, rfl⟩]
    · rw [if_neg fun x => e' x.2]; simp [List.getElem!_eq_getElem?_getD, Ne.symm e']
  · rw [if_neg fun x => e x.1]; simp [List.getElem!_eq_getElem?_getD, Ne.symm e]

theorem lift_bind {α β : Type} (x : α) (f : α → Result β) : (Std.lift x >>= f) = f x := by simp [Std.lift]
theorem index_bind {α β : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (f : α → Result β) (h : i.val < n.val) :
    (Array.index_usize a i >>= f) = f (a.val[i.val]!) := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec a i (by simpa using h))
  rw [e, bind_tc_ok, getElem!_pos a.val i.val (by simpa using h)]
theorem update_bind {α β : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α) (f : Array α n → Result β) (h : i.val < n.val) :
    (Array.update a i v >>= f) = f (a.set i v) := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.update_spec a i v (by simpa using h))
  rw [e, bind_tc_ok]
theorem mut_bind {α β : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (f : α × (α → Array α n) → Result β)
    (h : i.val < n.val) : (Array.index_mut_usize a i >>= f) = f (a.val[i.val]!, a.set i) := by
  obtain ⟨⟨x, b⟩, e, h1, h2⟩ := spec_imp_exists (Array.index_mut_usize_spec a i (by simpa using h))
  rw [e, bind_tc_ok, getElem!_pos a.val i.val (by simpa using h), h1, h2]

/-- The offsets of rho, by word. -/
def off (i : ℕ) : ℕ := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14].getD i 0
theorem offset_off : ∀ f < 5, ∀ x < 5, offset f x = off (f + 5 * x) := by decide +kernel
def par (f : ℕ → Lane) (x : ℕ) : Lane := f x ^^^ f (x + 5) ^^^ f (x + 10) ^^^ f (x + 15) ^^^ f (x + 20)
def spun (f : ℕ → Lane) (x y : ℕ) : Lane :=
  (f ((x + 3 * y) % 5 + 5 * x) ^^^ (par f (((x + 3 * y) % 5 + 4) % 5) ^^^ (par f (((x + 3 * y) % 5 + 1) % 5)).rotateLeft 1)).rotateLeft
    (off ((x + 3 * y) % 5 + 5 * x))
def mixed (f : ℕ → Lane) (w : ℕ) : Lane :=
  spun f (w % 5) (w / 5) ^^^ (~~~spun f ((w % 5 + 1) % 5) (w / 5) &&& spun f ((w % 5 + 2) % 5) (w / 5))
theorem lane_round (A : State) (c : Lane) (f : ℕ → Lane) (hf : ∀ w < 25, Fips204.Keccak.lane A w = f w) (w : ℕ) (hw : w < 25) :
    Fips204.Keccak.lane (Fips204.Keccak.round A c) w = if w = 0 then mixed f w ^^^ c else mixed f w := by
  have p : ∀ x < 5, Fips204.Keccak.parity A x = par f x := fun x hx => by
    rw [parity_lt A x hx, par, hf _ (by omega), hf _ (by omega), hf _ (by omega), hf _ (by omega), hf _ (by omega)]
  have m : ∀ x < 5, ∀ y < 5, Fips204.Keccak.lane (Fips204.Keccak.pi (Fips204.Keccak.rho (Fips204.Keccak.theta A))) (x + 5 * y) = spun f x y :=
    fun x hx y hy => by
      rw [prt_at A x y _ hx hy rfl, spun, dcol, p _ (by omega), p _ (by omega), hf _ (by omega), offset_off _ (by omega) _ hx]
  have k : Fips204.Keccak.lane (Fips204.Keccak.chi (Fips204.Keccak.pi (Fips204.Keccak.rho (Fips204.Keccak.theta A)))) w = mixed f w := by
    conv_lhs => rw [show w = w % 5 + 5 * (w / 5) by omega]
    rw [chi_at _ _ _ (by omega) (by omega), m _ (by omega) _ (by omega), m _ (by omega) _ (by omega), m _ (by omega) _ (by omega), mixed]
  rw [← k, Fips204.Keccak.round, Fips204.Keccak.iota]
  generalize Fips204.Keccak.chi _ = B
  split_ifs with h
  · subst h; simp [Fips204.Keccak.lane]
  · simp [Fips204.Keccak.lane, hw, Ne.symm h]

theorem put_eq (o : Words) (w l : Usize) (v : U64) : o.set w ((o.val[w.val]!).set l v) = put o w l v := rfl
theorem rd_eq (a : Words) (w l : Usize) : (a.val[w.val]!).val[l.val]! = rd a l.val w.val := rfl
theorem bv_xor (x y : U64) : (x ^^^ y).bv = x.bv ^^^ y.bv := rfl
theorem bv_and (x y : U64) : (x &&& y).bv = x.bv &&& y.bv := rfl
theorem bv_not (x : U64) : (~~~x).bv = ~~~x.bv := rfl
theorem bv_rot (x : U64) (n : U32) : (core.num.U64.rotate_left x n).bv = x.bv.rotateLeft n.val := rfl
theorem rot_zero (x : Lane) : x.rotateLeft 0 = x := by
  simp [BitVec.rotateLeft, BitVec.rotateLeftAux, BitVec.ushiftRight_eq_zero]
/-- Writes of all words of state l. -/
theorem all_put (o : Words) (l : Usize) (hl : l.val < 4) (f : ℕ → Lane) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : U64)
    (h0 : v0.bv = f 0) (h1 : v1.bv = f 1) (h2 : v2.bv = f 2) (h3 : v3.bv = f 3) (h4 : v4.bv = f 4)
    (h5 : v5.bv = f 5) (h6 : v6.bv = f 6) (h7 : v7.bv = f 7) (h8 : v8.bv = f 8) (h9 : v9.bv = f 9)
    (h10 : v10.bv = f 10) (h11 : v11.bv = f 11) (h12 : v12.bv = f 12) (h13 : v13.bv = f 13) (h14 : v14.bv = f 14)
    (h15 : v15.bv = f 15) (h16 : v16.bv = f 16) (h17 : v17.bv = f 17) (h18 : v18.bv = f 18) (h19 : v19.bv = f 19)
    (h20 : v20.bv = f 20) (h21 : v21.bv = f 21) (h22 : v22.bv = f 22) (h23 : v23.bv = f 23) (h24 : v24.bv = f 24)
    (l' w : ℕ) (hw : w < 25) : (rd (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put o 0#usize l v0) 1#usize l v1) 2#usize l v2) 3#usize l v3) 4#usize l v4)
      5#usize l v5) 6#usize l v6) 7#usize l v7) 8#usize l v8) 9#usize l v9)
      10#usize l v10) 11#usize l v11) 12#usize l v12) 13#usize l v13) 14#usize l v14)
      15#usize l v15) 16#usize l v16) 17#usize l v17) 18#usize l v18) 19#usize l v19)
      20#usize l v20) 21#usize l v21) 22#usize l v22) 23#usize l v23) 24#usize l v24) l' w).bv = if l' = l.val then f w else (rd o l' w).bv := by
  iterate 25 rw [rd_put _ _ _ _ (by decide) hl]
  simp only [UScalar.ofNatCore_val_eq]
  by_cases c : l' = l.val
  · simp only [c, and_true, if_true]
    interval_cases w <;> simp only [Nat.reduceEqDiff, if_true, if_false, *]
  · simp only [c, and_false, if_false]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem body_spec (a o : Words) (rc : U64) (l : Usize) (it it') (hl : l.val < 4) (e : nextOf it = ok (some l, it')) :
    lanes.round_loop.body a rc it o ⦃ r => ∃ o', r = .cont (it', o') ∧ ∀ l' < 4, sideOf o' l' =
      if l' = l.val then Fips204.Keccak.round (sideOf a l') rc.bv else sideOf o l' ⦄ := by
  have hl' : l.val < (4#usize).val := hl
  unfold lanes.round_loop.body
  rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from e, bind_tc_ok, uncurry_apply_pair]
  dsimp only
  simp (maxSteps := 3000000) (disch := first | exact hl' | decide) only [↓lift_bind, ↓index_bind, rd_eq]
  simp (maxSteps := 3000000) (disch := first | exact hl' | decide) only [mut_bind, uncurry_apply_pair, update_bind, put_eq]
  refine (spec_ok _).2 ⟨_, rfl, fun l' h' => lane_ext fun w hw => ?_⟩
  rw [lane_sideOf _ _ _ hw]
  refine (all_put o l hl (fun w => if w = 0 then mixed (fun w => (rd a l.val w).bv) w ^^^ rc.bv else mixed (fun w => (rd a l.val w).bv) w)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ l' w hw).trans ?last
  case last =>
    split_ifs with c h
    · rw [c, lane_round _ _ _ (lane_sideOf a _) w hw, if_pos h]
    · rw [c, lane_round _ _ _ (lane_sideOf a _) w hw, if_neg h]
    · rw [lane_sideOf _ _ _ hw]
  all_goals
    simp only [Nat.reduceEqDiff, if_true, if_false, mixed, spun, par, off, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd,
      Nat.reduceMul, bv_xor, bv_and, bv_not, bv_rot, UScalar.ofNatCore_val_eq, List.getD_cons_succ, List.getD_cons_zero, rot_zero]

set_option maxRecDepth 100000 in
theorem round_spec (a o : Words) (rc : U64) :
    lanes.round a o rc ⦃ r => ∀ l < 4, sideOf r l = Fips204.Keccak.round (sideOf a l) rc.bv ⦄ := by
  have h4 : lanes.LANES.val = 4 := by simp [lanes.LANES]
  unfold lanes.round lanes.round_loop
  refine index_loop _ (fun k (s : Words) => ∀ l < k, l < 4 → sideOf s l = Fips204.Keccak.round (sideOf a l) rc.bv) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro l it it' s hl e hs
    refine spec_mono (body_spec a s rc l it it' (by omega) e) ?_
    rintro _ ⟨s', rfl, h⟩
    refine ⟨s', rfl, fun k hk h4 => ?_⟩
    rw [h k h4]
    split_ifs with c
    · rfl
    · exact hs k (by omega) h4
  · intro it it' s e hs
    show lanes.round_loop.body a rc it s ⦃ _ ⦄
    unfold lanes.round_loop.body
    rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨s, rfl, fun l hl => hs l (by omega) hl⟩

theorem rc_same : lanes.RC = mldsa.keccak.RC := by unfold lanes.RC mldsa.keccak.RC; rfl

open Refine.Mldsa.Round (rounds rounds_succ rc_get) in
theorem permute_words (a e : Words) : lanes.permute a e ⦃ r _ => ∀ l < 4, sideOf r l = keccakF (sideOf a l) ⦄ := by
  unfold lanes.permute lanes.permute_loop
  have hl : mldsa.keccak.RC.val.length = 24 := by simp
  refine index_loop _ (fun k (q : Words × Words) => ∀ l < 4, sideOf q.1 l = rounds 0 (2 * k) (sideOf a l)) _ _ _ _ (by simp)
    (fun _ _ => rfl) ?_ ?_
  · rintro i it it' ⟨a1, e1⟩ hi e h2
    simp only [lanes.permute_loop.body, e, bind_tc_ok, rc_same]
    have hi' : i.val < 12 := by simpa using hi
    step as ⟨i1, hi1⟩
    step as ⟨c, hc⟩
    step with round_spec a1 e1 c as ⟨e2, he2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨c', hc'⟩
    step with round_spec e2 a1 c' as ⟨a2, ha2⟩
    refine ⟨(a2, e2), rfl, fun l hl => ?_⟩
    rw [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega, rounds_succ, rounds_succ, ← h2 l hl, ha2 l hl, he2 l hl, hc, hc',
      rc_get, rc_get, show 0 + 2 * i.val = i1.val by omega, show 0 + (2 * i.val + 1) = i4.val by omega]
  · rintro it it' ⟨a1, e1⟩ e h2
    simp only [lanes.permute_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨(a1, e1), rfl, fun l hl => (h2 l hl).trans ?_⟩
    rw [Fips204.Keccak.keccakF_eq_keccakP, Fips204.Keccak.keccakP_form le_rfl]
    rfl

end Round

@[step] theorem permute_spec (s : lanes.States) : lanes.States.permute s ⦃ r => ∀ l < 4, side r l = keccakF (side s l) ⦄ := by
  unfold lanes.States.permute
  step with Round.permute_words s.words s.between as ⟨a, b, h⟩
  exact h

end Refine.SeedEngine.Proof
