import Refine.Pingo.Proof.Store.Base
/-! # Sums of pieces, modulo 2^64 -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read Took AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Coin (Row)
open Finset
namespace Sto
abbrev Row64 := Std.Array I64 256#usize
abbrev Row32 := Std.Array I32 256#usize
theorem z_cast (x : I32) : z (IScalar.cast .I64 x) = (x.val : ℤ) := by rw [z]; congr 1; scalar_tac

theorem add_row (src : Row32) (dst : Slice I64) (h : dst.val.length = 256) : ramp.Ramp.add_pieces_loop0_loop0_loop0_loop0 ⟨0#usize, 256#usize⟩ src dst ⦃ r =>
    r.val.length = 256 ∧ ∀ i < 256, z r.val[i]! = z dst.val[i]! + ((src.val[i]!).val : ℤ) ⦄ := by
  unfold ramp.Ramp.add_pieces_loop0_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Slice I64) => r.val.length = 256 ∧ ∀ i < 256, z r.val[i]! = z dst.val[i]! + if i < k then (((src.val[i]!).val : ℤ) : Z64) else 0)
    _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi' : i.val < 256 := hi
    simp only [ramp.Ramp.add_pieces_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step with sget r i (by omega) as ⟨x, ex⟩
    step with aget src i hi as ⟨y, ey⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, h1], fun u hu => ?_⟩
    rw [er, Slice.set_val_eq, bang_set _ _ _ _ (by omega)]
    split
    · subst u; rw [z_add, z_cast, ex, ey, h2 _ hi']; simp
    · rw [h2 u hu]; congr 1; split_ifs <;> first | rfl | omega
  · rintro it it' r e ⟨h1, h2⟩
    simp only [ramp.Ramp.add_pieces_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => (h2 i hi).trans (by rw [if_pos (show i < (256#usize).val from hi)])⟩

variable {g : ramp.Ramp} {m : ℕ} (hW : ramp.Ramp.width g ⦃ w => w.val = m * 2816 ⦄) (hm : m ≤ 9) (list H : Slice U64) (hl : list.val.length ≤ 25)
  (hc : ∀ u ∈ H.val, ∀ a ∈ list.val, 0 < pop (u.val &&& a.val) ∧ pop (u.val &&& a.val) ≤ m)
/-- The class of the holders u in the list a, from 0. -/
def cls (u a : U64) : ℕ := pop (u.val &&& a.val) - 1
/-- The place of value i of polynomial j in class c of list a. -/
def spot (m a c j i : ℕ) : ℕ := a * (m * 2816) + c * 2816 + 256 * j + i
theorem spot_inj {m a c j i a' c' j' i' : ℕ} (hc : c < m) (hc' : c' < m) (hj : j < 11) (hj' : j' < 11) (hi : i < 256) (hi' : i' < 256)
    (h : spot m a c j i = spot m a' c' j' i') : a = a' ∧ c = c' ∧ j = j' ∧ i = i' := by
  unfold spot at h
  have e : a * m + c = a' * m + c' := by
    have : (a * m + c) * 2816 + (256 * j + i) = (a' * m + c') * 2816 + (256 * j' + i') := by linarith
    omega
  have : a = a' := by
    have h1 := congrArg (· / m) e
    simp only [Nat.mul_comm _ m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hc'] at h1
    omega
  subst this
  omega
theorem spot_lt {m a c j i n : ℕ} (ha : a < n) (hc : c < m) (hj : j < 11) (hi : i ≤ 256) : spot m a c j i ≤ n * (m * 2816) := by
  unfold spot
  have : (a + 1) * (m * 2816) ≤ n * (m * 2816) := Nat.mul_le_mul_right _ ha
  have : (c + 1) * 2816 ≤ m * 2816 := Nat.mul_le_mul_right _ hc
  nlinarith
/-- s' is s with f added. -/
def Added (m n : ℕ) (s s' : List I64) (f : ℕ → ℕ → ℕ → ℕ → Z64) : Prop := s'.length = s.length ∧
  ∀ a < n, ∀ c < m, ∀ j < 11, ∀ i < 256, z s'[spot m a c j i]! = z s[spot m a c j i]! + f a c j i
theorem Added.trans {m n s s' s'' f f' f''} (h : Added m n s s' f) (h' : Added m n s' s'' f') (e : ∀ a < n, ∀ c < m, ∀ j < 11, ∀ i < 256, f'' a c j i = f a c j i + f' a c j i) :
    Added m n s s'' f'' := ⟨h'.1.trans h.1, fun a ha c hc j hj i hi => by rw [h'.2 a ha c hc j hj i hi, h.2 a ha c hc j hj i hi, e a ha c hc j hj i hi, add_assoc]⟩
theorem Added.refl {m n s f} (e : ∀ a c j i, f a c j i = 0) : Added m n s s f := ⟨rfl, fun a _ c _ j _ i _ => by rw [e, add_zero]⟩

include hW hm hl hc
theorem add_lists (hw : Words64) (s : Slice I64) (ls : s.val.length = list.val.length * (m * 2816)) (j u : Usize) (hj : j.val < 11) (hu : u.val < H.val.length) (src : Row32) :
    ramp.Ramp.add_pieces_loop0_loop0_loop0 ⟨0#usize, list.len⟩ g list H s j u src ⦃ r => Added m list.val.length s.val r.val fun a c j' i =>
      if c = cls H.val[u.val]! list.val[a]! ∧ j' = j.val then ((src.val[i]!).val : ℤ) else 0 ⦄ := by
  have big := hw.max
  unfold ramp.Ramp.add_pieces_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Slice I64) => Added m list.val.length s.val r.val fun a c j' i =>
    if a < k ∧ c = cls H.val[u.val]! list.val[a]! ∧ j' = j.val then ((src.val[i]!).val : ℤ) else 0) _ _ _ _ (by simp) (.refl (by simp)) ?_ ?_
  · intro a it it' r ha e h
    have ha' : a.val < list.val.length := ha
    simp only [ramp.Ramp.add_pieces_loop0_loop0_loop0.body, e, bind_tc_ok, lift, size_eq]
    step with sget H u hu as ⟨x, ex⟩
    step with sget list a ha' as ⟨y, ey⟩
    step with count_spec (x &&& y) as ⟨p, ep⟩
    obtain ⟨c1, c2⟩ := hc x (ex ▸ bang_mem hu) y (ey ▸ bang_mem ha')
    rw [UScalar.val_and] at ep
    have vp : (UScalar.cast .Usize p).val = p.val := by scalar_tac
    step as ⟨c, ec, _⟩
    have vc : c.val = cls H.val[u.val]! list.val[a.val]! := by rw [ec, vp, ep, cls, ex, ey]
    have cm : c.val < m := by omega
    step with hW as ⟨w, ew⟩
    have b1 := spot_lt ha' cm hj le_rfl
    have b2 : list.val.length * (m * 2816) ≤ 25 * (9 * 2816) := Nat.mul_le_mul hl (by omega)
    unfold spot at b1
    step as ⟨x6, e6⟩
    · rw [ew]; omega
    step as ⟨x8, e8⟩
    rw [ew] at e6
    step as ⟨x9, e9⟩
    step as ⟨x10, e10⟩
    step as ⟨at', e11⟩
    step as ⟨x11, e12⟩
    have va : at'.val = spot m a.val c.val j.val 0 := by unfold spot; omega
    have lr : r.val.length = list.val.length * (m * 2816) := h.1.trans ls
    step as ⟨dst, back, d1, d2, d3⟩
    step with add_row src dst (by have : dst.val.length = _ := d2; omega) as ⟨dst', l', h'⟩
    refine ⟨_, rfl, h.trans (f' := fun a' c' j' i => if a' = a.val ∧ c' = c.val ∧ j' = j.val then ((src.val[i]!).val : ℤ) else 0)
      ⟨by rw [d3]; simp, fun a' ha1 c' hc1 j' hj1 i hi => ?_⟩ fun a' _ c' _ j' _ i _ => ?_⟩
    · rw [d3, Slice.setSlice!_val]
      dsimp only
      split
      · next q =>
        obtain ⟨rfl, rfl, rfl⟩ := q
        have sp : spot m a.val c.val j.val i = at'.val + i := by unfold spot at va ⊢; omega
        rw [sp, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left, h' i hi, d1, List.getElem!_slice _ _ _ _ (by omega)]
      · next q =>
        rw [add_zero, List.getElem!_setSlice!_same _ _ _ _ ?_]
        by_contra n
        have : spot m a' c' j' i = spot m a.val c.val j.val (spot m a' c' j' i - at'.val) := by unfold spot at va n ⊢; omega
        have := spot_inj hc1 cm hj1 hj hi (by omega) this
        exact q ⟨this.1, this.2.1, this.2.2.1⟩
    · by_cases q : a' = a.val
      · subst q; simp [vc]
      · simp only [q, false_and, if_false, add_zero, show a' < a.val + 1 ↔ a' < a.val by omega]
  · intro it it' r e h
    simp only [ramp.Ramp.add_pieces_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun a ha c hc j hj i hi => (h.2 a ha c hc j hj i hi).trans (by simp [ha])⟩

theorem add_pieces_spec (hw : Words64) (P : Slice Row32) (lp : 11 * H.val.length ≤ P.val.length) (s : Slice I64) (ls : s.val.length = list.val.length * (m * 2816)) :
    ramp.Ramp.add_pieces g list H P s ⦃ r => Added m list.val.length s.val r.val fun a c j i =>
      ∑ u ∈ range H.val.length, if c = cls H.val[u]! list.val[a]! then (((cell P.val (11 * u + j) i).val : ℤ) : Z64) else 0 ⦄ := by
  unfold ramp.Ramp.add_pieces ramp.Ramp.add_pieces_loop0
  simp only [Dr.L_eq, Dr.K_eq, Dr.eleven, bind_tc_ok]
  refine index_loop _ (fun k (r : Slice I64) => Added m list.val.length s.val r.val fun a c j i => if j < k then
    ∑ u ∈ range H.val.length, if c = cls H.val[u]! list.val[a]! then (((cell P.val (11 * u + j) i).val : ℤ) : Z64) else 0 else 0) _ _ _ _ (by simp) (.refl (by simp)) ?_ ?_
  · intro j it it' r hj e h
    have hj' : j.val < 11 := hj
    simp only [ramp.Ramp.add_pieces_loop0.body, e, bind_tc_ok]
    have inner : ramp.Ramp.add_pieces_loop0_loop0 ⟨0#usize, H.len⟩ g list H P r j ⦃ r' => Added m list.val.length r.val r'.val fun a c j' i =>
        ∑ u ∈ range H.val.length, if c = cls H.val[u]! list.val[a]! ∧ j' = j.val then (((cell P.val (11 * u + j.val) i).val : ℤ) : Z64) else 0 ⦄ := by
      unfold ramp.Ramp.add_pieces_loop0_loop0
      refine index_loop _ (fun k (r' : Slice I64) => Added m list.val.length r.val r'.val fun a c j' i =>
        ∑ u ∈ range k, if c = cls H.val[u]! list.val[a]! ∧ j' = j.val then (((cell P.val (11 * u + j.val) i).val : ℤ) : Z64) else 0) _ _ _ _ (by simp) (.refl (by simp)) ?_ ?_
      · intro u it it' r' hu e h'
        have hu' : u.val < H.val.length := hu
        have : P.val.length ≤ Usize.max := by scalar_tac
        simp only [ramp.Ramp.add_pieces_loop0_loop0.body, e, bind_tc_ok, Dr.L_eq, Dr.K_eq, Dr.eleven]
        step as ⟨x3, e3⟩
        step as ⟨x4, e4⟩
        step with sget P x4 (by omega) as ⟨src, es⟩
        step with add_lists hW hm list H hl hc hw r' (h'.1.trans (h.1.trans ls)) j u hj' hu' src as ⟨r2, h2⟩
        exact ⟨_, rfl, h'.trans h2 fun a _ c _ j' _ i _ => by rw [sum_range_succ, es, e4, e3]; rfl⟩
      · intro it it' r' e h'
        simp only [ramp.Ramp.add_pieces_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h'⟩
    step with inner as ⟨r', h'⟩
    refine ⟨_, rfl, h.trans h' fun a _ c _ j' _ i _ => ?_⟩
    by_cases q : j' = j.val
    · subst q; simp
    · simp only [q, and_false, if_false, sum_const_zero, add_zero, show j' < j.val + 1 ↔ j' < j.val by omega]
  · intro it it' r e h
    simp only [ramp.Ramp.add_pieces_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun a ha c hc j hj i hi => (h.2 a ha c hc j hj i hi).trans (by simp [hj])⟩

end Sto

end Refine.Pingo
