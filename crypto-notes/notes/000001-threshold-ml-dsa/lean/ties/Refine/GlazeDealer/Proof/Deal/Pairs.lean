import Refine.GlazeDealer.Statement.Deal
import Refine.Glaze.Proof.Draw.Stream
import Refine.Glaze.Proof.Answer.Respond
import Rust.Std.SpecLoop
/-! # The keys of the pairs -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


/-- The count of pairs whose lower party is below i. -/
def before (n : ℕ) : ℕ → ℕ | 0 => 0 | i + 1 => before n i + (n - i - 1)
theorem place_eq : ∀ n ≤ 25, ∀ x ∈ couples n, (couples n).idxOf x = before n x.1 + (x.2 - x.1 - 1) := by decide +kernel
theorem place {n a b : ℕ} (hn : n ≤ 25) (h : a < b) (hb : b < n) : (couples n).idxOf (a, b) = before n a + (b - a - 1) :=
  place_eq n hn (a, b) (by simp [couples]; omega)
/-- The table holds g. -/
def Table (n : ℕ) (P : Vec (Vec Seed)) (g : ℕ → ℕ → Bytes) : Prop :=
  P.val.length = n ∧ ∀ a < n, (P.val[a]!).val.length = n ∧ ∀ b < n, bytes ((P.val[a]!).val[b]!).val = g a b
theorem Table.set {n P g} (h : Table n P g) (i j : Usize) (hi : i.val < n) (hj : j.val < n) (x : Seed) :
    Table n (P.set i ((P.val[i.val]!).set j x)) fun a b => if a = i.val ∧ b = j.val then bytes x.val else g a b := by
  refine ⟨by simp [h.1], fun a ha => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, Ans.get_set _ _ _ _ (by rw [h.1]; exact hi)]
  by_cases c : a = i.val
  · rw [if_pos c, alloc.vec.Vec.set_val_eq]
    refine ⟨by rw [List.length_set, (h.2 _ hi).1], fun b hb => ?_⟩
    rw [Ans.get_set _ _ _ _ (by rw [(h.2 _ hi).1]; exact hj)]
    dsimp only
    by_cases c' : b = j.val
    · rw [if_pos c', if_pos ⟨c, c'⟩]
    · rw [if_neg c', if_neg fun z => c' z.2, c]; exact (h.2 _ hi).2 b hb
  · rw [if_neg c]
    exact ⟨(h.2 a ha).1, fun b hb => ((h.2 a ha).2 b hb).trans (if_neg fun z => c z.1).symm⟩
theorem Table.congr {n P g g'} (h : Table n P g) (e : ∀ a < n, ∀ b < n, g a b = g' a b) : Table n P g' :=
  ⟨h.1, fun a ha => ⟨(h.2 a ha).1, fun b hb => e a ha b hb ▸ (h.2 a ha).2 b hb⟩⟩
/-- One write at (i, j). -/
theorem row_mut {n g} {P : Vec (Vec Seed)} (h : Table n P g) (i j : Usize) (hi : i.val < n) (hj : j.val < n) :
    ∃ v back w back', alloc.vec.Vec.index_mut_usize P i = ok (v, back) ∧ alloc.vec.Vec.index_mut_usize v j = ok (w, back') ∧
      ∀ x, Table n (back (back' x)) fun a b => if a = i.val ∧ b = j.val then bytes x.val else g a b := by
  obtain ⟨⟨v, back⟩, e, ev, eb⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec P i (hi.trans_eq h.1.symm))
  have ev' : v = P.val[i.val]! := by rw [getElem!_pos P.val i.val (hi.trans_eq h.1.symm)]; exact ev
  obtain ⟨⟨w, back'⟩, e', -, eb'⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v j (ev' ▸ hj.trans_eq (h.2 _ hi).1.symm))
  refine ⟨v, back, w, back', e, e', fun x => ?_⟩
  replace eb : back = P.set i := eb
  replace eb' : back' = v.set j := eb'
  rw [eb, eb', ev']
  exact h.set i j hi hj x

variable (n : ℕ) (f : Flow) (s : ℕ)
/-- The keys drawn before the pair (i, j), from place s of the stream. -/
def drawn (i j a b : ℕ) : Bytes := if a ≠ b ∧ (min a b < i ∨ min a b = i ∧ max a b < j) then
  read f (s + 32 * (before n (min a b) + (max a b - min a b - 1))) 32 else .replicate 32 0
variable {n f s}
theorem inner_loop (N i i1 : Usize) (hN : N.val = n) (hi : i.val < n) (h1 : i1.val = i.val + 1) (d) (P : zeroize.Zeroizing (Vec (Vec Seed)))
    (hd : Gives d f (s + 32 * before n i.val)) (hP : Table n P.val (drawn n f s i.val 0)) :
    dealer.deal_pieces_loop2_loop0 ⟨i1, N⟩ d P i ⦃ d' P' => Gives d' f (s + 32 * before n (i.val + 1)) ∧
      Table n P'.val (drawn n f s (i.val + 1) 0) ⦄ := by
  unfold dealer.deal_pieces_loop2_loop0
  refine index_loop _ (fun j (r : draw.Draw × zeroize.Zeroizing (Vec (Vec Seed))) => i.val < j ∧
    Gives r.1 f (s + 32 * (before n i.val + (j - i.val - 1))) ∧ Table n r.2.val (drawn n f s i.val j)) _ _ _ _ (by omega)
    ⟨by omega, by simpa [h1] using hd, hP.congr fun a _ b _ => if_congr (by omega) rfl rfl⟩ ?_ ?_
  · rintro j it it' ⟨d, P⟩ hj e ⟨h2, h3, h4⟩
    dsimp only at h3 h4
    simp only [dealer.deal_pieces_loop2_loop0.body, e, bind_tc_ok]
    step with key_spec d h3 as ⟨x, d', ex, g⟩
    obtain ⟨v, b1, w, b2, e1, e2, hQ⟩ := row_mut h4 i j hi (by omega)
    obtain ⟨v', b3, w', b4, e3, e4, hQ'⟩ := row_mut (hQ x) j i (by omega) hi
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair,
      alloc.vec.Vec.index_mut_slice_index, e1, e2, e3, e4]
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_, (hQ' x).congr fun a _ b _ => ?_⟩
    · rwa [show s + 32 * (before n i.val + (j.val + 1 - i.val - 1)) = s + 32 * (before n i.val + (j.val - i.val - 1)) + 32 by omega]
    · unfold drawn
      by_cases c : a = j.val ∧ b = i.val ∨ a = i.val ∧ b = j.val
      · have m : min a b = i.val ∧ max a b = j.val := by omega
        rw [m.1, m.2, if_pos (show a ≠ b ∧ (i.val < i.val ∨ i.val = i.val ∧ j.val < j.val + 1) by omega), ← ex]
        rcases c with c | c
        · rw [if_pos c]
        · rw [if_neg (by omega), if_pos c]
      · rw [if_neg fun z => c (.inl z), if_neg fun z => c (.inr z)]
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨d, P⟩ e ⟨h2, h3, h4⟩
    simp only [dealer.deal_pieces_loop2_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [hN] at h3; exact h3, h4.congr fun a ha b hb => if_congr (by omega) rfl rfl⟩
theorem pairs_loop (hw : Words64) (N : Usize) (hN : N.val = n) (hn : n ≤ 25) (d) (P : zeroize.Zeroizing (Vec (Vec Seed)))
    (hd : Gives d f s) (hP : Table n P.val fun _ _ => .replicate 32 0) :
    dealer.deal_pieces_loop2 ⟨0#usize, N⟩ N d P ⦃ d' P' => Gives d' f (s + 32 * (couples n).length) ∧
      Table n P'.val fun a b => if a = b then .replicate 32 0
      else read f (s + 32 * (couples n).idxOf (min a b, max a b)) 32 ⦄ := by
  have big := hw.max
  unfold dealer.deal_pieces_loop2
  refine index_loop _ (fun i (r : draw.Draw × zeroize.Zeroizing (Vec (Vec Seed))) =>
    Gives r.1 f (s + 32 * before n i) ∧ Table n r.2.val (drawn n f s i 0)) _ _ _ _ (by simp)
    ⟨by simpa [before] using hd, hP.congr fun a _ b _ => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro i it it' ⟨d, P⟩ hi e ⟨h1, h2⟩
    simp only [dealer.deal_pieces_loop2.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step with inner_loop N i i1 hN (by omega) e1 d P h1 h2 as ⟨d', P', g, t⟩
    exact ⟨_, rfl, g, t⟩
  · rintro it it' ⟨d, P⟩ e ⟨h1, h2⟩
    simp only [dealer.deal_pieces_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [← (by decide +kernel : ∀ n ≤ 25, before n n = (couples n).length) n hn, ← hN]; exact hN ▸ h1,
      h2.congr fun a ha b hb => ?_⟩
    unfold drawn
    by_cases c : a = b
    · rw [if_neg fun z => z.1 c, if_pos c]
    · rw [if_pos ⟨c, by omega⟩, if_neg c, place hn (by omega) (by omega)]
/-- The own keys, from place s on. -/
theorem own_loop (N : Usize) (hN : N.val = n) (d) (P : zeroize.Zeroizing (Vec (Vec Seed))) {g} (hd : Gives d f s) (hP : Table n P.val g) :
    dealer.deal_pieces_loop3 ⟨0#usize, N⟩ d P ⦃ P' => Table n P'.val fun a b => if a = b then read f (s + 32 * a) 32 else g a b ⦄ := by
  unfold dealer.deal_pieces_loop3
  refine index_loop _ (fun i (r : draw.Draw × zeroize.Zeroizing (Vec (Vec Seed))) => Gives r.1 f (s + 32 * i) ∧
    Table n r.2.val fun a b => if a = b ∧ a < i then read f (s + 32 * a) 32 else g a b) _ _ _ _ (by simp)
    ⟨by simpa using hd, hP.congr fun a _ b _ => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro i it it' ⟨d, P⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [dealer.deal_pieces_loop3.body, e, bind_tc_ok]
    step with key_spec d h1 as ⟨x, d', ex, g'⟩
    obtain ⟨v, b1, w, b2, e1, e2, hQ⟩ := row_mut h2 i i (by omega) (by omega)
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair,
      alloc.vec.Vec.index_mut_slice_index, e1, e2]
    refine (spec_ok _).2 ⟨_, rfl, by rwa [Nat.mul_succ, ← Nat.add_assoc], (hQ x).congr fun a _ b _ => ?_⟩
    by_cases c : a = i.val ∧ b = i.val
    · rw [if_pos c, if_pos (by omega), c.1, ex]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨d, P⟩ e ⟨-, h2⟩
    simp only [dealer.deal_pieces_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2.congr fun a ha b _ => if_congr (by omega) rfl rfl⟩

end Refine.Glaze.Dealer
