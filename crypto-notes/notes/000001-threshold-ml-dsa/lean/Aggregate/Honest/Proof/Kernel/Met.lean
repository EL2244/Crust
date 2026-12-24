import Aggregate.Circuit.Proof.Fidelity.TieTab
import Aggregate.Honest.Proof.Kernel.Calls
import Aggregate.Honest.Proof.Kernel.Claim
import Aggregate.Honest.Proof.Met
open Aggregate.Honest.Value

/-! # The kernel's tests give a witness and a true claim -/

open Aggregate.Iop Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields
open Aggregate.Iop.Fidelity

namespace Aggregate.Honest.Kernel

/-- f holds from a on, below b. -/
def Upto (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ j, a ≤ j → j < b → f j = true
theorem upto {f k i} (h : allK f k i = true) : Upto f i (i + k) := allK_spec h
theorem Upto.trans {f a b c} (h : Upto f a b) (k : Upto f b c) : Upto f a c :=
  fun j x y => (lt_or_ge j b).elim (h j x) fun z => k j z y

/-- Element i of the accumulated claim in the statement st, packed. -/
def packed (st : List UInt64) (i : ℕ) : ℕ :=
  pack ⟨st.getD (32 + 4 * i) 0, st.getD (32 + 4 * i + 1) 0, st.getD (32 + 4 * i + 2) 0, st.getD (32 + 4 * i + 3) 0⟩
/-- The small tests: the counts R of blocks and B of banks, sizes, the statement, the products of bits, the point, and the value, which is
the sum of v from the terms and m from the messages. -/
noncomputable def last (st : List UInt64) (R B MU M m : ℕ) (D : Dat) (T : Tab) (A : Aux) (P v : ℕ) : Bool :=
  decide (R = 2 ^ D.ly.mi ∧ B = D.ly.nb ∧ MU = D.ly.MU ∧ M = D.ly.M ∧ D.ly.lu = 6 ∧ D.ly.nn = 0 ∧ D.ly.na = 1 ∧ D.ly.lty = 4 ∧
    12 ≤ D.ly.mu ∧ D.ly.cut % 4096 = 0 ∧ 13 ≤ MU ∧ 7 ≤ M ∧ 64 * T.n = 2 ^ D.ly.mu - D.ly.cut) &&
  holdsK D T (st.map (·.toNat)) && andsK T B && A.dims.all (·.2.2 + 7 ≤ M) &&
    allK (fun k => Nat.beq (ptK P k) (packed st (MU + M + 6 - 1 - k))) (MU + M + 6) 0 &&
    Nat.beq (Nat.xor v m) (packed st (MU + M + 6))

theorem nth_eq : ∀ (l : List ℕ) i, nth l i = l.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth_eq l i

theorem fromK_spec {T : Tab} : ∀ {k l y}, fromK T k l y = true → ∀ i < k, wordK T ((y + i) / 64) ((y + i) % 64) = l.getD i 0
  | 0, _, _, _, _, _ => by omega
  | k + 1, l, y, h, i, hi => by
    obtain ⟨h1, h2⟩ := and_rec.1 h
    cases i with
    | zero => exact (Nat.eq_of_beq_eq_true h1).trans (nth_eq l 0)
    | succ i =>
      have := fromK_spec (k := k) (y := y + 1) h2 i (by omega)
      rw [Nat.add_right_comm, Nat.add_assoc] at this
      rw [this]
      cases l <;> rfl

/-- If the chunks are read and agree with the data, and the blocks, the banks, the terms and the small tests pass, then the
table that the columns hold is a witness, and the accumulated claim is true. -/
theorem met {S : Src} {A : Aux} {sd : ℕ → Side} {c n P v m R B MU M ln k : ℕ} {T : Tab} {st tab}
    (ht : Kernel.Tested S A sd (sd 0).D.ly c n) (hD : (sd 0).D.ok = true) (blocks : Upto (blockK (sd 0).D T) 0 R)
    (banks : Upto (bankK T) 0 B) (terms : Sums (termStep A P MU M) S.segs 0 v)
    (hm : Is m (entrySum MU M (mtEntries ln k tab) fun k => point P k)) (h : last st R B MU M m (sd 0).D T A P v = true) :
    ∃ L, Tie.read S.bytes = some L ∧ Run.Met (sd 0).D.ly L st ln k tab (table T) := by
  obtain ⟨L, hL, ha, -, g, ok, hr⟩ := read_parts ht
  generalize (sd 0).D = D at *
  simp only [last, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl, hMU, hM', lu, nn, na, lty, mu, cut, a13, a7, hn⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨L, hL, fun E _ _ Z hβ hM hst e ty => ?_, fun Z hM e => ?_⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ : Z.ly.mu = D.ly.mu ∧ Z.ly.lu = D.ly.lu ∧ Z.ly.nn = D.ly.nn ∧ Z.ly.nb = D.ly.nb ∧
        Z.ly.na = D.ly.na ∧ Z.ly.mi = D.ly.mi ∧ Z.ly.sl = D.ly.sl ∧ Z.ly.cut = D.ly.cut := by
      rw [← e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have l6 : Z.ly.lu = 6 := e2.trans lu
    have zero : ∀ y, Z.ly.top ≤ y → table T (Z.ly.phys y) = 0 := fun y hy => table_zero (by
      rw [hn, ← e1, ← e8]
      exact le_trans (le_refl Z.ly.top) (Front.top_le_phys (ly := Z.ly) (by omega)
        (by rw [l6, e8]; exact Nat.dvd_of_mod_eq_zero cut) hy) |>.trans (le_refl _))
    have rows := blocks_sound (S := Z) hD ha (by rw [ty, hM]) l6 e6
      (fun y hy => zero y ((Nat.sub_le _ _).trans hy)) fun R hR => blocks R (Nat.zero_le _) (e6 ▸ hR)
    have s : D.stn = 2 ^ D.ly.sl ∧ D.st0 = 2 ^ D.ly.mu - D.ly.cut - 2 ^ D.ly.sl := by
      simp only [Dat.ok, Bool.and_eq_true, decide_eq_true_eq] at hD
      exact ⟨hD.1.1.2, hD.1.2⟩
    rw [Sys.Witness, hβ]
    refine ⟨zero, ⟨rows.1, rows.2, fun i hi => ?_⟩, fun u hu => ⟨fun b hb => bank_sound l6 (e3.trans nn) (by rwa [l6] at hu)
      (banks b (Nat.zero_le _) (e4 ▸ hb)), fun b hb hb' => ?_⟩⟩
    · have w := (word_eq (T := T) (ly := Z.ly) l6 ((D.st0 + i) / 64) (Nat.mod_lt (D.st0 + i) (by norm_num : 0 < 64))).2
      rw [Nat.mod_add_div, fromK_spec h1 i (by rw [s.1, ← e7]; exact hi), s.2, ← e1, ← e8, ← e7] at w
      rw [Layout.top, ← w, hst]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases st[i]?
      exacts [wd_zero, rfl]
    · obtain rfl : b = D.ly.nb := by omega
      exact ands_sound l6 (by rwa [l6] at hu) h2
  · obtain ⟨rfl, rfl, e3⟩ : MU = Z.MU ∧ M = Z.M ∧ Z.lty = 4 := by
      rw [hMU, hM', ← lty, ← e]; exact ⟨rfl, rfl, rfl⟩
    have hs : L.stack = (Z.MU, Z.M, 4) := by
      simp only [Dat.agrees, Bool.and_eq_true, decide_eq_true_eq] at ha
      rw [ha.1.1, ← hMU, ← hM', lty]
    have sum := ((listing_is g hs a13 ok (fun k => ?_) hr terms).xor hm).eq (Is.of _) h5
    · intro nv el
      have e : ∀ k < nv, el (nv - 1 - k) = point P k := fun k hk => by
        rw [show point P k = Kernel.el (packed st (nv - 1 - k)) from
          congrArg Kernel.el (Nat.eq_of_beq_eq_true (allK_spec h4 k (Nat.zero_le _) (by omega))), packed, el_pack]
        rfl
      rw [← listing_eq _ L Z _ hL hM (e3 ▸ hs)] at sum
      refine Eq.trans (congrArg₂ (· + ·) ?_ (congrArg _ (funext fun k => e k k.2))) sum
      have c : ∀ o n j, o + n ≤ nv → eqv n (drop o fun k => el (nv - 1 - k)) j = eqv n (drop o (point P)) j := fun o n j h =>
        Finset.prod_congr rfl fun b hb => by rw [drop, drop, e _ (by have := Finset.mem_range.1 hb; omega)]
      simp only [Sys.tab]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => ?_
      have c0 := c 0 Z.MU y (by omega)
      rw [drop_zero, drop_zero] at c0
      rw [c _ Z.lty t (by omega), c _ 2 j (by omega), c _ Z.M x (by omega), c0]
    · rw [List.getD_eq_getElem?_getD]
      cases e : A.dims[k]? with
      | none => exact a7
      | some d => exact h3 d (List.mem_of_getElem? e)

/-- The value of a table of n equal messages, and of no table. -/
theorem equal_messages {P MU M ln n : ℕ} (h1 : 7 ≤ MU) (h2 : 7 ≤ M) (hn : n ≤ 2 ^ ln) (ws : List (BitVec 64)) :
    Is (messagesK P MU M n (ws.map (·.toNat)))
      (entrySum MU M (mtEntries ln 1 fun _ j i => if j < n then ws.getD i 0 else 0) fun k => point P k) :=
  messages_is h1 h2 hn _ fun j i b _ _ => by
    rw [nth_eq]
    split_ifs with hj
    · simp only [hj, decide_true, Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases ws[i]? <;> simp [BitVec.getLsbD]
    · simp [hj]
@[inherit_doc equal_messages]
theorem no_messages {P MU M : ℕ} : Is 0 (entrySum MU M (mtEntries 0 0 fun _ _ _ => 0) fun k => point P k) :=
  Is.zero.cast (by simp [entrySum, mtEntries])

end Aggregate.Honest.Kernel
