import Refine.Graupel.Proof.Value
import Refine.Graupel.Proof.Wire
/-! # What a signer does at each step -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)
theorem card_le (S : Finset Party) : #S ≤ 128 := by simpa using S.card_le_univ
theorem Setting.HoldsTask.length {C : Setting} {x : session.Task} {t : Task} (h : C.HoldsTask x t) :
    x.signers.val.length = #t.signers := by rw [← bytes_length, h.2.1, numbers_length]
theorem Setting.HoldsTask.nonempty {C : Setting} {x : session.Task} {t : Task} (h : C.HoldsTask x t) :
    t.signers.Nonempty := card_pos.1 (by have := h.2.2; have := C.sizes.1; omega)

theorem full_index {T : Type} {N : Usize} (a : Std.Array T N) : core.array.Array.index
    (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () = .ok a.to_slice := rfl
/-- The coins of a use, or their start. -/
theorem coins_spec (x : party.Signer) (word : Slice U8) (n : Usize) (view : Str 64#usize) (source : Option (Str 64#usize))
    (length : Usize) (t : Task) (string : Seed) (u : Use) (c : Context) (hx : C.HoldsSigner x t string)
    (hw : bytes word.val = ascii (useName u)) (hc : AtContext view n source c)
    (hl : length.val ≤ (coinBytes u (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string u c))).length) :
    @party.Signer.coins C.X x word n view source length ⦃ v =>
      bytes v.val.val = (coinBytes u (C.F.prf (C.p.keys C.p.id) (.coins C.p.id string u c))).take length.val ⦄ := by
  obtain ⟨-, -, -, hi, -, -, -, -, -, -, hk, hf, -⟩ := hx
  unfold party.Signer.coins
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, full_index]
  exact C.prfs.draw _ _ _ _ _ _ _ _ _ _ _ _ _ (show Are x.coin_key.val.to_slice.val _ by simpa using hk) hi
    (show Are x.fresh.val.to_slice.val _ by simpa using hf) hw hc hl

@[step] theorem check_table_spec {E : Type} (x : party.Signer) (tb : table.Table E) :
    party.Signer.check_table x tb ⦃ out => out = if tb.hash = x.table then .Ok () else .Err .WrongTable ⦄ := by
  unfold party.Signer.check_table
  rw [array_eq]
  by_cases h : tb.hash = x.table <;> simp [h]

theorem check_list_loop_spec (own listed : Slice U8) (h : listed.length = own.length) :
    party.Signer.check_list_loop ⟨0#usize, own.len⟩ own listed 0#u8 ⦃ w => (w = 0#u8 ↔ listed.val = own.val) ⦄ := by
  unfold party.Signer.check_list_loop
  refine index_loop _ (fun k w => w = 0#u8 ↔ ∀ j < k, listed.val[j]! = own.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' w hi hn hw
    have h1 : k.val < own.val.length := by scalar_tac
    have h2 : k.val < listed.val.length := by scalar_tac
    simp only [party.Signer.check_list_loop.body, hn, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have e : wrong1 = 0#u8 ↔ w = 0#u8 ∧ listed.val[k.val]! = own.val[k.val]! := by
      simp only [UScalar.eq_equiv_bv_eq, wrong1_post1, i2_post1, i_post, i1_post]; simp [h1, h2]
    rw [e, hw]
    constructor
    · rintro ⟨a, b⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      exacts [a j hj, b]
    · exact fun a => ⟨fun j hj => a j (by omega), a _ (by omega)⟩
  · intro it it' w hn hw
    simp only [party.Signer.check_list_loop.body, hn, bind_tc_ok]
    refine ⟨_, rfl, hw.trans ⟨fun a => List.ext_getElem h fun j h1 h2 => ?_, fun a j _ => by rw [a]⟩⟩
    simpa [h1, h2] using a j (by simpa using h2)

@[step] theorem check_list_spec (x : party.Signer) (list own : Slice U8) (t : Task) (string : Seed)
    (hx : C.HoldsSigner x t string) (ho : own.length ≤ 2 ^ 20) :
    party.Signer.check_list x list own ⦃ out => out = if list.length ≠ own.length * #t.signers then .Err .Malformed
      else if (list.val.drop (own.length * place t.signers C.p.id)).take own.length = own.val then .Ok ()
      else .Err .OwnEntryChanged ⦄ := by
  have hl := hx.1.length
  have hc := card_le t.signers
  have hp : x.place.val = place t.signers C.p.id := hx.2.2.1
  have hlt := place_lt hx.2.1
  have := usize_big
  unfold party.Signer.check_list
  have : own.length * x.task.signers.val.length ≤ Usize.max := by
    rw [hl]; have := Nat.mul_le_mul ho hc; omega
  step as ⟨n, hn⟩
  have hn' : n.val = own.length * #t.signers := by simpa [hl] using hn
  split
  · rename_i h; have : list.length ≠ own.length * #t.signers := by scalar_tac
    simp [this]
  · rename_i h; have h1 : list.length = own.length * #t.signers := by scalar_tac
    have h2 : own.length * (x.place.val + 1) ≤ list.length := by rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
    step as ⟨listed, hd⟩
    have h3 : listed.length = own.length := by
      simp only [Slice.length, hd, List.length_take, List.length_drop, Slice.len_val] at *; rw [Nat.mul_succ] at h2; omega
    step with check_list_loop_spec as ⟨w, hw⟩
    step*

theorem spent_holds (b : party.Batch C.Eng C.Blk C.Att) {string : Seed} {t : Task} {view : Digest} {bodies : Bodies}
    {kept : ByAttempt (Kept C.E)} (h : C.HoldsBatch b string t view bodies kept) :
    party.Batch.spent C.I b ⦃ y => (y ↔ ∀ a, kept a = none) ⦄ := by
  obtain ⟨-, -, -, -, -, hu, hk, -⟩ := h
  unfold party.Batch.spent party.Batch.spent_loop
  refine spec_mono (all_loop _ (fun k => b.used.val[k]! = true) _ _ _ (by simp) ?_ ?_) fun y hy => ?_
  · intro k it it' z _ hk hn
    simp only [party.Batch.spent_loop.body, hn, bind_tc_ok]
    cases z
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · simp only [if_true]
      step as ⟨u, hu'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hu', getElem!_pos _ _ (by scalar_tac)]
  · intro it it' z hn
    simp only [party.Batch.spent_loop.body, hn, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hy]
    have hl : b.used.len.val = 7 * (t.extra + 1) := by simp [hu]
    constructor
    · rintro ⟨-, all⟩ a
      by_contra ne
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ne
      have ha : a.val < 7 * (t.extra + 1) := (hk a v hv).1
      have := all a.val (Nat.zero_le _) (by rw [hl]; exact ha)
      rw [hu, getElem!_pos _ _ (by simp; omega)] at this
      simp [hv] at this
    · intro all
      refine ⟨rfl, fun k _ hk => ?_⟩
      rw [hu, getElem!_pos _ _ (by simp; omega)]
      simp [all]
theorem spent_spec (b : party.Batch C.Eng C.Blk C.Att) (t : Task) (view : Digest) (bodies : Bodies)
    (kept : ByAttempt (Kept C.E)) (h : C.Ready b (some (.ready t view bodies kept))) :
    party.Batch.spent C.I b ⦃ y => (y ↔ ∀ a, kept a = none) ⦄ := by
  obtain ⟨string, b₀, h, -, e⟩ := h
  have : party.Batch.spent C.I b = party.Batch.spent C.I b₀ := by rw [e]; split <;> rfl
  exact this ▸ spent_holds C b₀ h
theorem shows : C.Shows := fun b => ⟨by simp [party.Batch.impl.id], by simp [party.Batch.key],
  by simp [party.Batch.signers, alloc.vec.Vec.deref], fun t view bodies kept h => spent_spec C b t view bodies kept h⟩

@[step] theorem place_of_spec (signers : Slice U8) (i : U8) (S : Finset Party) (j : Party) (hS : bytes signers.val = numbers S)
    (hi : Names i j) : party.place_of signers i ⦃ k => k.val = if j ∈ S then place S j else #S ⦄ := by
  have hl : signers.val.length = #S := by rw [← bytes_length, hS, numbers_length]
  have hc := card_le S
  have := usize_big
  have key : ∀ l ∈ S, (signers.val[place S l]!).val = l.val + 1 := fun l h => by
    have := numbers_place h; have h2 := place_lt h
    rw [← hS] at this; simpa [bytes, hl, h2] using this
  unfold party.place_of party.place_of_loop
  refine loop.spec_decr_nat (fun k => #S - k.val) (fun k => k.val ≤ #S ∧ ∀ l ∈ S, place S l < k.val → l ≠ j) _ _ _ ?_ (by simp)
  rintro k ⟨hk, hn⟩
  unfold party.place_of_loop.body
  step*
  · obtain ⟨l, hl', e⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
    have := key l hl'
    refine ⟨by scalar_tac, fun l' h' hlt => ?_, by scalar_tac⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show place S l' < k.val + 1 by omega) with h | h
    · exact hn l' h' h
    · rintro rfl; have := key l' h'; rw [h, getElem!_pos _ _ (by scalar_tac)] at this; scalar_tac
  · obtain ⟨l, hl', e⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
    have := key l hl'
    have : l = j := Fin.ext (by rw [e, getElem!_pos _ _ (by scalar_tac)] at this; scalar_tac)
    subst this; simp [hl', e]
  · have : j ∉ S := fun h => hn j h (by have := place_lt h; scalar_tac) rfl
    simp only [this, if_false]; scalar_tac
end Refine.Graupel
