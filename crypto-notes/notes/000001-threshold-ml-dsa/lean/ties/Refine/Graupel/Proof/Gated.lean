import Refine.Graupel.Proof.Abandon
import Refine.Graupel.Proof.Shares
/-! # The openers under the gate -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) {β : Type} {n m : ℕ}

theorem entries_eq_sort {S : Finset (Fin n)} {L : Fin n → Option β} (h : ∀ j ∉ S, L j = none) :
    entries L = S.sort.filterMap L := by
  have on : On (· ∈ S) fun j => if j ∈ S then some j else none := fun j => by by_cases hj : j ∈ S <;> simp [hj]
  have e : entries (fun j => if j ∈ S then some j else none) = S.sort := by
    refine List.map_injective_iff.2 (Option.some_injective _) ((entries_map_some on).trans (List.map_congr_left ?_))
    intro j hj; rw [if_pos ((mem_sort _).1 hj)]
  rw [← e, entries, entries, List.filterMap_filterMap]
  congr 1; funext j
  by_cases hj : j ∈ S <;> simp [hj, h]

theorem sort_take_succ {S : Finset (Fin n)} {j : Fin n} (h : j ∈ S) :
    S.sort.take (place S j + 1) = S.sort.take (place S j) ++ [j] := by rw [List.take_add_one, sort_place h]; rfl

theorem row_append (u v : List (Fin m → Fin 256)) : row (u ++ v) = row u ++ row v := by simp [row]
theorem row_single (v : Fin m → Fin 256) : row [v] = List.ofFn v := by simp [row]
theorem row_filterMap_length_le {α : Type} (l : List α) (f : α → Option (Fin m → Fin 256)) :
    (row (l.filterMap f)).length ≤ m * l.length := by
  rw [row_length]; exact Nat.mul_le_mul_left _ (List.length_filterMap_le _ _)

theorem byte_xor (a b c : U8) (h : c.bv = a.bv ^^^ b.bv) : byte c = byte a ^^^ byte b := by
  apply Fin.ext
  have : c.val = a.val ^^^ b.val := by simp only [UScalar.val, h, BitVec.toNat_xor]
  have h2 : a.val ^^^ b.val < 256 := this ▸ by scalar_tac
  simp only [byte_val, this]
  exact (Nat.mod_eq_of_lt h2).symm

theorem mask_loop_spec (openers : Slice U8) (out : alloc.vec.Vec U8) (k : Usize) (mask : zeroize.Zeroizing (Str 48#usize))
    (o μ : Opener) (hk : 48 * (k.val + 1) ≤ openers.length) (ho : Are ((openers.val.drop (48 * k.val)).take 48) o)
    (hm : Are mask.val.val μ) (hl : out.length + 48 ≤ Usize.max) :
    party.gated_loop0_loop0 ⟨0#usize, commit.OPENER⟩ openers out k mask ⦃ y =>
      bytes y.val = bytes out.val ++ List.ofFn (_root_.Graupel.xor o μ) ⦄ := by
  have hO : commit.OPENER.val = 48 := by simp [commit.OPENER]
  unfold party.gated_loop0_loop0
  refine index_loop _ (fun b y => bytes y.val = bytes out.val ++ (List.ofFn (_root_.Graupel.xor o μ)).take b) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro b it it' y hb hn hy
    have hb' : b.val < 48 := hO ▸ hb
    have hy' : y.val.length = out.val.length + b.val := by
      have := congrArg List.length hy
      simp only [bytes_length, List.length_append, List.length_take, List.length_ofFn] at this; omega
    simp only [party.gated_loop0_loop0.body, hn, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw, hw'⟩
    step as ⟨y', hy2⟩
    refine ⟨_, rfl, ?_⟩
    have e1 : byte x = o ⟨b.val, hb'⟩ := by
      have := congrArg (·[b.val]?) ho
      have hj' : j.val = 48 * k.val + b.val := by rw [hj, hi, hO]
      have hlt : 48 * k.val + b.val < openers.val.length := by scalar_tac
      simpa [-List.ofFn_succ, bytes, hb', hx, hj', hlt, List.getElem?_take, List.getElem?_drop] using this
    have e2 : byte z = μ ⟨b.val, hb'⟩ := by
      have := congrArg (·[b.val]?) hm
      have hlt : b.val < mask.val.val.length := by scalar_tac
      simpa [-List.ofFn_succ, bytes, hb', hz, ha, hlt] using this
    rw [hy2, bytes_append, hy, List.take_add_one, List.append_assoc, List.getElem?_ofFn]
    simp [hb', byte_xor x z w hw', e1, e2, _root_.Graupel.xor]
  · intro it it' y hn hy
    simp only [party.gated_loop0_loop0.body, hn, bind_tc_ok]
    exact ⟨_, rfl, by rw [hy, hO, List.take_of_length_le (by simp)]⟩

theorem masks_loop_spec (i : U8) (view : Str 64#usize) (l openers : Slice U8) (κ : zeroize.Zeroizing (Str 32#usize))
    (I : Finset Attempt) (o : ByAttempt Opener) (j : Party) (κ' : Key) (hi : Names i j) (hκ : Are κ.val.val κ')
    (hl : bytes l.val = attemptBytes I) (hon : On (· ∈ I) o) (ho : bytes openers.val = row (entries o))
    (out : alloc.vec.Vec U8) (h0 : out.val = []) :
    @party.gated_loop0 C.X ⟨0#usize, l.len⟩ i view l openers κ out ⦃ y =>
      bytes y.val = row (entries fun a => (o a).map fun v => _root_.Graupel.xor v (C.O (.gate (dig view) j κ' a))) ⦄ := by
  have hI : #I ≤ 56 := by simpa using I.card_le_univ
  have hlen : l.val.length = #I := by rw [← bytes_length, hl, attemptBytes_length]
  have holen : openers.val.length = 48 * #I := by rw [← bytes_length, ho, row_length, entries_length hon]
  have := usize_big
  rw [entries_eq_sort (S := I) fun a ha => by have := hon a; simp_all]
  unfold party.gated_loop0
  refine index_loop _ (fun k y => bytes y.val = row ((I.sort.take k).filterMap fun a => (o a).map fun v =>
    _root_.Graupel.xor v (C.O (.gate (dig view) j κ' a)))) _ _ _ _ (by simp) (by simp [h0, row]) ?_ ?_
  · intro k it it' y hk hn hy
    have hk' : k.val < l.val.length := by scalar_tac
    obtain ⟨a, ha, hp, hav⟩ := listed_at hl hk'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hon a).2 ha)
    have hy' : y.val.length ≤ 48 * k.val := by
      rw [← bytes_length, hy]; exact (row_filterMap_length_le _ _).trans (by simp only [List.length_take]; omega)
    simp only [party.gated_loop0.body, hn, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, full_index,
      zeroize.Zeroizing.new, hash.view_mask]
    step as ⟨x, hx⟩
    step as ⟨x', hx'⟩
    step with C.oracles.view_mask view i κ.val.to_slice x' j κ' a hi (by simpa using hκ) (by scalar_tac) as ⟨μ, hμ⟩
    have hpiece : Are ((openers.val.drop (48 * k.val)).take 48) v := by
      rw [Are, bytes_take, bytes_drop, ho]
      exact row_piece _ _ _ (by rw [← hp, entries_place hon ha, hv])
    step with mask_loop_spec openers y k ⟨μ⟩ v _ (by scalar_tac) hpiece hμ (by scalar_tac) as ⟨y', hy2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy2, hy, ← hp, sort_take_succ ha, List.filterMap_append, row_append]
    simp [hv, row_single]
  · intro it it' y hn hy
    simp only [party.gated_loop0.body, hn, bind_tc_ok]
    exact ⟨_, rfl, by rw [hy, List.take_of_length_le (by simp [hlen])]⟩

/-- The gate values that the party sends. -/
abbrev Setting.gates (S : Finset Party) (view : Digest) (towards : Party → Party) : ByParty Key := fun j =>
  if j ∈ S.erase C.p.id then some (C.F.prf (C.p.keys j) (.gate (min C.p.id j) (max C.p.id j) view (towards j))) else none

theorem gates_loop_spec (x : pads.Pads) (i n : Usize) (view : Str 64#usize) (out : alloc.vec.Vec U8) (S : Finset Party)
    (hx : C.HoldsPads x S) (h : C.p.id ∈ S) (hi : i.val = place S C.p.id) (hn : n.val = #S) (ho : out.length ≤ 2 ^ 20) :
    @party.gated_loop1 C.X ⟨0#usize, n⟩ i x view out ⦃ y =>
      bytes y.val = bytes out.val ++ row (entries (C.gates S (dig view) id)) ⦄ := by
  have hS := card_le S
  have := usize_big
  rw [entries_eq_sort (S := S) fun j hj => by simp [hj]]
  unfold party.gated_loop1
  refine index_loop _ (fun k y => bytes y.val = bytes out.val ++ row ((S.sort.take k).filterMap (C.gates S (dig view) id)))
    _ _ _ _ (by simp) (by simp [row]) ?_ ?_
  · intro k it it' y hk hn' hy
    obtain ⟨j, hj, hp⟩ := exists_place (S := S) (k := k.val) (by omega)
    have hy' : y.val.length ≤ out.val.length + 32 * k.val := by
      rw [← bytes_length, hy, List.length_append, bytes_length]
      exact Nat.add_le_add_left ((row_filterMap_length_le _ _).trans (by simp only [List.length_take]; omega)) _
    simp only [party.gated_loop1.body, hn', bind_tc_ok]
    rw [← hp, sort_take_succ hj, List.filterMap_append, row_append]
    change spec (if (k != i) = true then _ else _) _
    split
    · rename_i hne
      have hj' : j ∈ S.erase C.p.id := mem_erase.2 ⟨by rintro rfl; scalar_tac, hj⟩
      step with gate_spec C x k k view S j j hx h hj' hp.symm hj hp.symm as ⟨g, hg⟩
      step as ⟨g', hg'⟩
      step as ⟨y', hy2⟩
      refine ⟨_, rfl, ?_⟩
      rw [hy2, bytes_append, hy, hp, hg', to_slice_val, hg]
      simp [Setting.gates, mem_erase.1 hj', row_single]
    · rename_i he
      have : j = C.p.id := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (place_lt_place hj h).2 hlt; scalar_tac
        · have := (place_lt_place h hj).2 hlt; scalar_tac
      refine ⟨_, rfl, ?_⟩
      rw [hy, hp]; simp [Setting.gates, this, row]
  · intro it it' y hn' hy
    simp only [party.gated_loop1.body, hn', bind_tc_ok]
    exact ⟨_, rfl, by rw [hy, List.take_of_length_le (by simp [hn])]⟩

theorem gated_spec (x : party.Signer) (view : Str 64#usize) (l openers : Slice U8) (t : Task) (string : Seed)
    (I : Finset Attempt) (o : ByAttempt Opener) (hx : C.HoldsSigner x t string) (hl : bytes l.val = attemptBytes I)
    (hon : On (· ∈ I) o) (ho : bytes openers.val = row (entries o)) : @party.gated C.X x view l openers ⦃ y =>
      bytes y.val = row (entries fun a => (o a).map fun v => _root_.Graupel.xor v (C.O (.gate (dig view) C.p.id
        ((entries (C.gates t.signers (dig view) fun _ => C.p.id)).foldl _root_.Graupel.xor 0) a))) ++
        row (entries (C.gates t.signers (dig view) id)) ⦄ := by
  have hI : #I ≤ 56 := by simpa using I.card_le_univ
  have hS := card_le t.signers
  have := usize_big
  have hlen := hx.1.length
  have holen : openers.val.length = 48 * #I := by rw [← bytes_length, ho, row_length, entries_length hon]
  have hG : pads.GATE.val = 32 := by simp [pads.GATE]
  obtain ⟨-, hid, hp, hi, -, -, -, -, -, hpads, -⟩ := hx
  unfold party.gated
  step with gate_key_spec C x.pads view t.signers hpads hid as ⟨κ, hκ⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with masks_loop_spec C x.party view l openers κ I o C.p.id _ hi hκ hl hon ho (alloc.vec.Vec.with_capacity U8 i3) rfl as ⟨y, hy⟩
  have hy' : y.length ≤ 2 ^ 20 := by
    rw [alloc.vec.Vec.length, ← bytes_length, hy]
    exact (row_filterMap_length_le _ _).trans (by simp)
  refine spec_mono (gates_loop_spec C x.pads x.place _ view y t.signers hpads hid hp (by simp [hlen]) hy') fun y' h => ?_
  rw [h, hy]
end Refine.Graupel
