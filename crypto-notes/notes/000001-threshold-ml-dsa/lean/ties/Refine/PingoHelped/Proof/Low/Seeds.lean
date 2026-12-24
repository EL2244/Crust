import Refine.Pingo.Proof.Bodies
import Refine.Pingo.Proof.Seeds
import Refine.PingoHelped.Proof.Low.Rows
/-! # Seeds::new at the sizes of the twenty rows -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Finset

/-- The sizes T and f of the rows. -/
def SizesOfRow (T f : ℕ) : Prop := (T, f) ∈ [(5, 2), (7, 3), (9, 4), (11, 5), (13, 6), (17, 8)]
theorem sizes_of_row {r} (h : r ∈ rows) : SizesOfRow r.T r.f := (by unfold SizesOfRow; decide +kernel : ∀ r ∈ rows, SizesOfRow r.T r.f) r h

namespace Bd
open Refine.Pingo.Bd
open pingo.seeds (product product_loop weights_loop0 weights_loop0_loop0 weights_loop0_loop1 weights_loop0_loop2)
theorem room : ∀ x ∈ [(5, 2), (7, 3), (9, 4), (11, 5), (13, 6), (17, 8)], ∀ j < x.1,
    table (· + ·) j x.1 x.2 < 2 ^ 64 * table Nat.gcd j x.1 x.2 := by decide +kernel
section
variable {T f : ℕ}
/-- The sizes over a common divisor that each common divisor divides sum to less than 2^64. -/
theorem total_small (h : SizesOfRow T f) (j : Fin T) (l : List (Sets T f)) (nd : l.Nodup) (g : ℕ) (g0 : 0 < g)
    (hg : ∀ d, (∀ U ∈ l, d ∣ (weight T j (word U.1)).natAbs) → d ∣ g) :
    (l.map fun U => (weight T j (word U.1)).natAbs / g).sum < 2 ^ 64 := by
  have sub (U : Sets T f) : U.1.map Fin.valEmbedding ⊆ range T := fun p hp => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hp; exact mem_range.2 u.2
  have d : table Nat.gcd j T f ≤ g := Nat.le_of_dvd g0 (hg _ fun U _ => by
    have := dvd_size j T _ (sub U); rwa [card_map, U.2, ← abs_weight] at this)
  have s : (l.map fun U => (weight T j (word U.1)).natAbs).sum ≤ table (· + ·) j T f := by
    rw [← sum_size, ← List.sum_toFinset _ nd]
    calc _ = ∑ V ∈ l.toFinset.image fun U => U.1.map Fin.valEmbedding, (if #V = f then size j T V else 0) := by
          rw [sum_image fun a _ b _ e => Subtype.ext (map_injective _ e)]
          exact sum_congr rfl fun U _ => by rw [if_pos (by rw [card_map, U.2]), abs_weight]
      _ ≤ _ := sum_le_sum_of_subset fun V hV => by obtain ⟨U, -, rfl⟩ := mem_image.1 hV; exact mem_powerset.2 (sub U)
  have m : (l.map fun U => (weight T j (word U.1)).natAbs / g).sum * g ≤ (l.map fun U => (weight T j (word U.1)).natAbs).sum := by
    rw [← List.sum_map_mul_right]; exact List.sum_le_sum fun U _ => Nat.div_mul_le_self ..
  have r := room (T, f) h j j.2
  exact Nat.lt_of_mul_lt_mul_right (a := g) ((m.trans s).trans_lt (r.trans_le (Nat.mul_le_mul_left _ d)))
end
theorem weights_spec (hw : Words64) {T f} (π : Places T F) (j : Fin T) (l : List (Sets T f)) (t me : Usize) (sets : Slice U32)
    (hπ : Counts π) (hT : T ≤ 17) (ht : t.val = T) (hm : me.val = j) (out : ∀ U ∈ l, j ∉ U.1) (hs : nats sets.val = l.map (word ·.1)) :
    seeds.weights t me sets ⦃ r =>
      (∀ x ∈ r, Weighs π j l x.1.val x.2) ∧ (SizesOfRow T f → l.Nodup → r.isSome) ⦄ := by
  unfold pingo.seeds.weights weights_loop0
  have := j.2
  have len : sets.val.length = l.length := by simpa using congrArg List.length hs
  let W := l.map fun U => weight T j (word U.1)
  refine index_loop _ (fun k (y : alloc.vec.Vec I64 × U64) => ints y.1.val = W.take k ∧ (∀ w ∈ W.take k, y.2.val ∣ w.natAbs) ∧
    ∀ d, (∀ w ∈ W.take k, d ∣ w.natAbs) → d ∣ y.2.val) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, g⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < l.length := by simpa [len] using hi
    have hi' : i.val < W.length := by simpa [W] using hi
    dsimp only at h1 h2 h3
    have vl : v.val.length = i.val := by have := congrArg List.length h1; simp at this; omega
    have := sets.property
    simp only [weights_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    refine spec_bind (product_spec t me u (by omega) (by omega)) ?_
    rintro o ⟨w, ho, hw⟩
    have wv : w.val = W[i.val] := by
      have := congrArg (·[i.val]?) hs
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i.val < sets.val.length by omega),
        Option.map_some, Option.some.injEq] at this
      rw [hw, ht, hm, hu, this]; simp [W]
    subst ho
    simp only [branch_some, bind_tc_ok]
    step with abs_spec as ⟨a, ha⟩
    step with gcd_spec as ⟨c, hc⟩
    step as ⟨v1, hv⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [List.take_succ_eq_append_getElem hi']
    · rw [hv, ← h1, ← wv]; simp [ints]
    · intro x hx
      rw [hc]
      rcases List.mem_append.1 hx with m | m
      · exact (Nat.gcd_dvd_left ..).trans (h2 x m)
      · rw [List.mem_singleton.1 m, ← wv, ← ha]; exact Nat.gcd_dvd_right ..
    · intro d hd
      rw [hc, ha, wv]
      exact Nat.dvd_gcd (h3 d fun x hx => hd x (List.mem_append_left _ hx)) (hd _ (List.mem_append_right _ (List.mem_singleton_self _)))
  · rintro it it' ⟨v, g⟩ e ⟨h1, h2, h3⟩
    have n : sets.len.val = W.length := by simp [W, len]
    rw [n, List.take_length] at h1 h2 h3
    dsimp only at h1 h2 h3
    have good : ∀ w ∈ W, w.natAbs < 2 ^ 62 ∧ w ≠ 0 ∧ g.val ∣ w.natAbs := fun w m => by
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 m
      refine ⟨weight_small _ _ _ hT (by omega), weight_ne _ _ _ ?_, h2 _ m⟩
      rw [word_bit]; simpa [Fin.val_inj] using out U hU
    simp only [weights_loop0.body, e, bind_tc_ok]
    step with divide_spec hw v g W h1 good as ⟨v1, total, hv, htot⟩
    step with factorial_spec t (by omega) as ⟨fac, hfac⟩
    step as ⟨hi, hhi, _⟩
    rw [Nat.shiftRight_eq_div_pow] at hhi
    split
    · rename_i c
      have c : total.val < 2 ^ 64 := by have : hi.val = 0 := by rw [c]; rfl
                                        omega
      refine spec_bind (small_spec g) fun a ha => spec_bind (inverse_spec fac) fun b hb => spec_bind (mul_spec a b) fun z hz =>
        (spec_ok _).2 ⟨_, rfl, ?_, fun _ _ => rfl⟩
      rintro x ⟨⟩
      refine ⟨?_, hz.1, ?_⟩
      · dsimp only
        rw [hv, List.map_map, List.map_map]
        refine List.map_congr_left fun U hU => ?_
        rw [← weight_phi π hπ j U.1, hz.2, ha.2, hb.2, hfac.2, ht]
        have := Int.ediv_mul_cancel (Int.natCast_dvd.2 (good _ (List.mem_map_of_mem hU)).2.2)
        simp only [Function.comp]
        rw [← mul_assoc]
        congr 1
        conv_rhs => rw [← this]
        push_cast; rfl
      · rw [hv, List.map_map]
        refine lt_of_eq_of_lt (congrArg _ (List.map_congr_left fun w m => ?_)) (htot ▸ c)
        simp only [Function.comp]
        rw [Int.natAbs_ediv_of_dvd (Int.natCast_dvd.2 (good w m).2.2), Int.natAbs_natCast]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, by simp, fun row nd => absurd ?_ c⟩
      have : total.val < 2 ^ 64 := by
        rw [htot]
        rcases l with _ | ⟨U, l⟩
        · simp
        · have g0 : 0 < g.val := by
            obtain ⟨-, a, b⟩ := good (weight T j (word U.1)) (by simp [W])
            exact Nat.pos_of_dvd_of_pos b (by omega)
          simpa [W, Function.comp_def] using total_small row j _ nd g.val g0 fun d hd => h3 d fun w m => by
            obtain ⟨V, hV, rfl⟩ := List.mem_map.1 m; exact hd V hV
      exact UScalar.eq_of_val_eq (by show hi.val = 0; omega)
end Bd

namespace Sd
open Refine.Pingo.Sd
theorem new_spec (hw : Words64) {T N f : ℕ} {π : Places T F} (hπ : Counts π) (S : Fin T ↪ Fin N) (set : Slice Usize) (f' me : Usize) (v)
    (hN : N ≤ 64) (hs : nats set.val = List.ofFn (S · |>.val)) (hf : f'.val = f) : seeds.Seeds.new set f' me v ⦃ r =>
      (SizesOfRow T f → me.val < T → v.length = (T - 1).choose f → r.isSome) ∧ ∀ s ∈ r, s.seeds = v ∧ s.me = me ∧ (nats s.sets.val).Pairwise (· < ·) ∧ ∃ j σ, IsSeeds π s j (fun U : Sets T f => word (Seeds.group S U)) σ ⦄ := by
  unfold seeds.Seeds.new
  have len : set.len.val = T := by simpa using congrArg List.length hs
  have most : params.MOST_SIGNERS.val = 17 := by simp [params.MOST_SIGNERS]
  have row : SizesOfRow T f → T ≤ 17 ∧ f < T := fun h => by
    simp only [SizesOfRow, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
  split; · exact (spec_ok _).2 ⟨fun h _ _ => by have := row h; scalar_tac, by simp⟩
  split; · exact (spec_ok _).2 ⟨fun h _ _ => by scalar_tac, by simp⟩
  split; · exact (spec_ok _).2 ⟨fun h _ _ => by have := row h; scalar_tac, by simp⟩
  have hT : T ≤ 17 := by scalar_tac
  have hm : me.val < T := by scalar_tac
  have hfT : f < T := by scalar_tac
  step with sets_spec set.len f' me (by omega) (by omega) as ⟨sets, h1⟩
  rw [len, hf] at h1
  obtain ⟨l, hl⟩ := exists_sets (T := T) (f := f) (by omega) (nats sets.val) fun u hu => by
    rw [h1, List.mem_filter, List.mem_range] at hu; exact ⟨hu.1, (of_decide_eq_true hu.2).1⟩
  have pw : (nats sets.val).Pairwise (· < ·) := h1 ▸ List.pairwise_lt_range.filter _
  have nd : l.Nodup := List.Nodup.of_map _ (hl ▸ pw.imp ne_of_lt)
  have mem : ∀ U, U ∈ l ↔ (⟨me.val, hm⟩ : Fin T) ∉ U.1 := fun U => by
    rw [← testBit_word, ← List.mem_map_of_injective (f := fun U : Sets T f => word U.1) fun _ _ e => Subtype.ext (word_inj e), ← hl, h1]
    simp [word_lt, ones_word (show T ≤ 32 by omega), U.2]
  have ll : sets.val.length = l.length := by simpa using congrArg List.length hl
  have count : l.length = (T - 1).choose f := by
    rw [← (Seeds.hiddenCount T f ⟨me.val, hm⟩).1, ← List.toFinset_card_of_nodup nd]
    exact congrArg _ (Finset.ext fun U => by simp [mem])
  split; · exact (spec_ok _).2 ⟨fun h _ c => by scalar_tac, by simp⟩
  have lv : v.val.length = l.length := by scalar_tac
  have g : seeds.Seeds.new_loop ⟨0#usize, sets.len⟩ set sets (alloc.vec.Vec.with_capacity U64 sets.len) ⦃ r =>
      nats r.val = l.map fun U => word (Seeds.group S U) ⦄ := by
    unfold seeds.Seeds.new_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec U64) => nats y.val = (l.take k).map fun U => word (Seeds.group S U)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' y hi e h
      have hi : i.val < l.length := by simpa [ll] using hi
      have yl : y.val.length = i.val := by simpa [hi.le] using congrArg List.length h
      have := sets.property
      simp only [seeds.Seeds.new_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step with group_spec S (by omega) hN set hs l[i.val] u (by rw [hu, ← nats_bang _ _ (by omega), hl, getElem!_pos _ _ (by simpa using hi),
        List.getElem_map]) as ⟨w, hw⟩
      step as ⟨y1, hy⟩
      exact ⟨_, rfl, by rw [hy, List.take_succ_eq_append_getElem hi, List.map_append, ← h, nats_append]; simp [nats, hw]⟩
    · intro it it' y e h
      simp only [seeds.Seeds.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at h⟩
  step with g as ⟨gs, hg⟩
  step with Bd.weights_spec hw π ⟨me.val, hm⟩ l set.len me (alloc.vec.Vec.deref sets) hπ hT len rfl (fun U hU => (mem U).1 hU) (by simpa using hl) as ⟨o, ho, some⟩
  rcases o with _ | ⟨w, z⟩
  · simpa using fun h => absurd (some h nd) (by simp)
  · simp only [branch_some, bind_tc_ok]
    refine (spec_ok _).2 ⟨fun _ _ _ => rfl, ?_⟩
    rintro s ⟨⟩
    refine ⟨rfl, rfl, pw, ⟨me.val, hm⟩, fun U => bytes (v.val[l.idxOf U]!).val, len, hf, rfl, hfT, hT, l, nd, mem, hl, hg, ?_, ho _ rfl⟩
    refine List.ext_getElem (by simpa using lv) fun i h1 h2 => ?_
    simp only [List.getElem_map, nd.idxOf_getElem]
    rw [getElem!_pos]
end Sd

/-- The places 1, 2, and so on. -/
theorem exists_places {T : ℕ} (h : T ≤ 17) : ∃ π : Places T F, Counts π := by
  have big : 18 < prime := by decide +kernel
  have val (j : Fin T) : ((j.val + 1 : ℕ) : F).val = j.val + 1 := ZMod.val_cast_of_lt (by omega)
  refine ⟨⟨fun j => (j.val + 1 : ℕ), fun a b e => Fin.ext ?_, fun j e => ?_⟩, fun _ => rfl⟩
  · have := congrArg ZMod.val e
    rw [val, val] at this; omega
  · have := congrArg ZMod.val e
    rw [val, ZMod.val_zero] at this; omega
theorem makes : Makes := by
  intro hw r h N S set f me v hN hs hf hm hv
  have b := (bounds_of h).T
  obtain ⟨π, hπ⟩ := exists_places b.2.1
  exact spec_mono (Sd.new_spec hw hπ S set f me v hN hs hf) fun _ g => g.1 (sizes_of_row h) hm hv

end Refine.PingoHelped
