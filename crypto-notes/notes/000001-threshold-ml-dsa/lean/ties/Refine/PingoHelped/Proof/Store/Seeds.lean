import Refine.PingoHelped.Proof.Record
import Refine.PingoHelped.Proof.Low.Seeds
import Refine.Pingo.Proof.Store.Seeds
/-! # The seeds of the groups of a signer set -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open Refine.Mldsa (Took)
open Finset
namespace St
open Refine.Pingo.Sto
variable {Γ : Family} (k : Keyed) (S : Place Γ ↪ Party Γ) (j : Place Γ)
/-- x has taken the name of the group w and then b. -/
def Rooted (x : mldsa.keccak.Xof) (w : ℕ) (b : Bytes) : Prop := Took x 136 24 0x04 (Mldsa.cshakeHead [] (label "pingo/key-root") ++ (k.sid ++ le 8 w ++ b))
theorem Rooted.absorb {x w b} (h : Rooted k x w b) (s : Slice U8) : mldsa.keccak.Xof.absorb x s ⦃ y => Rooted k y w (b ++ bytes s.val) ⦄ :=
  spec_mono (Mldsa.absorb_spec x s h) fun y hy => by simpa [Rooted] using hy
/-- The seeds among the first m that all members of w hold. -/
def upTo (w m : ℕ) : Bytes := ((k.held.take m).filter fun H => H &&& w = w).flatMap k.seed
theorem upTo_succ (w m : ℕ) (h : m < k.held.length) : upTo k w (m + 1) = upTo k w m ++ if k.held[m] &&& w = w then k.seed k.held[m] else [] := by
  rw [upTo, List.take_succ_eq_append_getElem h, List.filter_append, List.flatMap_append]
  congr 1; split <;> simp [*]
theorem root_of (G : ℕ) (hG : G.testBit k.i) (x) (hx : Rooted k x G (upTo k G k.held.length)) :
    mldsa.keccak.Xof.Insts.CoreCloneClone.clone x = ok x ∧ mldsa.keccak.Xof.digest64 x ⦃ a => bytes a.val = k.root G ⦄ := by
  refine ⟨?_, spec_mono (Mldsa.digest64_spec x hx) fun a ha => ?_⟩
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 x.state fun y _ => rfl)
    simp [mldsa.keccak.Xof.Insts.CoreCloneClone.clone, e, lift]
  rw [ha, ← Refine.Pingo.Four.cshake_eq _ (by decide), Keyed.root, upTo, List.take_length, Keyed.held, List.filter_filter,
    List.filter_congr (q := fun H => H &&& G = G) fun H _ => ?_]
  · rfl
  · by_cases c : H &&& G = G
    · rw [← c, Nat.testBit_and, Bool.and_eq_true] at hG; simp [c, hG.1]
    · simp [c]
theorem smut {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, e1, e2⟩
  exact ⟨by rw [e1, getElem!_pos v.val _ h], fun y => by rw [e2, Slice.set_val_eq]⟩

variable (h : Bounds Γ.row) (set : Slice Usize) (hs : nats set.val = List.ofFn (S · |>.val)) (hj : (S j).val = k.i) (me : Usize) (hm : me.val = j)
include h hs hm
theorem inside_loop (t : Usize) (ht : t.val = Γ.row.T) (v : alloc.vec.Vec U64) (m : Usize) (lm : m.val < v.val.length) :
    key.Store.set_seeds_loop1_loop0 ⟨0#usize, t⟩ v set me m 0#u32 ⦃ I =>
      I.val = word ({p | p ≠ j ∧ (v.val[m.val]!).val.testBit (S p)} : Finset (Place Γ)) ⦄ := by
  obtain ⟨ls, at'⟩ := at_set set hs
  have bT := h.T
  unfold key.Store.set_seeds_loop1_loop0
  refine index_loop _ (fun n (x : U32) => x.val = word ({p | p.val < n ∧ p ≠ j ∧ (v.val[m.val]!).val.testBit (S p)} : Finset (Place Γ))) _ _ _ _
    (by simp) (by simp [word]) ?_ ?_
  · rintro p it it' I hp' e h3
    have pT : p.val < Γ.row.T := ht ▸ hp'
    simp only [key.Store.set_seeds_loop1_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (⟨p.val, pT⟩ : Place Γ) ≠ j ∧ (v.val[m.val]!).val.testBit (S ⟨p.val, pT⟩)) ?_ fun b hb => ?_
    · split
      · next c =>
        have c : (⟨p.val, pT⟩ : Place Γ) ≠ j := fun d => by
          have : p = me := UScalar.eq_of_val_eq (by rw [hm, ← d])
          simp [this] at c
        step with uget v m lm as ⟨H, eH⟩
        step with sget set p (by omega) as ⟨x, ex⟩
        have vx : x.val = S ⟨p.val, pT⟩ := ex ▸ at' ⟨p.val, pT⟩
        step with bit_spec H x (by have := (S ⟨p.val, pT⟩).2; omega) as ⟨y, ey⟩
        rw [vx, eH] at ey
        rw [decide_eq_true_eq, ey]; exact ⟨fun q => ⟨c, q⟩, fun q => q.2⟩
      · next c =>
        have : p = me := UScalar.eq_of_val_eq (by simpa using c)
        have : (⟨p.val, pT⟩ : Place Γ) = j := Fin.ext (by rw [← hm, ← this])
        simp [this]
    step as ⟨u, eu, _⟩
    refine ⟨_, rfl, ?_⟩
    have : u.val = word (if b then {⟨p.val, pT⟩} else ∅ : Finset (Place Γ)) := by
      rw [eu, Nat.shiftLeft_eq]
      cases b
      · simp [word, core.convert.num.FromU32Bool.from]
      · have b : 2 ^ p.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        simp only [word_single, core.convert.num.FromU32Bool.from, if_true, U32.size, U32.numBits, UScalarTy.numBits]
        exact (congrArg (· % 2 ^ 32) (one_mul _)).trans (Nat.mod_eq_of_lt b)
    rw [UScalar.val_or, h3, this, word_or]
    congr 1; ext q
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases d : q = ⟨p.val, pT⟩
    · subst d; rw [← hb]; cases b <;> simp
    · have : q.val ≠ p.val := fun e => d (Fin.ext e)
      split <;> simp [d, show q.val < p.val + 1 ↔ q.val < p.val by omega]
  · rintro it it' I e h3
    simp only [key.Store.set_seeds_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ht] using h3⟩

variable (l : List (Sets Γ.row.T Γ.row.f)) (nd : l.Nodup) (mem : ∀ U, U ∈ l ↔ j ∉ U.1)
include nd mem
omit hs in
theorem walk_loop (ix : Slice U32) (li : ix.val.length = 2 ^ Γ.row.T) (hx : ∀ a (ha : a < l.length), (ix.val[word l[a].1ᶜ]!).val = a)
    (seed : Slice U8) (I : Finset (Place Γ)) (hI : j ∉ I) (inside want first : U32) (hi : inside.val = word I) (hw : want.val = Γ.row.T - Γ.row.f - 1)
    (h0 : first = inside ∨ first = 0#u32 ∧ #I < want.val) (G : Slice mldsa.keccak.Xof) (w : Sets Γ.row.T Γ.row.f → ℕ) (b : Sets Γ.row.T Γ.row.f → Bytes)
    (lg : G.val.length = l.length) (hg : ∀ a (ha : a < l.length), Rooted k G.val[a]! (w l[a]) (b l[a])) :
    key.spread_loop seed inside me want ix G first ⦃ G' => G'.val.length = l.length ∧
      ∀ a (ha : a < l.length), Rooted k G'.val[a]! (w l[a]) (b l[a] ++ if mates j l[a] ⊆ I then bytes seed.val else []) ⦄ := by
  have bT := h.T
  have fT := h.sizes.corrupt
  have cm (U) (hU : U ∈ l) : #(mates j U) = Γ.row.T - Γ.row.f - 1 := by
    rw [mates, card_erase_of_mem (mem_compl.2 ((mem U).1 hU)), card_compl, Fintype.card_fin, U.2]
  unfold key.spread_loop
  refine loop.spec_decr_nat (fun x => x.2.val) (fun (x : Slice mldsa.keccak.Xof × U32) => x.2.val &&& word I = x.2.val ∧ x.1.val.length = l.length ∧
    ∀ a (ha : a < l.length), Rooted k x.1.val[a]! (w l[a]) (b l[a] ++ if mates j l[a] ⊆ I ∧ x.2.val < word (mates j l[a]) then bytes seed.val else [])) _ _ _ ?_ ?_
  · rintro ⟨G, s⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [key.spread_loop.body, lift, bind_tc_ok]
    split
    · next c =>
      have s0 : 0 < s.val := by scalar_tac
      step with count32 s as ⟨n, en⟩
      obtain ⟨B, hB⟩ : ∃ B : Finset (Place Γ), word B = s.val := ⟨_, word_bits (h1 ▸ (Nat.and_le_right).trans_lt (Refine.Pingo.Sd.word_lt I))⟩
      have BI : B ⊆ I := (within_iff B I).1 (hB ▸ h1)
      rw [← hB, Refine.Pingo.Sd.ones_word (by omega)] at en
      have next (G' : Slice mldsa.keccak.Xof) (l' : G'.val.length = l.length) (q : ∀ a (ha : a < l.length), Rooted k G'.val[a]! (w l[a])
          (b l[a] ++ if mates j l[a] ⊆ I ∧ s.val ≤ word (mates j l[a]) then bytes seed.val else [])) :
          (do let i1 ← s - 1#u32; ok (ControlFlow.cont (G', i1 &&& inside)) : Result (ControlFlow (Slice mldsa.keccak.Xof × U32) (Slice mldsa.keccak.Xof))) ⦃ r =>
            ∃ x, r = .cont x ∧ x.2.val &&& word I = x.2.val ∧ x.1.val.length = l.length ∧ (∀ a (ha : a < l.length), Rooted k x.1.val[a]! (w l[a])
              (b l[a] ++ if mates j l[a] ⊆ I ∧ x.2.val < word (mates j l[a]) then bytes seed.val else [])) ∧ x.2.val < s.val ⦄ := by
        step as ⟨u, eu, _⟩
        have le : u.val &&& word I ≤ u.val := Nat.and_le_left
        refine ⟨_, rfl, by rw [UScalar.val_and, hi, Nat.and_assoc, Nat.and_self], l', fun a ha => ?_, by rw [UScalar.val_and, hi]; omega⟩
        have : (mates j l[a] ⊆ I ∧ (u &&& inside).val < word (mates j l[a])) ↔ (mates j l[a] ⊆ I ∧ s.val ≤ word (mates j l[a])) := and_congr_right fun m => by
          rw [UScalar.val_and, hi, eu]
          have := walk s.val (word I) _ h1 ((within_iff _ _).2 m)
          rw [eu] at le; omega
        simpa only [this] using q a ha
      split
      · next d =>
        have jB : j ∉ B := fun q => hI (BI q)
        let U : Sets Γ.row.T Γ.row.f := ⟨(insert j B)ᶜ, by rw [card_compl, Fintype.card_fin, card_insert_of_notMem jB, ← en, d, hw]; omega⟩
        obtain ⟨a, ha, ea⟩ := List.getElem_of_mem ((mem U).2 (by simp [U]))
        have mU : mates j l[a] = B := by rw [ea, mates, compl_compl, erase_insert jB]
        have := j.2
        step as ⟨x, ex, _⟩
        have vx : (s ||| x).val = word l[a].1ᶜ := by
          rw [UScalar.val_or, ← hB, ex, Nat.shiftLeft_eq, one_mul, hm, Nat.mod_eq_of_lt (by
            rw [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by norm_num) (by have := j.2; simp [UScalarTy.numBits]; omega)), ← word_single, word_or, ea, compl_compl]
          congr 1; ext; simp
        have vc : (UScalar.cast .Usize (s ||| x)).val = word l[a].1ᶜ := by rw [cast_small _ (s ||| x).hBounds (.inl rfl), vx]
        step with sget ix _ (by rw [vc, li]; exact Refine.Pingo.Sd.word_lt _) as ⟨y, ey⟩
        have vy : (UScalar.cast .Usize y).val = a := by rw [cast_small _ (by scalar_tac) (.inl rfl), ey, vc, hx a ha]
        refine spec_bind (smut G _ (by rw [vy]; omega)) ?_
        rintro ⟨z, back⟩ ⟨ez, eb⟩
        rw [vy] at ez eb
        simp only [uncurry_apply_pair, bind_assoc_eq, bind_tc_ok]
        step with (ez ▸ h3 a ha).absorb k seed as ⟨z', hz⟩
        refine spec_mono (next _ (by simpa [eb] using h2) fun a' ha' => ?_) fun _ ⟨_, e, q⟩ => e ▸ q
        rw [eb, bang_set _ _ _ _ (by omega)]
        split
        · subst a'; simpa [mU, hB, BI] using hz
        · next ne =>
          have : word (mates j l[a']) ≠ s.val := fun q => ne (nd.getElem_inj_iff.1 (Subtype.ext (compl_injective (by
            rw [← insert_erase (mem_compl.2 ((mem _).1 (List.getElem_mem ha'))), ← insert_erase (mem_compl.2 ((mem _).1 (List.getElem_mem ha)))]
            exact congrArg _ ((Refine.Pingo.Sd.word_inj (q.trans hB.symm)).trans mU.symm)))))
          simpa only [show s.val ≤ word (mates j l[a']) ↔ s.val < word (mates j l[a']) by omega] using h3 a' ha'
      · next d =>
        simp only [bind_tc_ok]
        refine spec_mono (next _ h2 fun a ha => ?_) fun _ ⟨_, e, q⟩ => e ▸ q
        have : word (mates j l[a]) ≠ s.val := fun q => d (UScalar.eq_of_val_eq (by rw [en, hw, ← Refine.Pingo.Sd.word_inj (q.trans hB.symm), cm _ (List.getElem_mem ha)]))
        simpa only [show s.val ≤ word (mates j l[a]) ↔ s.val < word (mates j l[a]) by omega] using h3 a ha
    · next c =>
      have s0 : s.val = 0 := by scalar_tac
      refine (spec_ok _).2 ⟨h2, fun a ha => ?_⟩
      have : 0 < word (mates j l[a]) := Nat.pos_of_ne_zero fun q => by
        have := cm _ (List.getElem_mem ha)
        rw [Refine.Pingo.Sd.word_inj (V := ∅) q, card_empty] at this; omega
      simpa [s0, this] using h3 a ha
  · refine ⟨by rcases h0 with rfl | ⟨rfl, -⟩ <;> simp [hi], lg, fun a ha => ?_⟩
    rw [if_neg, List.append_nil]; exact hg a ha
    rintro ⟨m, q⟩
    rcases h0 with rfl | ⟨-, c⟩
    · have := (within_iff _ _).2 m
      have : word (mates j l[a]) &&& word I ≤ word I := Nat.and_le_right
      dsimp only at q; omega
    · have := card_le_card m; rw [cm _ (List.getElem_mem ha)] at this; omega

include hj in
theorem mix_loop (t f : Usize) (eT : t.val = Γ.row.T) (ef : f.val = Γ.row.f) (held : alloc.vec.Vec U64) (sds : alloc.vec.Vec U8) (hh : nats held.val = k.held)
    (hb : bytes sds.val = k.held.flatMap k.seed) (hl : ∀ H ∈ k.held, (k.seed H).length = 32)
    (ix : alloc.vec.Vec U32) (li : ix.val.length = 2 ^ Γ.row.T) (hx : ∀ a (ha : a < l.length), (ix.val[word l[a].1ᶜ]!).val = a) (X : Xofs) (lX : X.val.length = l.length)
    (hX : ∀ a (ha : a < l.length), Rooted k X.val[a]! (word (Seeds.group S l[a])) []) :
    key.Store.set_seeds_loop1 ⟨0#usize, held.len⟩ held sds set me t f ix X ⦃ X => X.val.length = l.length ∧
      ∀ a (ha : a < l.length), Rooted k X.val[a]! (word (Seeds.group S l[a])) (upTo k (word (Seeds.group S l[a])) k.held.length) ⦄ := by
  have bT := h.T; have fT := h.sizes.corrupt
  have lh : held.val.length = k.held.length := by rw [← hh]; simp
  let G (U : Sets Γ.row.T Γ.row.f) := word (Seeds.group S U)
  unfold key.Store.set_seeds_loop1
  refine index_loop _ (fun m (y : Xofs) => y.val.length = l.length ∧ ∀ a (ha : a < l.length), Rooted k y.val[a]! (G l[a]) (upTo k (G l[a]) m)) _ _ _ _ (by simp)
    ⟨lX, hX⟩ ?_ ?_
  · rintro m it it' X hm' e ⟨q1, q2⟩
    have mh : m.val < k.held.length := lh ▸ hm'
    have lsd : sds.val.length = 32 * k.held.length := by rw [← (Refine.Pingo.Rp.seed_at _ _ hl _ mh).1, ← hb, bytes_length]
    have := sds.property
    have eH : (held.val[m.val]!).val = k.held[m.val] := Refine.Pingo.Sto.nats_at hh _ mh
    simp only [key.Store.set_seeds_loop1.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    step with inside_loop S j h set hs me hm t eT held m hm' as ⟨I, r3⟩
    step as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    step as ⟨b, eb⟩
    refine spec_bind (Refine.Pingo.Rp.seed_slice _ _ hl sds.slice hb m a b mh (by omega) (by omega)) fun sd esd => ?_
    have bit : (k.held[m.val]).testBit k.i := (List.mem_filter.1 (List.getElem_mem mh)).2
    step as ⟨x5, e5, _⟩
    step as ⟨x6, e6, _⟩
    have vw : (UScalar.cast .U32 x6).val = Γ.row.T - Γ.row.f - 1 := by rw [cast_small _ (by omega) (.inr (.inr rfl))]; omega
    have fin (first : U32) (h0) := walk_loop k j h me hm l nd mem ix.deref (by rwa [deref_val]) (by simpa only [deref_val] using hx) sd
      {p | p ≠ j ∧ (held.val[m.val]!).val.testBit (S p)} (by simp) I _ first r3 vw h0 X.slice G (fun U => upTo k (G U) m.val) q1 q2
    have sp : key.spread sd I me (UScalar.cast .U32 x6) ix.deref X.slice ⦃ X' => X'.val.length = l.length ∧ ∀ a (ha : a < l.length), Rooted k X'.val[a]! (G l[a])
        (upTo k (G l[a]) m.val ++ if mates j l[a] ⊆ ({p | p ≠ j ∧ (held.val[m.val]!).val.testBit (S p)} : Finset (Place Γ)) then bytes sd.val else []) ⦄ := by
      unfold key.spread
      step with count32 I as ⟨c, ec⟩
      rw [r3, Refine.Pingo.Sd.ones_word (by omega)] at ec
      split <;> simp only [bind_tc_ok]
      · exact fin I (.inl rfl)
      · next d => exact fin 0#u32 (.inr ⟨rfl, by rw [← ec]; exact Nat.lt_of_not_le fun q => d ((UScalar.le_equiv ..).2 q)⟩)
    simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind sp fun X' q => (spec_ok _).2 ⟨_, rfl, q.1, fun a ha => ?_⟩
    have : k.held[m.val] &&& G l[a] = G l[a] ↔ mates j l[a] ⊆ ({p | p ≠ j ∧ (held.val[m.val]!).val.testBit (S p)} : Finset (Place Γ)) := by
      simp only [G, holds_iff, Seeds.group, mem_map, mates, subset_iff, mem_erase, mem_filter, mem_univ, true_and, eH]
      refine ⟨fun q p hp => ⟨hp.1, q _ ⟨p, hp.2, rfl⟩⟩, ?_⟩
      rintro q _ ⟨p, hp, rfl⟩
      by_cases c : p = j
      · subst c; exact hj ▸ bit
      · exact (q ⟨c, hp⟩).2
    rw [upTo_succ k _ _ mh, ← esd]; simp only [this]; exact q.2 a ha
  · rintro it it' X e q
    simp only [key.Store.set_seeds_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lh] using q⟩

end St

end Refine.PingoHelped
