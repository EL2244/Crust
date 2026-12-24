import Refine.Aggregate.Proof.Messages.MathDig
import Refine.Mldsa.Proof.Keccak
import Refine.Registry.Proof.Base
import Refine.Registry.Statement
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields Refine.Aggregate.Math.Keccak

/-! # The hash

The code's hash is a plain sponge of Keccak-p[1600, 12] over the states stateR. The circuit's hash on the same words is
chain of the unit, which perm_keccakP reads as the same permutation. -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP Result aggregate_registry Aggregate.Iop Aggregate.Iop.Fidelity ControlFlow
open Refine.Aggregate.Math.Keccak (State Lane lane lane_ofFn lane_ext)
open Refine.Aggregate.Math.Sponge (kw kw_zero getD_kw perm_keccakP)

/-! ## The permutation of the crate mldsa is the sponge's -/

theorem round_same : Fips204.Keccak.round = Aggregate.Math.Keccak.round := rfl
theorem constant_same : Fips204.Keccak.constant = constant := rfl

theorem keccakP_same (A : State) : Fips204.Keccak.keccakP 12 A = keccakP 12 A := by
  rewrite [Fips204.Keccak.keccakP_form (by decide)]; unfold keccakP
  rw [List.range'_eq_map_range, List.map_map, round_same, constant_same]
  rfl

theorem st_lane (a : Array U64 25#usize) (l : ℕ) (h : l < 25) : lane (Refine.Mldsa.st a) l = a.val[l]!.bv := by
  rw [Refine.Mldsa.st, lane_ofFn _ _ h]

/-! ## The code's sponge -/

/-- The state before the first call: the salt in lanes 17 to 22 and 24, and the word w in lane 23. -/
def ivR (salt : List Lane) (w : Lane) : State := Vector.ofFn fun l =>
  if 17 ≤ l.val ∧ l.val < 23 then salt.getD (l.val - 17) 0
  else if l.val = 23 then w else if l.val = 24 then salt.getD 6 0 else 0
/-- Word i of block t of the words, filled with zeros. -/
def blockR (ws : List Lane) (t i : ℕ) : Lane := ws.getD (16 * t + i) 0
/-- The input of call t: the block in lanes 0 to 15, zero in lane 16, and the other lanes of A. -/
def fillR (ws : List Lane) (t : ℕ) (A : State) : State := Vector.ofFn fun l =>
  if l.val < 16 then blockR ws t l.val else if l.val = 16 then 0 else lane A l.val
/-- The state after t calls. -/
def stateR (salt ws : List Lane) (w : Lane) : ℕ → State
  | 0 => ivR salt w
  | t + 1 => keccakP 12 (fillR ws t (stateR salt ws w t))
/-- The count of calls. -/
def callsR (len : ℕ) : ℕ := (len - 1) / 16 + 1

theorem lane_fillR (ws : List Lane) (t : ℕ) (A : State) (l : ℕ) (h : l < 25) : lane (fillR ws t A) l =
    if l < 16 then blockR ws t l else if l = 16 then 0 else lane A l := lane_ofFn _ l h
theorem lane_ivR (salt : List Lane) (w : Lane) (l : ℕ) (h : l < 25) : lane (ivR salt w) l =
    if 17 ≤ l ∧ l < 23 then salt.getD (l - 17) 0 else if l = 23 then w else if l = 24 then salt.getD 6 0 else 0 :=
  lane_ofFn _ l h

theorem absorb_loop_spec (state : Array U64 25#usize) (ws : Slice U64) (t : ℕ) («from» : Usize)
    (hf : «from».val = 16 * t) (hb : «from».val + 16 ≤ Usize.max) :
    hash.absorb_loop ⟨0#usize, 16#usize⟩ state ws «from» ⦃ s => ∀ l < 25,
      s.val[l]!.bv = if l < 16 then blockR (ws.val.map (·.bv)) t l else state.val[l]!.bv ⦄ := by
  unfold hash.absorb_loop
  refine Base.range_loop _ 16#usize (fun k s => ∀ l < 25,
    s.val[l]!.bv = if l < k then blockR (ws.val.map (·.bv)) t l else state.val[l]!.bv) _ ?_ ?_ 0#usize state
    (by simp) (fun l _ => by simp)
  · intro i it it' s hi hI hx
    simp only [hash.absorb_loop.body, hx, bind_tc_ok]
    step*
    have hl : ws.len.val = ws.val.length := rfl
    have fin : ∀ (x : U64), (x.bv = blockR (ws.val.map (·.bv)) t i.val) →
        (do let a ← s.update i x; ok (cont (it', a) :
          ControlFlow (core.ops.range.Range Usize × Array U64 25#usize) (Array U64 25#usize))) ⦃ r => ∃ s', r = cont (it', s') ∧ ∀ l < 25,
          (s'.val)[l]!.bv = if l < i.val + 1 then blockR (ws.val.map (·.bv)) t l else state.val[l]!.bv ⦄ := by
      intro x hx'
      step as ⟨a, ha⟩
      refine ⟨_, rfl, fun l hl' => ?_⟩
      rw [ha, Base.set_get _ _ _ _ (by scalar_tac)]
      by_cases e : l = i.val
      · subst e; rw [if_pos rfl, if_pos (by omega), hx']
      · rw [if_neg e, hI l hl']
        by_cases f : l < i.val
        · rw [if_pos f, if_pos (by omega)]
        · rw [if_neg f, if_neg (by omega)]
    by_cases c : i1 < ws.len
    · simp only [if_pos c]
      step as ⟨i4, h4⟩
      step as ⟨x, hx4⟩
      refine fin x ?_
      rw [hx4, blockR, List.getD_eq_getElem?_getD, List.getElem?_map, show 16 * t + i.val = i4.val by omega,
        List.getElem?_eq_getElem (by scalar_tac)]
      simp
    · simp only [if_neg c, bind_tc_ok]
      refine fin 0#u64 ?_
      rw [blockR, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; scalar_tac)]
      rfl
  · intro it it' s hI hx
    simp only [hash.absorb_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

theorem absorb_spec (state : Array U64 25#usize) (ws : Slice U64) (t : ℕ) («from» : Usize) (hf : «from».val = 16 * t)
    (hb : «from».val + 16 ≤ Usize.max) :
    hash.absorb state ws «from» ⦃ r => Refine.Mldsa.st r =
      keccakP 12 (fillR (ws.val.map (·.bv)) t (Refine.Mldsa.st state)) ⦄ := by
  unfold hash.absorb
  step with absorb_loop_spec state ws t «from» hf hb as ⟨s1, h1⟩
  step as ⟨s2, h2⟩
  step with Refine.Mldsa.keccak_p_spec as ⟨r, hr⟩
  rw [hr, keccakP_same]
  refine congrArg (keccakP 12) ?_
  refine lane_ext fun l hl => ?_
  rw [st_lane _ _ hl, lane_fillR _ _ _ _ hl, h2, Base.set_get _ _ _ _ (by scalar_tac)]
  by_cases e : l = 16
  · subst e; simp
  · rw [if_neg (show l ≠ (16#usize).val by simpa using e), h1 l hl, if_neg e, st_lane _ _ hl]

theorem loop0_spec (salt : Array U64 7#usize) (state : Array U64 25#usize) :
    hash.hash_loop0 ⟨0#usize, 6#usize⟩ salt state ⦃ s => ∀ l < 25,
      s.val[l]!.bv = if 17 ≤ l ∧ l < 23 then salt.val[l - 17]!.bv else state.val[l]!.bv ⦄ := by
  unfold hash.hash_loop0
  refine Base.range_loop _ 6#usize (fun k s => ∀ l < 25,
    s.val[l]!.bv = if 17 ≤ l ∧ l < 17 + k then salt.val[l - 17]!.bv else state.val[l]!.bv) _ ?_ ?_ 0#usize state
    (by simp) (fun l _ => by simp)
  · intro i it it' s hi hI hx
    simp only [hash.hash_loop0.body, hx, bind_tc_ok]
    step as ⟨x, hx'⟩
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun l hl => ?_⟩
    rw [ha, Base.set_get _ _ _ _ (by scalar_tac)]
    by_cases e : l = j.val
    · rw [if_pos e, if_pos (by scalar_tac), hx', show l - 17 = i.val by scalar_tac]
      exact congrArg _ (getElem!_pos salt.val i.val (by scalar_tac)).symm
    · rw [if_neg e, hI l hl]
      by_cases f : 17 ≤ l ∧ l < 17 + i.val
      · rw [if_pos f, if_pos (by omega)]
      · rw [if_neg f, if_neg (by scalar_tac)]
  · intro it it' s hI hx
    simp only [hash.hash_loop0.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, fun l hl => by rw [hI l hl]; rfl⟩

theorem loop1_spec (ws : Slice U64) (salt : List Lane) (w : Lane) (hl : ws.length < 2 ^ 24) (state : Array U64 25#usize)
    («from» : Usize) (t : ℕ) (hf : «from».val = 16 * (t + 1)) (ht : t = 0 ∨ 16 * t < ws.length)
    (hs : Refine.Mldsa.st state = stateR salt (ws.val.map (·.bv)) w (t + 1)) :
    hash.hash_loop1 ws state «from» ⦃ r =>
      Refine.Mldsa.st r = stateR salt (ws.val.map (·.bv)) w (callsR ws.length) ⦄ := by
  unfold hash.hash_loop1
  apply loop.spec_decr_nat (fun q => ws.length + 16 - q.2.val) (fun q => ∃ t, q.2.val = 16 * (t + 1) ∧
    (t = 0 ∨ 16 * t < ws.length) ∧ Refine.Mldsa.st q.1 = stateR salt (ws.val.map (·.bv)) w (t + 1))
  · rintro ⟨s, f⟩ ⟨t, h1, h2, h3⟩
    simp only [hash.hash_loop1.body]
    have hlen : ws.len.val = ws.length := rfl
    split
    · rename_i c
      step with absorb_spec s ws (t + 1) f (by rw [h1]) (by scalar_tac) as ⟨s', hs'⟩
      step as ⟨f', hf'⟩
      refine ⟨⟨t + 1, by rw [hf', h1]; ring, .inr (by scalar_tac), ?_⟩, by scalar_tac⟩
      rw [hs', h3]; rfl
    · rename_i c
      refine (WP.spec_ok _).2 ?_
      simp only at h1 h3
      show Refine.Mldsa.st s = _
      rw [h3]
      congr 1
      simp only [callsR]
      rcases h2 with h2 | h2
      · subst h2; scalar_tac
      · have : ws.length ≤ 16 * (t + 1) := by scalar_tac
        have : (ws.length - 1) / 16 = t := by omega
        omega
  · exact ⟨t, hf, ht, hs⟩

theorem hash_spec (ws : Slice U64) (domain tag : U64) (salt : Array U64 7#usize) (hl : ws.length < 2 ^ 24)
    (hd : domain.val < 2 ^ 24) (ht : tag.val < 2 ^ 16) :
    hash.hash ws domain tag salt ⦃ d => ∀ i < 7, d.val[i]!.bv = lane (stateR (salt.val.map (·.bv)) (ws.val.map (·.bv))
      (.ofNat 64 (tag.val + domain.val * 2 ^ 16 + ws.length * 2 ^ 40)) (callsR ws.length)) i ⦄ := by
  unfold hash.hash
  step with loop0_spec as ⟨s1, h1⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨s2, h2⟩
  step as ⟨i6, hi6⟩
  step as ⟨s3, h3⟩
  have iv : Refine.Mldsa.st s3 = ivR (salt.val.map (·.bv))
      (.ofNat 64 (tag.val + domain.val * 2 ^ 16 + ws.length * 2 ^ 40)) := by
    have hU : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    have hi' : i.val = domain.val * 2 ^ 16 := by
      rw [hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [hU]; omega)]
    have hl3 : i3.val = ws.length := by rw [hi3, UScalar.cast_val_eq]; simp; scalar_tac
    have hi4' : i4.val = ws.length * 2 ^ 40 := by
      rw [hi4, Nat.shiftLeft_eq, hl3, Nat.mod_eq_of_lt (by rw [hU]; omega)]
    have h5 : i5.val = tag.val + domain.val * 2 ^ 16 + ws.length * 2 ^ 40 := by omega
    have g : ∀ l < 25, s3.val[l]!.bv = if l = 24 then (salt.val[6]!).bv else if l = 23 then i5.bv
        else if 17 ≤ l ∧ l < 23 then (salt.val[l - 17]!).bv else 0 := by
      intro l hl
      rw [h3, Base.set_get _ _ _ _ (by scalar_tac), h2, Base.set_get _ _ _ _ (by scalar_tac)]
      rcases (by omega : l = 24 ∨ l = 23 ∨ (l ≠ 24 ∧ l ≠ 23)) with rfl | rfl | ⟨a, b⟩
      · simp [hi6]
      · simp
      · rw [if_neg (by simpa using a), if_neg (by simpa using b), h1 l hl, if_neg a, if_neg b]
        have z : ∀ l < 25, (Array.repeat 25#usize 0#u64).val[l]! = 0#u64 := by intro l hl; interval_cases l <;> rfl
        split_ifs
        · rfl
        · rw [z l hl]; rfl
    refine lane_ext fun l hl => ?_
    rw [st_lane _ _ hl, lane_ivR _ _ _ hl, g l hl]
    have hsl : salt.val.length = 7 := by simp
    split_ifs with c1 c2 c3 c4 c5 c6 <;> try omega
    · subst c1; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      simp
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ← h5, Nat.mod_eq_of_lt (by scalar_tac)]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      simp [getElem!_pos salt.val (l - 17) (by omega)]
    · rfl
  step with absorb_spec s3 ws 0 0#usize (by simp) (by scalar_tac) as ⟨s4, h4⟩
  step with loop1_spec ws (salt.val.map (·.bv)) (.ofNat 64 (tag.val + domain.val * 2 ^ 16 + ws.length * 2 ^ 40)) hl s4
    16#usize 0 (by simp) (.inl rfl) (by rw [h4, iv]; rfl) as ⟨s5, h5⟩
  step*
  intro j hj
  rw [← h5, st_lane _ _ (by omega)]
  interval_cases j <;> simp_all

/-! ## The circuit's hash on the same words -/

theorem call_eqR (ws : List Lane) (t : ℕ) (A : State) (m : List K) (cap : ℕ → K)
    (hm : ∀ i < 16, m.getD i 0 = kw (blockR ws t i)) (hc : ∀ l < 8, cap l = kw (lane A (17 + l)))
    (c : ℕ) (h : 49 ≤ c ∧ c < 64) :
    Fidelity.call limbs m cap c = kw (lane (keccakP 12 (fillR ws t A)) (if c < 56 then c - 49 else c - 39)) := by
  have u : limbs.U = perm := rfl
  rw [Fidelity.call, u]
  refine perm_keccakP _ _ (fun l hl => ?_) ?_ (fun l a b => ?_) c h
  · rw [lane_fillR _ _ _ _ (by omega), if_pos hl, if_pos hl, hm l hl]
  · rw [lane_fillR _ _ _ _ (by omega)]; rfl
  · rw [lane_fillR _ _ _ _ b, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      hc _ (by omega), show 17 + (l - 1 - 16) = l by omega]

theorem chain_eqR (salt ws : List Lane) (w : Lane) (i : ℕ) (hi : i < 7) : ∀ (n t : ℕ) (cap : ℕ → K),
    (∀ l < 8, cap l = kw (lane (stateR salt ws w t) (17 + l))) →
    chain limbs n ((ws.map kw).drop (16 * t)) cap (49 + i) = kw (lane (stateR salt ws w (t + n + 1)) i)
  | 0, t, cap, hc => by
    rw [chain, call_eqR ws t _ _ cap (fun j _ => ?_) hc _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rfl
    · rw [blockR, ← getD_kw]; simp [List.getD_eq_getElem?_getD]
  | n + 1, t, cap, hc => by
    rw [chain, List.drop_drop, show 16 * t + 16 = 16 * (t + 1) by omega, chain_eqR salt ws w i hi n (t + 1),
      show t + 1 + n + 1 = t + (n + 1) + 1 by omega]
    intro l hl
    rw [call_eqR ws t _ _ cap (fun j hj => ?_) hc _ (by omega), if_neg (by omega), show 56 + l - 39 = 17 + l by omega]
    · rfl
    · rw [blockR, ← getD_kw]; simp [List.getD_eq_getElem?_getD, hj]

theorem hashT_eqR (salt : Array U64 7#usize) (ws : List U64) (domain tag : ℕ) (h29 : domain ≠ 0x29)
    (ht : tag < 2 ^ 16) (i : ℕ) (hi : i < 7) :
    hashT limbs (Shown.wide (saltOf salt)) domain (word tag) (words ws) i =
      kw (lane (stateR (salt.val.map (·.bv)) (ws.map (·.bv)) (.ofNat 64 (tag + domain * 2 ^ 16 + ws.length * 2 ^ 40))
        (callsR ws.length)) i) := by
  have hw : words ws = (ws.map (·.bv)).map kw := by simp [words, kw]
  rw [hashT, if_neg h29, if_neg h29, hw]
  have := chain_eqR (salt.val.map (·.bv)) (ws.map (·.bv))
    (.ofNat 64 (tag + domain * 2 ^ 16 + ws.length * 2 ^ 40)) i hi ((ws.length - 1) / 16) 0
  rw [Nat.mul_zero, List.drop_zero, Nat.zero_add] at this
  simp only [List.length_map]
  refine this _ fun l hl => ?_
  have hs : (salt.val.map (·.bv)).length = 7 := by simp
  rw [stateR, lane_ivR _ _ _ (by omega)]
  by_cases a : l < 6
  · rw [if_pos a, if_pos (by omega), Nat.add_sub_cancel_left, Shown.wide, dif_pos (by omega), saltOf,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
    simp [kw, getElem!_pos salt.val l (by simp; omega)]
  by_cases b : l = 6
  · subst b
    rw [if_neg a, if_pos rfl, if_neg (by omega), if_pos (by omega), kw, BitVec.toNat_ofNat, word_mod]
    show word tag + word (domain * 2 ^ 16 + ws.length * 2 ^ 40) = _
    rw [show domain * 2 ^ 16 + ws.length * 2 ^ 40 = (domain + ws.length * 2 ^ 24) * 2 ^ 16 by ring,
      words_read.2.1 tag _ ht, show tag + domain * 2 ^ 16 + ws.length * 2 ^ 40 =
        tag + (domain + ws.length * 2 ^ 24) * 2 ^ 16 by ring]
  · have : l = 7 := by omega
    subst this
    rw [if_neg a, if_neg b, if_neg (by omega), if_neg (by omega), if_pos (by omega), Shown.wide, dif_pos (by omega),
      saltOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
    simp [kw]

theorem hashes : Hashes := by
  intro ws domain tag salt hl hd h29 ht
  refine spec_mono (hash_spec ws domain tag salt hl hd ht) fun d h => ?_
  have hd7 : d.val.length = 7 := by simp
  rw [Built.hashed]
  refine List.ext_getElem (by simp [words, hd7]) fun i h1 h2 => ?_
  have hi : i < 7 := by simpa using h2
  rw [List.getElem_map, List.getElem_range, hashT_eqR salt ws.val domain.val tag.val h29 ht i hi, ← h i hi]
  simp only [words, List.getElem_map, kw, getElem!_pos d.val i (by omega)]
  rfl

end Refine.Registry
