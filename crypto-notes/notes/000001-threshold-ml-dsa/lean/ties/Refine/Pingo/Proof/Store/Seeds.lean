import Refine.Pingo.Proof.Store.Sets
/-! # The seeds of the groups of a signer set -/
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
variable {Γ : Family} (k : Keyed Γ.row) (S : Place Γ ↪ Party Γ) (j : Place Γ)
abbrev Xofs := alloc.vec.Vec mldsa.keccak.Xof
/-- x has taken the name of the group w and then b. -/
def Rooted (x : mldsa.keccak.Xof) (w : ℕ) (b : Bytes) : Prop := Took x 136 24 0x04 (Mldsa.cshakeHead [] (label "pingo/key-root") ++ (k.sid ++ le 8 w ++ b))
instance : Inhabited mldsa.keccak.Xof := ⟨⟨default, default, default, default, default⟩⟩
theorem Rooted.absorb {x w b} (h : Rooted k x w b) (s : Slice U8) : mldsa.keccak.Xof.absorb x s ⦃ y => Rooted k y w (b ++ bytes s.val) ⦄ :=
  spec_mono (Mldsa.absorb_spec x s h) fun y hy => by simpa [Rooted] using hy
/-- The seeds among the first m that all members of w hold. -/
def upTo (w m : ℕ) : Bytes := ((k.held.take m).filter fun H => H &&& w = w).flatMap k.seed
theorem upTo_succ (w m : ℕ) (h : m < k.held.length) : upTo k w (m + 1) = upTo k w m ++ if k.held[m] &&& w = w then k.seed k.held[m] else [] := by
  rw [upTo, List.take_succ_eq_append_getElem h, List.filter_append, List.flatMap_append]
  congr 1; split <;> simp [*]
theorem seed_of_spec (kid : Digest) (hk : bytes kid.val = k.kid) (G : U64) (hG : G.val.testBit k.i) (x) (hx : Rooted k x G.val (upTo k G.val k.held.length)) :
    (do let y ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone x; key.seed_of kid G y) ⦃ r => bytes r.val = k.sigma G.val ⦄ := by
  have c : mldsa.keccak.Xof.Insts.CoreCloneClone.clone x = ok x := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 x.state fun y _ => rfl)
    simp [mldsa.keccak.Xof.Insts.CoreCloneClone.clone, e, lift]
  rw [c, bind_tc_ok]
  unfold key.seed_of
  step with Mldsa.digest64_spec x hx as ⟨a, ha⟩
  have : bytes a.val = k.root G.val := by
    rw [ha, ← Four.cshake_eq _ (by decide), Keyed.root, upTo, List.take_length, Keyed.held, List.filter_filter, List.filter_congr (q := fun H => H &&& G.val = G.val) fun H _ => ?_]
    · rfl
    · by_cases c : H &&& G.val = G.val
      · rw [← c, Nat.testBit_and, Bool.and_eq_true] at hG; simp [c, hG.1]
      · simp [c]
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (Rp.head_of "pingo/key-sigma" _ (by decide) (by decide) (by decide)) fun y hy => ?_
  step with Mldsa.with_spec y _ hy as ⟨y1, h1⟩
  step with Mldsa.with_spec y1 _ h1 as ⟨y2, h2⟩
  refine spec_bind (Pₘ := fun s => s = a.to_slice) ((spec_ok _).2 rfl) ?_
  rintro _ rfl
  step with Mldsa.with_spec y2 _ h2 as ⟨y3, h3⟩
  refine spec_mono (Mldsa.digest32_spec y3 h3) fun r hr => hr.trans ?_
  rw [List.append_assoc, List.append_assoc, ← Four.cshake_eq _ (by decide), Keyed.sigma, hashed, ← this, ← hk, List.append_assoc]
  simp [u64_to_le]

variable {g : key.Group} (h : OnRow g.d Γ.row) (set : Slice Usize) (hs : nats set.val = List.ofFn (S · |>.val)) (hj : S j = k.i) (me : Usize) (hm : me.val = j)
include h hs hj hm
theorem pair_loop (t : Usize) (ht : t.val = Γ.row.T) (v : alloc.vec.Vec U64) (m : Usize) (lm : m.val < v.val.length) (hi : (v.val[m.val]!).val.testBit k.i) (seed : Slice U8)
    (P : Xofs) (b : Place Γ → Bytes) (lp : P.val.length = Γ.row.T) (hp : ∀ p : Place Γ, Rooted k P.val[p.val]! (word {S j, S p}) (b p)) :
    key.Store.seeds_of_loop2_loop0 ⟨0#usize, t⟩ v set me P m seed 0#u32 ⦃ P' I => P'.val.length = Γ.row.T ∧
      (∀ p : Place Γ, Rooted k P'.val[p.val]! (word {S j, S p}) (b p ++ if (v.val[m.val]!).val &&& word {S j, S p} = word {S j, S p} then bytes seed.val else [])) ∧
      I.val = word ({p | p ≠ j ∧ (v.val[m.val]!).val.testBit (S p)} : Finset (Place Γ)) ⦄ := by
  obtain ⟨ls, at'⟩ := at_set set hs
  have bT := h.bounds.T
  unfold key.Store.seeds_of_loop2_loop0
  refine index_loop _ (fun n (x : Xofs × U32) => x.1.val.length = Γ.row.T ∧
    (∀ p : Place Γ, Rooted k x.1.val[p.val]! (word {S j, S p}) (b p ++ if p.val < n ∧ (v.val[m.val]!).val.testBit (S p) then bytes seed.val else [])) ∧
    x.2.val = word ({p | p.val < n ∧ p ≠ j ∧ (v.val[m.val]!).val.testBit (S p)} : Finset (Place Γ))) _ _ _ _ (by simp) ⟨lp, by simpa using hp, by simp [word]⟩ ?_ ?_
  · rintro p it it' ⟨P, I⟩ hp' e ⟨h1, h2, h3⟩
    have pT : p.val < Γ.row.T := ht ▸ hp'
    dsimp only at h1 h2 h3
    simp only [key.Store.seeds_of_loop2_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with uget v m lm as ⟨H, eH⟩
    step with sget set p (by omega) as ⟨x, ex⟩
    have vx : x.val = S ⟨p.val, pT⟩ := ex ▸ at' ⟨p.val, pT⟩
    step with bit_spec H x (by have := (S ⟨p.val, pT⟩).2; omega) as ⟨y, ey⟩
    rw [vx, eH] at ey
    split
    · next c =>
      step as ⟨u, eu, _⟩
      step with umut P p (by omega) as ⟨z, back, ez, eb⟩
      step with (ez ▸ h2 ⟨p.val, pT⟩).absorb k seed as ⟨z', hz⟩
      refine ⟨_, rfl, by simpa [eb] using h1, fun q => ?_, ?_⟩
      · dsimp only
        rw [eb, bang_set _ _ _ _ (by omega)]
        split
        · next d => obtain rfl : q = ⟨p.val, pT⟩ := Fin.ext d; rw [if_neg (by omega), List.append_nil] at hz; rwa [if_pos ⟨Nat.lt_succ_self _, ey.1 c⟩]
        · next d => simpa only [show q.val < p.val + 1 ↔ q.val < p.val by omega] using h2 q
      · have : u.val = word (if ⟨p.val, pT⟩ = j then ∅ else {⟨p.val, pT⟩} : Finset (Place Γ)) := by
          rw [eu, Nat.shiftLeft_eq]
          split
          · next d => rw [show p = me from UScalar.eq_of_val_eq (by rw [hm, ← d])]; simp [word, core.convert.num.FromU32Bool.from]
          · next d =>
            have : p ≠ me := fun q => d (Fin.ext (by rw [← hm, ← q]))
            have b : 2 ^ p.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
            simp only [word_single, core.convert.num.FromU32Bool.from, bne_iff_ne, ne_eq, this, not_false_eq_true, if_true, U32.size, U32.numBits, UScalarTy.numBits]
            exact (congrArg (· % 2 ^ 32) (one_mul _)).trans (Nat.mod_eq_of_lt b)
        dsimp only
        rw [UScalar.val_or, h3, this, word_or]
        congr 1; ext q
        simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases d : q = ⟨p.val, pT⟩
        · subst d; have := ey.1 c; split <;> simp only [*] <;> simp [*]
        · have : q.val ≠ p.val := fun e => d (Fin.ext e)
          split <;> simp [d, show q.val < p.val + 1 ↔ q.val < p.val by omega]
    · next c =>
      have n (q : Place Γ) : (q.val < p.val + 1 ∧ (v.val[m.val]!).val.testBit (S q)) ↔ (q.val < p.val ∧ (v.val[m.val]!).val.testBit (S q)) :=
        ⟨fun a => ⟨Nat.lt_of_le_of_ne (by omega) fun d => c (ey.2 ((Fin.ext d : q = ⟨p.val, pT⟩) ▸ a.2)), a.2⟩, fun a => ⟨by omega, a.2⟩⟩
      refine (spec_ok _).2 ⟨_, rfl, h1, fun q => by simpa only [n] using h2 q, h3.trans ?_⟩
      congr 1; ext q; have := n q
      simp only [mem_filter, mem_univ, true_and]; tauto
  · rintro it it' ⟨P, I⟩ e ⟨h1, h2, h3⟩
    simp only [key.Store.seeds_of_loop2_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun p => ?_, by simpa [ht] using h3⟩
    have := h2 p
    simp only [ht, p.2, true_and] at this
    simpa only [holds_iff, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, hj, hi, true_and] using hj ▸ this

variable (l : List (Sets Γ.row.T Γ.row.f)) (nd : l.Nodup) (mem : ∀ U, U ∈ l ↔ j ∉ U.1)
/-- The other members of the group of U. -/
def mates (U : Sets Γ.row.T Γ.row.f) : Finset (Place Γ) := U.1ᶜ.erase j
include nd mem
omit hs hj in
theorem walk_loop (ix : alloc.vec.Vec U32) (li : ix.val.length = 2 ^ Γ.row.T) (hx : ∀ a (ha : a < l.length), (ix.val[word l[a].1ᶜ]!).val = a)
    (seed : Slice U8) (I : Finset (Place Γ)) (hI : j ∉ I) (inside want first : U32) (hi : inside.val = word I) (hw : want.val = Γ.row.T - Γ.row.f - 1)
    (h0 : first = inside ∨ first = 0#u32 ∧ #I < want.val) (G : Xofs) (w : Sets Γ.row.T Γ.row.f → ℕ) (b : Sets Γ.row.T Γ.row.f → Bytes) (lg : G.val.length = l.length)
    (hg : ∀ a (ha : a < l.length), Rooted k G.val[a]! (w l[a]) (b l[a])) :
    key.Store.seeds_of_loop2_loop1 me ix G seed inside want first ⦃ G' => G'.val.length = l.length ∧
      ∀ a (ha : a < l.length), Rooted k G'.val[a]! (w l[a]) (b l[a] ++ if mates j l[a] ⊆ I then bytes seed.val else []) ⦄ := by
  have bT := h.bounds.T
  have fT := h.bounds.sizes.corrupt
  have cm (U) (hU : U ∈ l) : #(mates j U) = Γ.row.T - Γ.row.f - 1 := by
    rw [mates, card_erase_of_mem (mem_compl.2 ((mem U).1 hU)), card_compl, Fintype.card_fin, U.2]
  unfold key.Store.seeds_of_loop2_loop1
  refine loop.spec_decr_nat (fun x => x.2.val) (fun (x : Xofs × U32) => x.2.val &&& word I = x.2.val ∧ x.1.val.length = l.length ∧
    ∀ a (ha : a < l.length), Rooted k x.1.val[a]! (w l[a]) (b l[a] ++ if mates j l[a] ⊆ I ∧ x.2.val < word (mates j l[a]) then bytes seed.val else [])) _ _ _ ?_ ?_
  · rintro ⟨G, s⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [key.Store.seeds_of_loop2_loop1.body, lift, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    split
    · next c =>
      have s0 : 0 < s.val := by scalar_tac
      step with count32 s as ⟨n, en⟩
      obtain ⟨B, hB⟩ : ∃ B : Finset (Place Γ), word B = s.val := ⟨_, word_bits (h1 ▸ (Nat.and_le_right).trans_lt (Sd.word_lt I))⟩
      have BI : B ⊆ I := (within_iff B I).1 (hB ▸ h1)
      rw [← hB, Sd.ones_word (by omega)] at en
      have next (G' : Xofs) (l' : G'.val.length = l.length) (q : ∀ a (ha : a < l.length), Rooted k G'.val[a]! (w l[a])
          (b l[a] ++ if mates j l[a] ⊆ I ∧ s.val ≤ word (mates j l[a]) then bytes seed.val else [])) :
          (do let i1 ← s - 1#u32; ok (ControlFlow.cont (G', i1 &&& inside)) : Result (ControlFlow (Xofs × U32) Xofs)) ⦃ r => ∃ x, r = .cont x ∧
            x.2.val &&& word I = x.2.val ∧ x.1.val.length = l.length ∧ (∀ a (ha : a < l.length), Rooted k x.1.val[a]! (w l[a])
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
          congr 1; ext; simp [or_comm]
        have vc : (UScalar.cast .Usize (s ||| x)).val = word l[a].1ᶜ := by rw [cast_small _ (s ||| x).hBounds (.inl rfl), vx]
        step with uget ix _ (by rw [vc, li]; exact Sd.word_lt _) as ⟨y, ey⟩
        have vy : (UScalar.cast .Usize y).val = a := by rw [cast_small _ (by scalar_tac) (.inl rfl), ey, vc, hx a ha]
        refine spec_bind (umut G _ (by rw [vy]; omega)) ?_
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
            exact congrArg _ ((Sd.word_inj (q.trans hB.symm)).trans mU.symm)))))
          simpa only [show s.val ≤ word (mates j l[a']) ↔ s.val < word (mates j l[a']) by omega] using h3 a' ha'
      · next d =>
        simp only [bind_tc_ok]
        refine spec_mono (next _ h2 fun a ha => ?_) fun _ ⟨_, e, q⟩ => e ▸ q
        have : word (mates j l[a]) ≠ s.val := fun q => d (UScalar.eq_of_val_eq (by rw [en, hw, ← Sd.word_inj (q.trans hB.symm), cm _ (List.getElem_mem ha)]))
        simpa only [show s.val ≤ word (mates j l[a]) ↔ s.val < word (mates j l[a]) by omega] using h3 a ha
    · next c =>
      have s0 : s.val = 0 := by scalar_tac
      refine (spec_ok _).2 ⟨h2, fun a ha => ?_⟩
      have : 0 < word (mates j l[a]) := Nat.pos_of_ne_zero fun q => by
        have := cm _ (List.getElem_mem ha)
        rw [Sd.word_inj (V := ∅) q, card_empty] at this; omega
      simpa [s0, this] using h3 a ha
  · refine ⟨by rcases h0 with rfl | ⟨rfl, -⟩ <;> simp [hi], lg, fun a ha => ?_⟩
    rw [if_neg, List.append_nil]; exact hg a ha
    rintro ⟨m, q⟩
    rcases h0 with rfl | ⟨-, c⟩
    · have := (within_iff _ _).2 m
      have : word (mates j l[a]) &&& word I ≤ word I := Nat.and_le_right
      dsimp only at q; omega
    · have := card_le_card m; rw [cm _ (List.getElem_mem ha)] at this; omega

theorem mix_loop (held : alloc.vec.Vec U64) (sds : alloc.vec.Vec U8) (hh : nats held.val = k.held) (hb : bytes sds.val = k.held.flatMap k.seed) (hl : ∀ H ∈ k.held, (k.seed H).length = 32)
    (ix : alloc.vec.Vec U32) (li : ix.val.length = 2 ^ Γ.row.T) (hx : ∀ a (ha : a < l.length), (ix.val[word l[a].1ᶜ]!).val = a) (X P : Xofs) (lX : X.val.length = l.length)
    (hX : ∀ a (ha : a < l.length), Rooted k X.val[a]! (word (Seeds.group S l[a])) []) (lP : P.val.length = Γ.row.T) (hP : ∀ p : Place Γ, Rooted k P.val[p.val]! (word {S j, S p}) []) :
    key.Store.seeds_of_loop2 ⟨0#usize, held.len⟩ held sds set me g.d.row.t g.d.row.f ix X P ⦃ X P =>
      (X.val.length = l.length ∧ ∀ a (ha : a < l.length), Rooted k X.val[a]! (word (Seeds.group S l[a])) (upTo k (word (Seeds.group S l[a])) k.held.length)) ∧
      P.val.length = Γ.row.T ∧ ∀ p : Place Γ, Rooted k P.val[p.val]! (word {S j, S p}) (upTo k (word {S j, S p}) k.held.length) ⦄ := by
  have bT := h.bounds.T; have fT := h.bounds.sizes.corrupt; have eT := h.1.T; have ef := h.1.f
  have lh : held.val.length = k.held.length := by rw [← hh]; simp
  let G (U : Sets Γ.row.T Γ.row.f) := word (Seeds.group S U)
  unfold key.Store.seeds_of_loop2
  refine index_loop _ (fun m (y : Xofs × Xofs) => (y.1.val.length = l.length ∧ ∀ a (ha : a < l.length), Rooted k y.1.val[a]! (G l[a]) (upTo k (G l[a]) m)) ∧
    y.2.val.length = Γ.row.T ∧ ∀ p : Place Γ, Rooted k y.2.val[p.val]! (word {S j, S p}) (upTo k (word {S j, S p}) m)) _ _ _ _ (by simp)
    ⟨⟨lX, hX⟩, lP, hP⟩ ?_ ?_
  · rintro m it it' ⟨X, P⟩ hm' e ⟨⟨q1, q2⟩, q3, q4⟩
    have mh : m.val < k.held.length := lh ▸ hm'
    have lsd : sds.val.length = 32 * k.held.length := by rw [← (Rp.seed_at _ _ hl _ mh).1, ← hb, bytes_length]
    have := sds.property
    have eH : (held.val[m.val]!).val = k.held[m.val] := nats_at hh _ mh
    simp only [key.Store.seeds_of_loop2.body, e, bind_tc_ok, lift]
    step as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    step as ⟨b, eb⟩
    refine spec_bind (Rp.seed_slice _ _ hl sds.slice hb m a b mh (by omega) (by omega)) fun sd esd => ?_
    have bit : (k.held[m.val]).testBit k.i := (List.mem_filter.1 (List.getElem_mem mh)).2
    step with pair_loop k S j h set hs hj me hm _ eT held m hm' (eH ▸ bit) sd P _ q3 q4 as ⟨P', I, r1, r2, r3⟩
    step as ⟨x5, e5, _⟩
    step as ⟨x6, e6, _⟩
    step with count32 I as ⟨c, ec⟩
    rw [r3, Sd.ones_word (by omega)] at ec
    have vw : (UScalar.cast .U32 x6).val = Γ.row.T - Γ.row.f - 1 := by rw [cast_small _ (by omega) (.inr (.inr rfl))]; omega
    have fin (first : U32) (h0) := walk_loop k j h me hm l nd mem ix li hx sd {p | p ≠ j ∧ (held.val[m.val]!).val.testBit (S p)} (by simp) I _ first r3 vw h0 X G (fun U => upTo k (G U) m.val) q1 q2
    have last (X' : Xofs) (q : X'.val.length = l.length ∧ ∀ a (ha : a < l.length), Rooted k X'.val[a]! (G l[a]) (upTo k (G l[a]) m.val ++
        if mates j l[a] ⊆ ({p | p ≠ j ∧ (held.val[m.val]!).val.testBit (S p)} : Finset (Place Γ)) then bytes sd.val else [])) :
        (X'.val.length = l.length ∧ ∀ a (ha : a < l.length), Rooted k X'.val[a]! (G l[a]) (upTo k (G l[a]) (m.val + 1))) ∧
        P'.val.length = Γ.row.T ∧ ∀ p : Place Γ, Rooted k P'.val[p.val]! (word {S j, S p}) (upTo k (word {S j, S p}) (m.val + 1)) := by
      refine ⟨⟨q.1, fun a ha => ?_⟩, r1, fun p => by rw [upTo_succ k _ _ mh, ← esd, ← eH]; exact r2 p⟩
      have : k.held[m.val] &&& G l[a] = G l[a] ↔ mates j l[a] ⊆ ({p | p ≠ j ∧ (held.val[m.val]!).val.testBit (S p)} : Finset (Place Γ)) := by
        simp only [G, holds_iff, Seeds.group, mem_map, mates, subset_iff, mem_erase, mem_filter, mem_univ, true_and, eH]
        refine ⟨fun q p hp => ⟨hp.1, q _ ⟨p, hp.2, rfl⟩⟩, ?_⟩
        rintro q _ ⟨p, hp, rfl⟩
        by_cases c : p = j
        · subst c; exact hj ▸ bit
        · exact (q ⟨c, hp⟩).2
      rw [upTo_succ k _ _ mh, ← esd]; simpa only [this] using q.2 a ha
    split <;> simp only [bind_tc_ok]
    · exact spec_bind (fin I (.inl rfl)) fun X' q => (spec_ok _).2 ⟨_, rfl, and_assoc.1 (last X' q)⟩
    · next d => exact spec_bind (fin 0#u32 (.inr ⟨rfl, by rw [← ec]; exact Nat.lt_of_not_le fun q => d ((UScalar.le_equiv ..).2 q)⟩)) fun X' q => (spec_ok _).2 ⟨_, rfl, and_assoc.1 (last X' q)⟩
  · rintro it it' ⟨X, P⟩ e q
    simp only [key.Store.seeds_of_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lh] using q⟩

end Sto
namespace Sto
variable {Γ : Family}
theorem seeds_of_spec (hw : Words64) (hπ : Counts Γ.places) (s : key.Store) (x) (k : Keyed Γ.row) (st : IsStore s Γ.row x k) (set : Slice Usize) (S : Place Γ ↪o Party Γ) (j : Place Γ)
    (hs : nats set.val = List.ofFn (S · |>.val)) (hj : S j = k.i) (me : Usize) (hm : me.val = j) (pl : key.Store.place s set = ok (.Ok me)) :
    key.Store.seeds_of s set ⦃ r => ∃ a b, r = .Ok (a, b) ∧ IsSeeds (f := Γ.row.f) Γ.places a j (fun U => word (Seeds.group S.toEmbedding U)) (fun U => k.sigma (word (Seeds.group S.toEmbedding U))) ∧
      b.val.val.map (bytes ·.val) = List.ofFn fun p => k.sigma (word {S j, S p}) ⦄ := by
  obtain ⟨rc, sid, -, kid, pi, hh, hb, hl⟩ := st
  have h := rc.row.1
  have bT := h.bounds.T; have fT := h.bounds.sizes.corrupt; have := j.2; have big := hw.max
  have eT := h.1.T; have ef := h.1.f
  obtain ⟨ls, at'⟩ := at_set set (S := S.toEmbedding) hs
  have sid' : bytes s.group.val.sid.val = k.sid := rc.names.1.trans sid.symm
  have lh : s.held.val.length = k.held.length := by rw [← hh]; simp
  let G (U : Sets Γ.row.T Γ.row.f) := word (Seeds.group S.toEmbedding U)
  unfold key.Store.seeds_of
  simp only [pl, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new]
  step with Sd.sets_spec s.group.val.d.row.t s.group.val.d.row.f me (by omega) (by omega) as ⟨sets, h1⟩
  rw [eT, ef] at h1
  obtain ⟨l, hl'⟩ := Sd.exists_sets (T := Γ.row.T) (f := Γ.row.f) (by omega) (nats sets.val) fun u hu => by
    rw [h1, List.mem_filter, List.mem_range] at hu; exact ⟨hu.1, (of_decide_eq_true hu.2).1⟩
  have pw : (nats sets.val).Pairwise (· < ·) := h1 ▸ List.pairwise_lt_range.filter _
  have nd : l.Nodup := List.Nodup.of_map _ (hl' ▸ pw.imp ne_of_lt)
  have mem : ∀ U, U ∈ l ↔ j ∉ U.1 := fun U => by
    rw [← Sd.testBit_word, ← List.mem_map_of_injective (f := fun U : Sets Γ.row.T Γ.row.f => word U.1) fun _ _ e => Subtype.ext (Sd.word_inj e), ← hl', h1]
    simp [Sd.word_lt, Sd.ones_word (show Γ.row.T ≤ 32 by omega), U.2, hm]
  have ll : sets.val.length = l.length := by simpa using congrArg List.length hl'
  have gs (a : ℕ) (ha : a < l.length) : (sets.val[a]!).val = word l[a].1 := by
    have := congrArg (·[a]?) hl'
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (ll ▸ ha : a < sets.val.length), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos sets.val a (ll ▸ ha), this]
  have p17 : 2 ^ Γ.row.T ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) bT.2.1
  have lc : l.length ≤ 2 ^ Γ.row.T := by rw [← ll, ← nats_length, h1]; exact (List.length_filter_le ..).trans (by simp)
  step as ⟨o, eo, _⟩
  have vo : o.val = 2 ^ Γ.row.T := by rw [eo, eT, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  have : 0 < 2 ^ Γ.row.T := by positivity
  step as ⟨all, ea, _⟩
  step as ⟨n, en, _⟩
  · have := System.Platform.le_numBits; omega
  have us : Usize.size = 2 ^ 64 := by rw [Usize.size, Usize.numBits, UScalarTy.numBits, hw]
  have vn : n.val = 2 ^ Γ.row.T := by rw [en, eT, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by omega)
  step with Mem.zeros_spec core.clone.CloneU32 n 0#u32 rfl as ⟨ix, _, eqi, ei⟩
  simp only [eqi, Mem.space_eq, branch_ok, bind_tc_ok]
  have one : key.Store.seeds_of_loop0 ⟨0#usize, sets.len⟩ set s.group.val.sid sets all ix (alloc.vec.Vec.with_capacity _ sets.len) ⦃ ix X => ix.val.length = 2 ^ Γ.row.T ∧
      X.val.length = l.length ∧ ∀ a (ha : a < l.length), (ix.val[word l[a].1ᶜ]!).val = a ∧ Rooted k X.val[a]! (G l[a]) [] ⦄ := by
    unfold key.Store.seeds_of_loop0
    refine index_loop _ (fun m (y : alloc.vec.Vec U32 × Xofs) => y.1.val.length = 2 ^ Γ.row.T ∧ y.2.val.length = m ∧
      ∀ a (ha : a < l.length), a < m → (y.1.val[word l[a].1ᶜ]!).val = a ∧ Rooted k y.2.val[a]! (G l[a]) []) _ _ _ _ (by simp) ⟨by simp [ei, vn], rfl, nofun⟩ ?_ ?_
    · rintro a it it' ⟨ix, X⟩ ha e ⟨q1, q2, q3⟩
      have ha' : a.val < l.length := ll ▸ ha
      dsimp only at q1 q2 q3
      simp only [key.Store.seeds_of_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with uget sets a ha as ⟨u, eu⟩
      have vu : u.val = word l[a.val].1 := eu ▸ gs _ ha'
      have vc : (UScalar.cast .Usize (all ^^^ u)).val = word l[a.val].1ᶜ := by
        rw [cast_small _ (all ^^^ u).hBounds (.inl rfl), UScalar.val_xor, ea, vo, vu, ← Rp.word_compl l[a.val].1ᶜ, compl_compl]
      step with umut ix _ (by rw [vc, q1]; exact Sd.word_lt _) as ⟨_, back, _, eb⟩
      step with uget sets a ha as ⟨u', eu'⟩
      step with Sd.group_spec S.toEmbedding (by omega) (by omega) set hs l[a.val] u' (eu' ▸ gs _ ha') as ⟨w, ew⟩
      step with Rp.root_head s.group.val.sid w as ⟨y, hy⟩
      step as ⟨X', eX⟩
      refine ⟨_, rfl, by simpa [eb] using q1, by simp [eX, q2], fun b hb lt => ?_⟩
      dsimp only
      rw [eb, vc, bang_set _ _ _ _ (q1 ▸ Sd.word_lt _), eX]
      by_cases c : b = a.val
      · subst c
        rw [if_pos rfl, cast_small _ (by omega) (.inr (.inr rfl)), getElem!_pos _ _ (by simp [q2]), List.getElem_append_right (by omega)]
        exact ⟨rfl, by simpa [Rooted, q2, sid', ew] using hy⟩
      · rw [if_neg fun q => c (nd.getElem_inj_iff.1 (Subtype.ext (compl_injective (Sd.word_inj q)))), getElem!_pos (X.val ++ _) b (by simp; omega),
          List.getElem_append_left (by omega), ← getElem!_pos X.val b (by omega)]
        exact q3 b hb (by omega)
    · rintro it it' ⟨ix, X⟩ e ⟨q1, q2, q3⟩
      simp only [key.Store.seeds_of_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q1, q2.trans ll, fun a ha => q3 a ha (by simpa [ll] using ha)⟩
  step with one as ⟨ix, X, li, lX, hX⟩
  have pair (p : Usize) (hp : p.val < Γ.row.T) {β} (f : U64 → U64 → Result β) (Q : β → Prop) (q : ∀ a c : U64, (a ||| c).val = word {S j, S ⟨p.val, hp⟩} → f a c ⦃ Q ⦄) :
      (do let a ← 1#u64 <<< s.party; let b ← Slice.index_usize set p; let c ← 1#u64 <<< b; f a c) ⦃ Q ⦄ := by
    have := k.i.2; have := (S ⟨p.val, hp⟩).2
    step with one_shl s.party (by omega) as ⟨a, ea⟩
    step with sget set p (by omega) as ⟨b, eb⟩
    have vb : b.val = S ⟨p.val, hp⟩ := eb ▸ at' ⟨p.val, hp⟩
    step with one_shl b (by omega) as ⟨c, ec⟩
    exact q _ _ (by rw [UScalar.val_or, ea, ec, vb, pi, ← hj, ← word_single, ← word_single, word_or]; rfl)
  have two : key.Store.seeds_of_loop1 ⟨0#usize, s.group.val.d.row.t⟩ s.party set s.group.val.sid (alloc.vec.Vec.with_capacity _ s.group.val.d.row.t) ⦃ P =>
      P.val.length = Γ.row.T ∧ ∀ p : Place Γ, Rooted k P.val[p.val]! (word {S j, S p}) [] ⦄ := by
    unfold key.Store.seeds_of_loop1
    refine index_loop _ (fun m (P : Xofs) => P.val.length = m ∧ ∀ p : Place Γ, p.val < m → Rooted k P.val[p.val]! (word {S j, S p}) []) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
    · rintro p it it' P hp e ⟨q1, q2⟩
      simp only [key.Store.seeds_of_loop1.body, e, bind_tc_ok, lift, uncurry_apply_pair]
      refine pair p (eT ▸ hp) _ _ fun a c ew => ?_
      generalize a ||| c = w at ew
      step with Rp.root_head s.group.val.sid w as ⟨y, hy⟩
      step as ⟨P', eP⟩
      refine ⟨_, rfl, by simp [eP, q1], fun q lt => ?_⟩
      rw [eP]
      by_cases c : q.val = p.val
      · obtain rfl : q = ⟨p.val, eT ▸ hp⟩ := Fin.ext c
        rw [getElem!_pos _ _ (by simp [q1]), List.getElem_append_right (by omega)]
        simpa [Rooted, q1, sid', ew] using hy
      · rw [getElem!_pos (P.val ++ _) q.val (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos P.val q.val (by omega)]
        exact q2 q (by omega)
    · rintro it it' P e ⟨q1, q2⟩
      simp only [key.Store.seeds_of_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q1.trans eT, fun p => q2 p (by rw [eT]; exact p.2)⟩
  step with two as ⟨P, lP, hP⟩
  have three := mix_loop k S.toEmbedding j h set hs hj me hm l nd mem s.held s.seeds hh hb hl ix li (fun a ha => (hX a ha).1) X P lX (fun a ha => (hX a ha).2) lP hP
  refine spec_bind three ?_
  rintro ⟨X, P⟩ ⟨⟨lX, hX⟩, lP, hP⟩
  simp only [uncurry_apply_pair] at lX hX lP hP ⊢
  have four : key.Store.seeds_of_loop3 ⟨0#usize, sets.len⟩ set s.group.val.kid sets X (alloc.vec.Vec.with_capacity _ X.len) ⦃ v => v.val.map (bytes ·.val) = l.map fun U => k.sigma (G U) ⦄ := by
    unfold key.Store.seeds_of_loop3
    refine index_loop _ (fun m (v : alloc.vec.Vec (Std.Array U8 32#usize)) => v.val.map (bytes ·.val) = (l.take m).map fun U => k.sigma (G U)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro a it it' v ha e q
      have ha' : a.val < l.length := ll ▸ ha
      have lv : v.val.length = a.val := by simpa [ha'.le] using congrArg List.length q
      simp only [key.Store.seeds_of_loop3.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with uget sets a ha as ⟨u, eu⟩
      step with Sd.group_spec S.toEmbedding (by omega) (by omega) set hs l[a.val] u (eu ▸ gs _ ha') as ⟨w, ew⟩
      step with uget X a (by omega) as ⟨y, ey⟩
      rw [← bind_assoc_eq]
      refine spec_bind (seed_of_spec k _ kid.symm w (by rw [ew, ← hj, Sd.testBit_word]; exact mem_map_of_mem _ (mem_compl.2 ((mem _).1 (List.getElem_mem ha')))) y
        (by rw [ew, ey]; exact hX _ ha')) fun r hr => ?_
      step as ⟨v', ev⟩
      exact ⟨_, rfl, by rw [ev, List.take_succ_eq_append_getElem ha', List.map_append, List.map_append, q, List.map_singleton, hr, ew]; rfl⟩
    · intro it it' v e q
      simp only [key.Store.seeds_of_loop3.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at q⟩
  step with four as ⟨v, hv⟩
  have five : key.Store.seeds_of_loop4 ⟨0#usize, s.group.val.d.row.t⟩ s.party set s.group.val.kid P ⟨alloc.vec.Vec.with_capacity _ s.group.val.d.row.t⟩ ⦃ v =>
      v.val.val.map (bytes ·.val) = List.ofFn fun p => k.sigma (word {S j, S p}) ⦄ := by
    unfold key.Store.seeds_of_loop4
    refine index_loop _ (fun m (v : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) => v.val.val.map (bytes ·.val) =
      (List.ofFn fun p => k.sigma (word {S j, S p})).take m) _ _ _ _ (by simp) rfl ?_ ?_
    · intro p it it' v hp e q
      have hp' : p.val < Γ.row.T := eT ▸ hp
      have lv : v.val.val.length = p.val := by simpa [hp'.le] using congrArg List.length q
      simp only [key.Store.seeds_of_loop4.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      refine pair p hp' _ _ fun a c ew => ?_
      generalize a ||| c = w at ew
      step with uget P p (by omega) as ⟨y, ey⟩
      rw [← bind_assoc_eq]
      refine spec_bind (seed_of_spec k _ kid.symm w (by rw [ew, ← hj, Sd.testBit_word]; exact mem_insert_self ..) y (by rw [ew, ey]; exact hP ⟨_, hp'⟩)) fun r hr => ?_
      step as ⟨v', ev⟩
      exact ⟨_, rfl, by dsimp only; rw [ev, List.take_succ_eq_append_getElem (by simpa using hp'), List.map_append, q, List.map_singleton, hr, ew, List.getElem_ofFn]⟩
    · intro it it' v e q
      simp only [key.Store.seeds_of_loop4.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [eT])] at q⟩
  step with five as ⟨w, hw'⟩
  step with Sd.new_spec (laws hw) hπ S.toEmbedding set _ me v (by omega) hs ef as ⟨o, o1, o2⟩
  have sz : ∀ r ∈ Coin.rows.take 10, SizesOfRow r.T r.f := by unfold SizesOfRow; decide +kernel
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 (o1 (sz _ h.2) (by omega) (by
    rw [show v.length = l.length by simpa using congrArg List.length hv, ← (Seeds.hiddenCount _ _ j).1, ← List.toFinset_card_of_nodup nd]
    exact congrArg _ (Finset.ext fun U => by simp [mem])))
  obtain ⟨a1, a2, a3, j', σ, b1, b2, b3, b4, b5, l', c1, c2, c3, c4, -, c6⟩ := o2 a rfl
  obtain rfl : j' = j := Fin.ext (by rw [← b3, a2, hm])
  obtain rfl : l' = l := by
    refine (List.map_injective_iff (f := fun U : Sets Γ.row.T Γ.row.f => word U.1)).2 (fun _ _ e => Subtype.ext (Sd.word_inj e)) ?_
    refine List.Perm.eq_of_pairwise' (r := (· < ·)) (c3 ▸ a3) (hl' ▸ pw) (((List.perm_ext_iff_of_nodup c1 nd).2 fun U => (c2 U).trans (mem U).symm).map _)
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, _, rfl, ⟨b1, b2, b3, b4, b5, l', c1, c2, c3, c4, a1 ▸ hv, c6⟩, hw'⟩

end Sto

end Refine.Pingo
