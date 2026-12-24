import Refine.Glaze.Proof.Draw
import Refine.Glaze.Proof.Start.Base
import Rust.Std.SpecFuns
/-! # The tests of key and coins -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Start
namespace Start
theorem nats_inj {a b : List Usize} : nats a = nats b ↔ a = b :=
  (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff
theorem vec_ne (a b : Vec Usize) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqUsize a b = ok (decide (nats a.val ≠ nats b.val)) := by
  have key : ∀ u v : List Usize, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqUsize.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · rw [key _ _ ‹_›]; simp [nats_inj]
  · have : nats a.val ≠ nats b.val := fun h => ‹¬ _› (by simpa using congrArg List.length h)
    simp [this]
theorem array_inj {N : Usize} {a b : Std.Array U8 N} : bytes a.val = bytes b.val ↔ a = b :=
  ⟨fun h => Aeneas.Std.Array.ext _ _ (bytes_inj.1 h), fun h => h ▸ rfl⟩
theorem pair_eq (x y : I64 × I64) : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64 core.cmp.PartialEqI64 x y =
    ok (decide ((x.1.val, x.2.val) = (y.1.val, y.2.val))) := by
  by_cases h : x.1.val = y.1.val <;> simp [Pair.Insts.CoreCmpPartialEqPair.eq, h, IScalar.eq_equiv]
theorem pair_ne (x y : I64 × I64) : Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqI64 core.cmp.PartialEqI64 x y =
    ok (!decide ((x.1.val, x.2.val) = (y.1.val, y.2.val))) := by
  by_cases h : x.1.val = y.1.val <;> simp [Pair.Insts.CoreCmpPartialEqPair.ne, h, IScalar.eq_equiv]
theorem pairs_eq (a b : Std.Array (I64 × I64) 2#usize) : core.array.equality.PartialEqArray.eq
    (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqI64 core.cmp.PartialEqI64) a b = ok (decide (pairs a.val = pairs b.val)) := by
  obtain ⟨x, y, ea⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  obtain ⟨z, w, eb⟩ := List.length_eq_two.1 (show b.val.length = 2 by simp)
  simp only [core.array.equality.PartialEqArray.eq, ea, eb, pairs]
  by_cases h1 : x.1.val = z.1.val <;> by_cases h2 : x.2.val = z.2.val <;> by_cases h3 : y.1.val = w.1.val <;>
    by_cases h4 : y.2.val = w.2.val <;> simp [pair_ne, h1, h2, h3, h4, pure]

theorem variances_spec (g : session.Group) (hg : (setting g).Ok g) :
    key.draw_variances g.derived ⦃ a => pairs a.val = (setting g).variances ⦄ := by
  have h1 := hg.variances (g.derived.var1.1.val, g.derived.var1.2.val) (by simp [pairs])
  have h2 := hg.variances (g.derived.var2.1.val, g.derived.var2.2.val) (by simp [pairs])
  simp only [abs_lt] at h1 h2
  unfold key.draw_variances
  simp only [setting]
  generalize g.derived.var1 = u at *
  generalize g.derived.var2 = v at *
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  dsimp only at h1 h2
  step as ⟨r, er⟩
  have er' : r.val = 256 := by simpa using er
  step as ⟨a, ea⟩
  rw [er'] at ea
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  rw [er'] at ec
  step as ⟨d, ed⟩
  simp [pairs, eb, ed, ea, ec]

theorem three_spec (g : session.Group) (hg : (setting g).Ok g) : key.three_variances g.derived ⦃ a =>
    pairs a.val = [(setting g).variances[0]!, (setting g).wide, (setting g).variances[1]!] ⦄ := by
  have h0 := hg.variances (g.derived.var0.1.val, g.derived.var0.2.val) (by simp [pairs])
  simp only [abs_lt] at h0
  unfold key.three_variances
  step with variances_spec g hg as ⟨two, e⟩
  obtain ⟨x, y, ea⟩ := List.length_eq_two.1 (show two.val.length = 2 by simp)
  rw [← e, ea]
  simp only [setting]
  generalize g.derived.var0 = u at *
  obtain ⟨u1, u2⟩ := u
  dsimp only at h0
  step as ⟨p, ep⟩
  step as ⟨r, er⟩
  have er' : r.val = 256 := by simpa using er
  step as ⟨a, e1⟩
  rw [er'] at e1
  step as ⟨b, e2⟩
  step as ⟨p1, ep1⟩
  simp [pairs, ep, ep1, ea, e2, e1]

theorem mask_spec (set : Slice Usize) : list.mask set ⦃ m => m.val = setMask (nats set.val) ⦄ := by
  unfold list.mask list.mask_loop
  refine index_loop _ (fun k (m : U32) => m.val = setMask ((nats set.val).take k)) _ _ _ _ (Nat.zero_le _) rfl ?_ ?_
  · intro i it it' m hi e hm
    have hi : i.val < set.val.length := by simpa using hi
    simp only [list.mask_loop.body, e, lift, bind_tc_ok]
    step as ⟨x, ex⟩
    have ej : (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := UScalar.cast_val_eq _ _
    have nx : setMask ((nats set.val).take (i.val + 1)) =
        if x.val % 2 ^ 32 < 32 then m.val ||| 2 ^ (x.val % 2 ^ 32) else m.val := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), setMask, List.foldl_append, ← setMask, ← hm, ex]
      simp [nats]
    split
    · rename_i c
      have c' : x.val % 2 ^ 32 < 32 := ej ▸ c
      step as ⟨y, ey⟩
      refine ⟨_, rfl, ?_⟩
      rw [nx, if_pos c', UScalar.val_or, ey, ej, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (by norm_num : 1 < 2) c'
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg (ej ▸ c)]⟩
  · intro it it' m e hm
    simp only [list.mask_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le] using hm⟩
theorem mem_nats {ty} {l : List (UScalar ty)} {x : UScalar ty} : x.val ∈ nats l ↔ x ∈ l :=
  List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq
theorem serves_spec (l : list.List) (row : params.Row) (set : Slice Usize) : list.List.serves l row set ⦃ b => b = true ↔
    row.number.val ∈ nats l.rows.val ∧ set.val.length = row.signers.val ∧
      (nats l.sets.val = [] ∨ setMask (nats set.val) ∈ nats l.sets.val) ⦄ := by
  have c8 (s : Slice U8) (x) : core.slice.Slice.contains core.cmp.PartialEqU8 s x = ok (decide (x ∈ s.val)) := by
    convert contains_eq core.cmp.PartialEqU8 (fun x y => by simp [core.cmp.impls.PartialEqU8.eq]) s x
  have c32 (s : Slice U32) (x) : core.slice.Slice.contains core.cmp.PartialEqU32 s x = ok (decide (x ∈ s.val)) := by
    convert contains_eq core.cmp.PartialEqU32 (fun x y => by simp [core.cmp.impls.PartialEqU32.eq]) s x
  obtain ⟨m, em, hm⟩ := spec_imp_exists (mask_spec set)
  unfold list.List.serves
  rw [← hm, mem_nats, mem_nats, show nats l.sets.val = [] ↔ l.sets.val = [] from List.map_eq_nil_iff]
  have e3 : set.len = row.signers ↔ set.val.length = row.signers.val := by rw [UScalar.eq_equiv]; simp
  simp only [alloc.vec.Vec.is_empty, em, c8, c32, bind_tc_ok, deref_val, e3]
  by_cases h1 : l.sets.val = [] <;> by_cases h2 : row.number ∈ l.rows.val <;> by_cases h3 : set.val.length = row.signers.val <;>
    simp [h1, h2, h3]
theorem listed_spec (g : session.Group) (K : session.Key) :
    session.listed K.list g.row K.set.deref ⦃ b => b = true ↔ (keyOf K).Serves (setting g) ⦄ := by
  unfold session.listed Key.Serves
  simp only [keyOf, setting]
  cases K.list with
  | none => simp [UScalar.eq_equiv]
  | some l => exact spec_mono (serves_spec l g.row _) fun b hb => by simpa using hb

theorem both {c P Q : Prop} [Decidable c] {x : Result Bool} (h : c ↔ P) (hx : x ⦃ b => b = true ↔ Q ⦄) :
    (if c then x else ok false) ⦃ b => b = true ↔ P ∧ Q ⦄ := by
  split
  · exact spec_mono hx fun b hb => hb.trans (and_iff_right (h.1 ‹_›)).symm
  · exact (spec_ok _).2 ⟨nofun, fun z => absurd (h.2 z.1) ‹_›⟩
theorem key_fits_spec [Ext] {g K O ρ} (S : Premises g K O ρ) (s : session.Signer) (hg : s.group = ⟨g⟩) (hK : s.key = K) :
    s.key_fits ⦃ b => b = true ↔ (keyOf K).Fits O (setting g) ⦄ := by
  have hkl := setting_kl g
  have := usize_big
  unfold session.Signer.key_fits
  simp only [hg, hK, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨l, el⟩
  step as ⟨k, ek⟩
  have el' : l.val = (setting g).l := el
  have ek' : k.val = (setting g).k := ek
  have : l.val + k.val ≤ 15 := by omega
  step as ⟨n, en⟩
  step with group_digest_spec g (by simpa [setting] using S.group.lengths.1) as ⟨a, ea⟩
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (variances_spec g S.group)
  obtain ⟨w, ew, hw⟩ := spec_imp_exists (three_spec g S.group)
  obtain ⟨x, y, z, e3⟩ := List.length_eq_three.1 (show w.val.length = 3 by simp)
  have ey : Array.index_usize w 1#usize = ok y := by
    obtain ⟨_, e, h⟩ := spec_imp_exists (Array.index_usize_spec w 1#usize (by simp))
    rw [e, h]; simp [e3]
  have hy : (y.1.val, y.2.val) = (setting g).wide := by rw [e3] at hw; exact (List.cons.inj (List.cons.inj hw).2).1
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (listed_spec g K)
  obtain ⟨l', el2, hl2⟩ := spec_imp_exists (format_l_spec g.row.format)
  have hl3 : l'.val = (setting g).l := hl2
  have hq : ((q : ℕ) : ℤ) = params.Q.val := by rw [Q_val]; rfl
  simp only [array_eq, ev, ew, ey, eb, el2, pairs_eq, pair_eq, bind_tc_ok, params.Row.centred]
  refine spec_mono (both (P := (keyOf K).group = digest O.H "glaze/pool-group" [(setting g).pk]) ?_ (both hb
    (both (P := (keyOf K).row = (setting g).number) (UScalar.eq_equiv _ _) (both (P := (setting g).tag.isSome = (setting g).centred) ?_
    (both (P := (keyOf K).wide = (setting g).wide) ?_ (both (P := (keyOf K).variances = (setting g).variances) ?_
    (both (P := (keyOf K).bound = ((setting g).m0, (setting g).b)) decide_eq_true_iff (both (P := (keyOf K).l = (setting g).l) ?_
    (both (P := (keyOf K).polys = (setting g).l + (setting g).k) ?_ (both (P := (keyOf K).share.length = (setting g).l + (setting g).k) ?_
    (both (P := (keyOf K).pairs.length = (setting g).n) ?_ (both (P := (keyOf K).scale = (keyOf K).restScale) ?_
    (both (P := 0 < (keyOf K).scale) (Q := (keyOf K).scale < q) ?_ ?_)))))))))))))
    fun r hr => by rw [hr, Key.Fits]; tauto
  · rw [S.computes.H, ← ea, decide_eq_true_iff]; exact array_inj.symm
  · simp only [setting, Option.isSome_map, core.option.Option.is_some]
    have : (g.row.dev0 != 0#i64) = decide (g.row.dev0.val ≠ 0) := by
      by_cases h : g.row.dev0.val = 0 <;> simp [h, IScalar.eq_equiv]
    rw [this]
  · rw [← hy, decide_eq_true_iff]; rfl
  · rw [← hv, decide_eq_true_iff]; rfl
  · rw [← hl3]; exact UScalar.eq_equiv _ _
  · rw [← el', ← ek', ← en, UScalar.eq_equiv]; rfl
  · rw [← el', ← ek', ← en, UScalar.eq_equiv]; simp [keyOf]
  · rw [UScalar.eq_equiv]; simp [keyOf, setting, strs]
  · exact IScalar.eq_equiv _ _
  · simp [keyOf, IScalar.lt_equiv]
  · rw [hq]; simp [keyOf, IScalar.lt_equiv]

theorem far_spec (g : session.Group) (hg : (setting g).Ok g) :
    comb.far g.derived.level g.derived.window ⦃ r => r.val = (setting g).far ⦄ := by
  have h := hg.window
  simp only [setting] at h
  unfold comb.far
  step as ⟨a, ea⟩
  have ea' : a.val = g.derived.window.val / 2 := by rw [ea]; exact Int.tdiv_eq_ediv_of_nonneg h.2.2.1
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  have ec' : (c.val : ℤ) = b.val := by
    rw [ec, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  step as ⟨p, ep⟩
  have := P_eq
  step as ⟨d, ed⟩
  step as ⟨e, ee⟩
  step as ⟨p', ep'⟩
  step as ⟨r, er⟩
  simp only [Setting.far, setting]
  rw [er, ee, ed, ep, ep', ← ea', ← eb, ← ec', Int.toNat_natCast]

theorem coins_fit_spec (g : session.Group) (hgo : (setting g).Ok g) (K) (s : session.Signer) (hg : s.group = ⟨g⟩) (hK : s.key = K)
    (id) (n : Usize) : s.coins_fit id n ⦃ r => outcome (fun _ => ()) r = do
      let held ← orElse (signerOf s).coins .coordinator
      need (held.party = (keyOf K).id ∧ held.group = (keyOf K).group ∧ held.chain = (setting g).chain ∧ held.far = (setting g).far ∧
        held.tag = (setting g).tag) .key
      need (held.pool = bytes id.val ∧ held.set = (keyOf K).set ∧ held.shares.length = n.val ∧ n.val ≠ 0 ∧
        (signerOf s).last ≠ some (bytes id.val)) .coordinator ⦄ := by
  unfold session.Signer.coins_fit
  simp only [signerOf]
  cases s.coins with
  | none => exact (spec_ok _).2 rfl
  | some held =>
    obtain ⟨far, ef, hf⟩ := spec_imp_exists (far_spec g hgo)
    obtain ⟨b3, e3, h3⟩ := spec_imp_exists (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec
      (Array.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8) (fun x y => by simpa using array_eq x y) s.last_pool (some id))
    have hl : (s.last_pool.map fun a => bytes a.val) = some (bytes id.val) ↔ s.last_pool = some id := by
      cases s.last_pool <;> simp [← array_inj]
    obtain ⟨b4, e4, h4⟩ := spec_imp_exists (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec
      (Array.Insts.CoreCmpPartialEqArray 65#usize core.cmp.PartialEqU8) (fun x y => by simpa using array_eq x y) held.«name» g.«name»)
    have e5 := ne_of_eq (core.option.Option.Insts.CoreCmpPartialEqOption
      (Array.Insts.CoreCmpPartialEqArray 65#usize core.cmp.PartialEqU8)) e4
    have hn : (held.«name».map fun a => bytes a.val) = (setting g).tag ↔ b4 = true := by
      rw [h4]; simp only [setting]; cases held.«name» <;> cases g.«name» <;> simp [← array_inj]
    clear h4 e4
    simp only [hg, hK, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, e5, hn, ef, e3, h3, array_ne, vec_ne, Option.map_some, orElse,
      Option.elim_some, ok_bind, coinsOf, keyOf, hn, ← hf, array_inj, need, ne_eq, hl, List.length_map]
    simp only [setting, bne_iff_ne, ne_eq, UScalar.eq_equiv, vec_len_val, decide_eq_true_eq]
    clear hn e5 e3 ef hl
    by_cases c1 : held.party.val = K.id.val <;> by_cases c2 : held.group = K.group <;> by_cases c3 : held.chain.val = g.row.chain.val <;>
      by_cases c4 : held.far.val = far.val <;> cases b4 <;>
      simp only [c1, c2, c3, c4, not_true, not_false_eq_true, if_true, if_false, true_and, false_and, and_false, and_true, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, spec_ok] <;> first | rfl | skip
    split_ifs <;> simp_all [outcome, abort]
end Start

end Refine.Glaze
