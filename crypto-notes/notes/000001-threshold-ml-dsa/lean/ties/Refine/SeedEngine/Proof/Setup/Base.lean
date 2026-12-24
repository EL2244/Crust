import Refine.SeedEngine.Proof.Setup.Family
import Refine.SeedEngine.Proof.Keys
/-! # The set-up: the small calls -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {s : setup.Setup} {h : Holder} {k : keys.Keys} {g : Stock} {u : Entry}

/-- The shape of stored keys, with no word on a seal. -/
structure Shape (on : Option family.Family) (k : keys.Keys) : Prop where
  kin : ∀ F ∈ on, Kin.Ok F
  serves : Kin.Serves k.terms on
  me : k.me.val < k.terms.n.val
  pairs : k.pairs.val.length = k.terms.n.val
  own : (keyList k.pairs)[k.me.val]! = List.replicate 32 0
  sets : nats k.sets.val = (Kin.setsOn k.terms on).filter (!·.testBit k.me.val)
  seeds : k.seeds.val.length = k.sets.val.length
  crews : nats k.crews.val = (Kin.crewsOn k.terms on).filter (·.testBit k.me.val)
  covers : k.covers.val.length = k.crews.val.length
  tag : bytes k.tag.digest.val = Kin.familyOf on ∧ k.tag.cheaters = on.elim k.terms.f (·.f) ∧
    k.tag.signers.val = on.elim 0 (·.signers.val) ∧ nats k.tag.signed.val = on.elim [] fun F =>
      (((nats F.sets.val).zip (nats F.signed.val)).filter (!·.1.testBit k.me.val)).map (·.2)
  named : NameFits k
theorem Shape.valid {on} (F : Shape on k) : Valid k.terms := F.serves.valid
theorem _root_.Refine.SeedEngine.Carries.fit (H : Carries k g) : Shape g.terms.on k :=
  have F := H.bare
  ⟨F.kin, F.serves, F.me, F.pairs, F.own, F.sets, F.seeds, F.crews, F.covers, F.tag, F.named⟩
theorem _root_.Refine.SeedEngine.Stocked.fit (H : Stocked k g) : FitBy g.terms.on k :=
  have F := H.toCarries.fit
  ⟨F.kin, F.serves, F.me, F.pairs, F.own, F.sets, F.seeds, F.crews, F.covers, F.tag, F.named, H.plain⟩
theorem _root_.Refine.SeedEngine.Carries.good (H : Carries k g) : g.terms.Good := ⟨H.fit.kin, by rw [Ground.Serves, ← H.terms]; exact H.fit.serves⟩
theorem _root_.Refine.SeedEngine.Carries.n (H : Carries k g) : k.terms.n.val = g.n := by rw [H.terms]
theorem _root_.Refine.SeedEngine.Carries.me_lt (H : Carries k g) : g.me < g.n := by rw [← H.me, ← H.n]; exact H.fit.me
theorem _root_.Refine.SeedEngine.Carries.n_le (H : Carries k g) : 3 ≤ g.n ∧ g.n ≤ 31 := by have := H.good.valid; unfold Valid at this; unfold Stock.n; omega
/-- The relations read pair keys and secrets below n and the keys that are held, and nothing else. -/
theorem _root_.Refine.SeedEngine.Carries.congr (H : Carries k g) {pair : ℕ → Bytes} {key : Entry → Bytes} (hp : ∀ l < g.n, g.pair l = pair l)
    (hk : ∀ u ∈ heldBy g.terms g.me, g.key u = key u) : Carries k { g with pair := pair, key := key } :=
  ⟨H.bare, H.terms, H.me, H.sid, H.pairs.trans (List.map_congr_left fun l hl => hp l (List.mem_range.1 hl)),
    H.keys.trans (List.map_congr_left hk), H.run, H.marks⟩
theorem _root_.Refine.SeedEngine.Is.congr (H : Is s h) {pair held : ℕ → Bytes} {key : Entry → Bytes} (hp : ∀ l < h.n, h.pair l = pair l)
    (hk : ∀ u ∈ heldBy h.terms h.me, h.key u = key u) (hh : ∀ l < h.n, h.held l = held l) :
    Is s { h with pair := pair, key := key, held := held } :=
  ⟨H.keys.congr hp hk, H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt,
    H.held.trans (List.map_congr_left fun l hl => hh l (List.mem_range.1 hl)), H.without, H.sealing⟩
/-- The digests that a sealed run keeps, with f at some places. -/
def keptAt (h : Holder) (p : ℕ → Prop) (f : ℕ → Bytes) : Option Sealing :=
  h.sealing.map fun z => { z with kept := fun l => if p l then f l else z.kept l }
theorem keptAt_none (h : Holder) {p : ℕ → Prop} (f : ℕ → Bytes) (e : ∀ l, ¬ p l) : keptAt h p f = h.sealing := by
  unfold keptAt
  cases h.sealing <;> simp [e]
/-- The relation reads marks and digests below n alone. -/
theorem _root_.Refine.SeedEngine.Is.resealed (H : Is s h) {mark : ℕ → Bytes} {o : Option Sealing} (hm : ∀ l < h.n, h.mark l = mark l)
    (ho : h.sealing = none ∧ o = none ∨ ∃ z ∈ h.sealing, ∃ f, o = some { z with kept := f } ∧ ∀ l < h.n, z.kept l = f l) :
    Is s { h with mark := mark, sealing := o } := by
  have K := H.keys
  refine ⟨⟨K.bare, K.terms, K.me, K.sid, K.pairs, K.keys, K.run, K.marks.1, fun l hl => (K.marks.2 l hl).trans (hm l hl)⟩,
    H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt, H.held, H.without, ?_⟩
  rcases H.sealing with ⟨a, b, c⟩ | ⟨x, hx, z, hz, S⟩ <;> rcases ho with ⟨d, e⟩ | ⟨z', hz', f, e, ef⟩
  · exact .inl ⟨a, e, c⟩
  · rw [b] at hz'; cases hz'
  · rw [d] at hz; cases hz
  · obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
    exact .inr ⟨x, hx, _, e, S.on, S.lasting, S.build, S.number, S.names,
      S.kept.trans (List.map_congr_left fun l hl => ef l (List.mem_range.1 hl)), (ef _ K.me_lt).symm.trans S.own, S.blank⟩
theorem _root_.Refine.SeedEngine.Is.rekept {g : Holder} {p p' : ℕ → Prop} {f f' : ℕ → Bytes} (H : Is s h) (e : h.sealing = keptAt g p f)
    (c : ∀ l < h.n, (p l ↔ p' l) ∧ (p l → f l = f' l)) : Is s { h with sealing := keptAt g p' f' } := by
  refine H.resealed (fun _ _ => rfl) ?_
  rw [e, keptAt, keptAt]
  cases g.sealing with
  | none => exact .inl ⟨rfl, rfl⟩
  | some z =>
    refine .inr ⟨_, rfl, _, rfl, fun l hl => ?_⟩
    by_cases d : p l
    · simp only [if_pos d, if_pos ((c l hl).1.1 d), (c l hl).2 d]
    · simp only [if_neg d, if_neg (mt (c l hl).1.2 d)]
theorem keeps_eq (h : Holder) (f : ℕ → Bytes) : h.keeps f = keptAt h (· ≠ h.me) f := by
  refine congrArg (Option.map · h.sealing) (funext fun z => congrArg (Sealing.mk _ _ _ _) (funext fun l => ?_))
  by_cases c : l = h.me <;> simp [c]
theorem _root_.Refine.SeedEngine.Carries.key_length (H : Carries k g) (hu : u ∈ heldBy g.terms g.me) : (g.key u).length = 32 := by
  have : g.key u ∈ keyList k.seeds ++ keyList k.covers := H.keys ▸ List.mem_map_of_mem hu
  simp only [keyList, ← List.map_append, List.mem_map] at this
  obtain ⟨a, -, e⟩ := this
  simp [← e]
theorem _root_.Refine.SeedEngine.Carries.held (H : Carries k g) : heldBy g.terms g.me =
    (nats k.sets.val).map (⟨false, ·⟩) ++ (nats k.crews.val).map fun B => ⟨true, 2 ^ g.n - 1 - B⟩ := by
  rw [heldBy_eq H.me_lt, H.fit.sets, H.fit.crews, H.terms, H.me]
theorem _root_.Refine.SeedEngine.Carries.count (H : Carries k g) : k.sets.val.length + k.crews.val.length = (heldBy g.terms g.me).length := by
  simp [H.held]
theorem _root_.Refine.SeedEngine.Carries.cover (H : Carries k g) {i : ℕ} (hu : (heldBy g.terms g.me)[i]? = some u) : i < k.sets.val.length ↔ u.cover = false := by
  rw [H.held, List.getElem?_append] at hu
  split at hu <;> rename_i c <;> simp only [List.length_map, nats_length] at c <;>
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hu <;> obtain ⟨a, -, rfl⟩ := hu <;> simp [c]
theorem _root_.Refine.SeedEngine.Is.held_length (H : Is s h) : s.held.val.val.length = h.n := by
  simpa [keyList] using congrArg List.length H.held
theorem _root_.Refine.SeedEngine.Is.held_at (H : Is s h) {l : ℕ} (hl : l < s.held.val.val.length) : bytes (s.held.val.val[l]).val = h.held l := by
  have := congrArg (·[l]?) H.held
  simpa [keyList, hl, H.held_length ▸ hl] using this
/-- A write of one item of a list of keys or digests. -/
theorem list_set {N : Usize} {v : alloc.vec.Vec (Array U8 N)} {n : ℕ} {f : ℕ → Bytes} (e : v.val.map (bytes ·.val) = (List.range n).map f)
    (l : Usize) (a : Array U8 N) : (v.set l a).val.map (bytes ·.val) = (List.range n).map (Function.update f l.val (bytes a.val)) := by
  have : (v.set l a).val.map (bytes ·.val) = (v.val.map (bytes ·.val)).set l.val (bytes a.val) := by simp [List.map_set]
  rw [this, e]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_set, Function.update_apply, eq_comm]
theorem keyList_set {v : alloc.vec.Vec (Array U8 32#usize)} {n : ℕ} {f : ℕ → Bytes} (e : keyList v = (List.range n).map f)
    (l : Usize) (a : Array U8 32#usize) : keyList (v.set l a) = (List.range n).map (Function.update f l.val (bytes a.val)) := list_set e l a
theorem set_map {α β : Type} {l : List α} (nd : l.Nodup) (f : α → β) {i : ℕ} {u : α} (hu : l[i]? = some u) (y : β) :
    (l.map f).set i y = l.map (Function.update f u y) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp [List.getElem_set, Function.update_apply, nd.getElem_inj_iff, eq_comm]

theorem label_salt : Label "seed-engine/setup-salt" := by unfold Label; decide
theorem label_name : Label "seed-engine/setup-name" := by unfold Label; decide
theorem label_coins : Label "seed-engine/setup-coins" := by unfold Label; decide
theorem label_pair : Label "seed-engine/setup-pair" := by unfold Label; decide
theorem label_key : Label "seed-engine/setup-key" := by unfold Label; decide
theorem label_coverKey : Label "seed-engine/cover-key" := by unfold Label; decide
theorem label_send : Label "seed-engine/setup-send" := by unfold Label; decide
theorem label_seed : Label "seed-engine/setup-seed" := by unfold Label; decide
theorem label_coverSeed : Label "seed-engine/cover-seed" := by unfold Label; decide
theorem label_echo : Label "seed-engine/setup-echo" := by unfold Label; decide
/-- A number as one byte. -/
theorem byte_cast (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq]
  simp [le, Fin.ofNat]
/-- The test of a bit. -/
theorem bit_test {x y z : U32} {j : ℕ} (h1 : y.val = x.val >>> j) (h2 : z.val = (y &&& 1#u32).val) :
    z.val = (x.val.testBit j).toNat := by
  rw [h2, UScalar.val_and, h1, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _
/-- An array that a stream has filled. -/
theorem filled {N : Usize} (a : Array U8 N) (y : Slice U8) (e : y.val.length = N.val) : (a.from_slice y).val = y.val := by
  simp only [Array.from_slice]
  rw [dif_pos e]
  simp
theorem each_zero : ∀ l : List U8, zeroize.each (zeroize.Zeroize.Blanket.zeroize seed_engine.U8.Insts.ZeroizeDefaultIsZeroes) l =
    ok ⟨List.replicate l.length 0#u8, by simp⟩
  | [] => rfl
  | x :: l => by
    rw [zeroize.each, each_zero l]
    simp [zeroize.Zeroize.Blanket.zeroize, List.replicate_succ]
    rfl
theorem wipe64 (z : zeroize.Zeroizing (Array U8 64#usize)) : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    (seed_engine.Array.Insts.ZeroizeZeroize 64#usize (seed_engine.zeroize.Zeroize.Blanket seed_engine.U8.Insts.ZeroizeDefaultIsZeroes)) z
    ⦃ r => bytes r.val.val = zeros 64 ⦄ := by
  simp [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, Array.Insts.ZeroizeZeroize.zeroize, each_zero, bytes, zeros]
  rfl

theorem usize_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  unfold Words64 at W; simp [Usize.max, Usize.numBits, W]
theorem makers_spec (n : Usize) (U : U32) (hn : n.val ≤ 32) (ho : outside n.val U.val ≠ []) :
    setup.makers n U ⦃ a b => a.val = maker n.val U.val ∧ b.val = next n.val U.val ⦄ := by
  have L : setup.makers_loop ⟨0#usize, n⟩ U (Array.repeat 32#usize 0#usize) 0#usize 0#usize ⦃ a c σ =>
      (nats a.val).take c.val = outside n.val U.val ∧ c.val ≤ n.val ∧ σ.val = ((List.range n.val).filter U.val.testBit).sum ∧
      σ.val ≤ 32 * n.val ⦄ := by
    unfold setup.makers_loop
    refine index_loop _ (fun k (x : Array Usize 32#usize × Usize × Usize) => (nats x.1.val).take x.2.1.val = outside k U.val ∧
      x.2.1.val ≤ k ∧ x.2.2.val = ((List.range k).filter U.val.testBit).sum ∧ x.2.2.val ≤ 32 * k) _ _ _ _ (by simp)
      (by simp [outside]) ?_ ?_
    · rintro i it it' ⟨a, c, σ⟩ hi e ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      simp only [setup.makers_loop.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      have hb := bit_test hy hz
      split
      · rename_i c1
        have : U.val.testBit i.val = true := by cases hc : U.val.testBit i.val <;> simp_all
        step as ⟨σ', hσ⟩
        exact ⟨_, rfl, h1.trans (by simp [outside, List.range_succ, this]), by dsimp only; omega,
          by simp [List.range_succ, this, hσ, h3], by dsimp only; omega⟩
      · rename_i c1
        have : U.val.testBit i.val = false := by
          cases hc : U.val.testBit i.val
          · rfl
          · exact absurd (UScalar.eq_of_val_eq (by simp_all)) c1
        step as ⟨a', ha⟩
        step as ⟨c', hc⟩
        refine ⟨_, rfl, ?_, by dsimp only; omega, by simp [List.range_succ, this, h3], by dsimp only; omega⟩
        have hl : c.val < (nats a.val).length := by simp; omega
        have e1 : nats a'.val = (nats a.val).set c.val i.val := by simp [ha, nats, List.map_set]
        have e2 : outside (i.val + 1) U.val = outside i.val U.val ++ [i.val] := by simp [outside, List.range_succ, this]
        dsimp only
        rw [e2, ← h1, hc, e1, List.take_add_one, List.take_set_of_le le_rfl]
        simp [List.getElem?_set_self hl]
    · rintro it it' ⟨a, c, σ⟩ e h
      simp only [setup.makers_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  unfold setup.makers
  step with L as ⟨a, c, σ, h1, h2, h3, h4⟩
  have hc : (outside n.val U.val).length = c.val := by rw [← h1]; simp; omega
  have h0 := List.length_pos_iff.2 ho
  have get : ∀ i (hi : i < c.val), (outside n.val U.val)[i]! = (a.val[i]'(by simp; omega)).val := fun i hi => by
    rw [← h1, getElem!_pos (List.take _ _) _ (by simp; omega)]; simp [nats]
  step as ⟨i, hi⟩
  have := Nat.mod_lt σ.val (show 0 < c.val by omega)
  step as ⟨x, hx⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have := Nat.mod_lt i2.val (show 0 < c.val by omega)
  step as ⟨y, hy⟩
  rw [maker, next, ranked, ranked, hc, ← h3, Nat.add_zero, ← hi, ← hi2, ← hi3, get _ (by omega), get _ (by omega), hx, hy]
  exact ⟨rfl, rfl⟩
theorem count_spec (W : Words64) (H : Is s h) : setup.Setup.count s ⦃ r => r.val = (heldBy h.terms h.me).length ⦄ := by
  have := H.keys.count
  have := heldBy_length H.keys.good h.me
  have := usize_max W
  unfold setup.Setup.count
  step as ⟨r, hr⟩
  simp_all
/-- The holders outside B. -/
theorem outside_val {B x y z : U32} {n : ℕ} (hn : n ≤ 31) (hB : B.val < 2 ^ n) (h1 : x = ~~~B) (h2 : y.val = 2 ^ n - 1)
    (h3 : z.val = (x &&& y).val) : z.val = 2 ^ n - 1 - B.val := by
  have e : x.val = 2 ^ 32 - 1 - B.val := by rw [h1]; exact BitVec.toNat_not
  have hB' : B.val < 2 ^ 32 := B.hBounds
  rw [h3, UScalar.val_and, e, h2]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, testBit_outside hB, testBit_outside hB', Nat.testBit_two_pow_sub_one]
  by_cases c : i < n <;> simp [c]
  omega
theorem lacking_spec (H : Is s h) (i : Usize) (hu : (heldBy h.terms h.me)[i.val]? = some u) :
    setup.Setup.lacking s i ⦃ r => r.val = u.set ⦄ := by
  have hn := H.keys.n_le
  have en := H.keys.n
  have hl := (List.getElem?_eq_some_iff.1 hu).1
  rw [← H.keys.count] at hl
  rw [H.keys.held, List.getElem?_append] at hu
  unfold setup.Setup.lacking
  dsimp only
  split
  · rename_i c
    have c : i.val < s.keys.sets.val.length := by simpa using c
    step as ⟨r, hr⟩
    simp [c, nats] at hu
    simp [← hu, hr]
  · rename_i c
    have c : ¬ i.val < s.keys.sets.val.length := by simpa using c
    step as ⟨i1, hi1⟩
    have hi1 : i1.val = i.val - s.keys.sets.val.length := by simpa using hi1
    step as ⟨B, hB⟩
    have hm : B.val ∈ nats s.keys.crews.val := by rw [hB]; exact List.mem_map_of_mem (List.getElem_mem _)
    rw [H.keys.fit.crews] at hm
    have hlt := crews_lt (List.mem_of_mem_filter hm)
    have p : 2 ^ h.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hn.2
    have p0 := Nat.two_pow_pos h.n
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hy' : y.val = 2 ^ h.n := by
      rw [hy, en, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]; omega
    step as ⟨z, hz⟩
    have hi : i.val - s.keys.sets.val.length < s.keys.crews.val.length := by omega
    simp [c, nats, hi] at hu
    rw [en] at hlt
    rw [outside_val hn.2 hlt hx (by omega) rfl, ← hu, hB]
    simp [hi1]
theorem key_spec (H : Is s h) (i : Usize) (hu : (heldBy h.terms h.me)[i.val]? = some u) :
    setup.Setup.key s i ⦃ a back => bytes a.val = h.key u ∧ back a = s ∧
      ∀ a', Is (back a') { h with key := Function.update h.key u (bytes a'.val) } ⦄ := by
  have hl := (List.getElem?_eq_some_iff.1 hu).1
  rw [← H.keys.count] at hl
  have F := H.keys.fit
  have e1 := F.seeds
  have e2 := F.covers
  have get : (keyList s.keys.seeds ++ keyList s.keys.covers)[i.val]? = some (h.key u) := by rw [H.keys.keys]; simp [hu]
  have put := set_map (heldBy_nodup H.keys.good _) h.key hu
  rw [← H.keys.keys] at put
  unfold setup.Setup.key
  dsimp only
  split
  · rename_i c
    have c : i.val < s.keys.seeds.val.length := by simpa [e1] using c
    step as ⟨a, back, ha, hb⟩
    subst hb
    refine ⟨by simpa [keyList, List.getElem?_append, c, ha] using get, ?_, fun a' => ?_⟩
    · have : s.keys.seeds.set i a = s.keys.seeds := by rw [alloc.vec.Vec.eq_iff]; simp [ha]
      rw [this]
    · refine ⟨⟨⟨F.kin, F.serves, F.me, F.pairs, F.own, F.sets, by simpa using e1, F.crews, F.covers, F.tag, F.named, rfl⟩, H.keys.terms, H.keys.me, H.keys.sid,
        H.keys.pairs, ?_, H.keys.run, H.keys.marks⟩, H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt, H.held, H.without, H.sealing⟩
      rw [← put, List.set_append_left _ _ (by simpa [keyList] using c)]
      simp [keyList, List.map_set]
  · rename_i c
    have c : ¬ i.val < s.keys.seeds.val.length := by simpa [e1] using c
    step as ⟨i1, hi1⟩
    have hi1 : i1.val = i.val - s.keys.seeds.val.length := by simpa [e1] using hi1
    step as ⟨a, back, ha, hb⟩
    subst hb
    have hi : i.val - s.keys.seeds.val.length < s.keys.covers.val.length := by omega
    refine ⟨by simpa [keyList, List.getElem?_append, c, ha, hi1, hi] using get, ?_, fun a' => ?_⟩
    · have : s.keys.covers.set i1 a = s.keys.covers := by rw [alloc.vec.Vec.eq_iff]; simp [ha]
      rw [this]
    · refine ⟨⟨⟨F.kin, F.serves, F.me, F.pairs, F.own, F.sets, F.seeds, F.crews, by simpa using e2, F.tag, F.named, rfl⟩, H.keys.terms, H.keys.me, H.keys.sid,
        H.keys.pairs, ?_, H.keys.run, H.keys.marks⟩, H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt, H.held, H.without, H.sealing⟩
      rw [← put, List.set_append_right _ _ (by simpa [keyList] using c)]
      simp [keyList, List.map_set, hi1]
theorem tape_spec (H : Carries k g) (l : Usize) (hl : l.val < g.n) (ne : l.val ≠ g.me) {label : String} (L : Label label)
    (p : Slice (Slice U8)) : keys.Keys.stream k l (toStr label) p ⦃ r => Gives r (g.tape l.val label (joined p)) 0 ⦄ := by
  have := H.n_le
  have := H.me_lt
  have e : tape k l.val label (joined p) = g.tape l.val label (joined p) := by
    rw [tape, padTape, Stock.tape, H.pairs, H.sid, H.me, H.marks.2 _ hl]; simp [hl]
  rw [← e]
  exact stream_spec k l label p L (by rw [H.me]; omega) (by omega) (by rw [H.fit.pairs, H.n]; exact hl)
    (fun c => ne (by rw [c, H.me])) H.marks.1
theorem pads_spec (H : Is s h) (a b : Usize) {l : ℕ} (hl : l < h.n) (ne : l ≠ h.me)
    (e : a.val = h.me ∧ b.val = l ∨ a.val = l ∧ b.val = h.me) :
    setup.Setup.pads s a b ⦃ r => Gives r (h.tape l "seed-engine/setup-send" (le 1 a.val ++ le 1 b.val)) 0 ⦄ := by
  have := H.keys.n_le
  have := H.keys.me_lt
  have := H.keys.me
  unfold setup.Setup.pads
  have hab : a.val + b.val = h.me + l := by omega
  have : a.val + b.val ≤ Usize.max := by have := usize_big; omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e1 : i1.val = l := by omega
  simp only [lift, bind_tc_ok]
  refine spec_mono (tape_spec H.keys i1 (by omega) (by omega) label_send _) fun r hr => ?_
  simpa [e1, joined, parts, ← byte_cast, Array.make] using hr
theorem hidden_spec {f : Tape} {i : ℕ} (x : Slice U8) (st : mldsa.keccak.Stream) (hx : x.val.length = 32) (G : Gives st f i) :
    setup.hidden x st ⦃ a st' => bytes a.val = xorBytes (read f i 32) (bytes x.val) ∧ Gives st' f (i + 32) ⦄ := by
  unfold setup.hidden
  step as ⟨s0, back, h0, hb⟩
  have l0 : s0.val.length = 32 := by simp [h0]
  step with Refine.Mldsa.squeeze_spec st s0 G as ⟨st', y, h1, h2, h3⟩
  rw [l0] at h1 h2 h3
  have e : bytes (back y).val = read f i 32 := by rw [hb, filled _ _ h1, h2]
  generalize back y = out at e
  have L : setup.hidden_loop ⟨0#usize, 32#usize⟩ x out ⦃ r => ∀ j < 32, r.val[j]! = out.val[j]! ^^^ x.val[j]! ⦄ := by
    unfold setup.hidden_loop
    refine spec_mono (fill_loop _ (fun j v => v = out.val[j]! ^^^ x.val[j]!) _ _ out (by simp) (by simp) ?_ ?_) ?_
    · intro j it it' w _ hj e _ rest
      have hj : j.val < 32 := hj
      have hw := rest j.val (.inr le_rfl)
      simp only [setup.hidden_loop.body, e, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨p', hp'⟩
      step as ⟨z, hz⟩
      step as ⟨w', hw'⟩
      rw [hw', UScalar.eq_of_val_eq hz, ← hw, hp, hp', getElem!_pos w.val _ (by simpa using hj), getElem!_pos x.val _ (by omega)]
    · intro it it' w e
      simp [setup.hidden_loop.body, e]
    · intro r hr j hj
      exact hr.1 j (by simp) hj
  step with L as ⟨r, hr⟩
  refine ⟨?_, h3⟩
  rw [← e]
  refine List.ext_getElem (by simp [xorBytes, hx]) fun j j1 j2 => Fin.ext ?_
  have hj : j < 32 := by simpa using j1
  have := hr j hj
  rw [getElem!_pos r.val _ (by simpa using hj), getElem!_pos out.val _ (by simpa using hj), getElem!_pos x.val _ (by omega)] at this
  have lt : (out.val[j]'(by simpa using hj)).val ^^^ (x.val[j]'(by omega)).val < 256 :=
    Nat.xor_lt_two_pow (n := 8) (UScalar.hBounds _) (UScalar.hBounds _)
  simp [bytes, xorBytes, this, Nat.mod_eq_of_lt lt]
/-- What a step of the code gives, before the count of rounds moves. -/
def Gave (r : core.result.Result (alloc.vec.Vec U8) Abort) (s : setup.Setup) : Except Abort (Holder × Bytes) → Prop
  | .ok x => ∃ m, r = .Ok m ∧ Is s x.1 ∧ bytes m.val = x.2
  | .error e => r = .Err e

end Refine.SeedEngine.Proof.Setup
