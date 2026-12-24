import Refine.StatelessKeygen.Statement.Stored
import Refine.StatelessKeygen.Proof.PartyABase
import Refine.StatelessKeygen.Proof.KeyTags
import Refine.StatelessKeygen.Proof.KeyOpen
import Refine.StatelessKeygen.Proof.SeedsTakeBase
import Refine.Stateless.Proof.KeysWrite
import Refine.Stateless.Proof.KeysDecode
import Refine.Mldsa.Proof.Verify
/-! # The signer's keys from a final state -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open ControlFlow
open Refine.Nunatak (RustTag set_at)

abbrev Rows := Std.Array (Std.Array U8 32#usize) 4#usize × Std.Array Bool 4#usize × Std.Array (Std.Array U8 64#usize) 4#usize ×
  Std.Array (alloc.vec.Vec U32) 4#usize × RustSets
/-- Place j of the keys, once it is filled from the final state. -/
def Filled (me : ℕ) (dn : keygen.Done) (t : RustSets) (a : Rows) (j : ℕ) : Prop :=
  a.1.val[j]! = (dn.pair.val[j]!).getD (Array.repeat 32#usize 0#u8) ∧ a.2.1.val[j]! = (dn.pair.val[j]!).isNone ∧
  a.2.2.1.val[j]! = dn.names.val[j]! ∧ a.2.2.2.1.val[j]! = dn.pieces.val[j]! ∧
  ∀ g < 4, ((a.2.2.2.2.val[j]!).val[g]!).val = if g ∈ others me j then ((t.val[j]!).val[g]!).val else []
def Blank (a : Rows) (j : ℕ) : Prop :=
  a.1.val[j]! = Array.repeat 32#usize 0#u8 ∧ a.2.1.val[j]! = false ∧ a.2.2.1.val[j]! = Array.repeat 64#usize 0#u8 ∧
  (a.2.2.2.1.val[j]!).val = [] ∧ ∀ g < 4, ((a.2.2.2.2.val[j]!).val[g]!).val = []
theorem copy_sets (t a : RustSets) (j : Usize) (g : Std.Array Usize 2#usize) (hj : j.val < 4) (hg : ∀ e < 2, (g.val[e]!).val < 4) :
    keygen.keys_of_loop0_loop0 ⟨0#usize, 2#usize⟩ t a j g ⦃ r => ∀ w < 4, ∀ i < 4, (r.val[w]!).val[i]! =
      if w = j.val ∧ ∃ e < 2, i = (g.val[e]!).val then (t.val[w]!).val[i]! else (a.val[w]!).val[i]! ⦄ := by
  unfold keygen.keys_of_loop0_loop0
  refine index_loop _ (fun k (r : RustSets) => ∀ w < 4, ∀ i < 4, (r.val[w]!).val[i]! =
      if w = j.val ∧ ∃ e < k, i = (g.val[e]!).val then (t.val[w]!).val[i]! else (a.val[w]!).val[i]!)
    _ 0#usize 2#usize a (by simp) (by simp) ?_ ?_
  · rintro e it it' x he en h
    have he' : e.val < 2 := he
    have lt := hg _ he'
    simp only [keygen.keys_of_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step with Nunatak.at_array g e he as ⟨i, ei⟩
    rw [← ei] at lt
    step with Nunatak.at_array t j hj as ⟨a1, ea1⟩
    step with Nunatak.at_array a1 i lt as ⟨v, ev⟩
    rw [vec_copy, bind_tc_ok]
    step with Nunatak.at_array g e he as ⟨i1, ei1⟩
    obtain rfl : i = i1 := ei.trans ei1.symm
    step as ⟨_⟩
    step
    step as ⟨a2, back, ea2, eb⟩
    step as ⟨v2, back1, ev2, eb1⟩
    step as ⟨a5, back2, ea5, eb2⟩
    step as ⟨a6, ea6⟩
    refine ⟨_, rfl, fun w hw u hu => ?_⟩
    have l4 (y : RustSets) : j.val < y.val.length := by simpa using hj
    have same : back (back1 v2) = x := by
      have : back1 v2 = a2 := by rw [eb1, ev2]; apply Std.Array.ext; simp
      rw [this, eb, ea2]; apply Std.Array.ext; simp
    rw [same] at ea5 eb2
    rw [eb2, Array.set_val_eq, set_at _ _ _ _ (l4 x)]
    by_cases c : w = j.val
    · subst c
      rw [if_pos rfl, ea6, Array.set_val_eq, set_at _ _ _ _ (by simpa using lt), ea5, ← getElem!_pos x.val j.val (l4 x), h _ hw _ hu]
      by_cases d : u = i.val
      · rw [if_pos d, if_pos ⟨rfl, e.val, by omega, d.trans (congrArg _ ei)⟩, ev, ea1, d]
      · rw [if_neg d]
        congr 1
        refine propext (and_congr_right fun _ => ⟨fun ⟨f, h1, h2⟩ => ⟨f, by omega, h2⟩, fun ⟨f, h1, h2⟩ => ⟨f, ?_, h2⟩⟩)
        by_contra n
        obtain rfl : f = e.val := by omega
        exact d (h2.trans (congrArg _ ei.symm))
    · simp only [h _ hw _ hu, c, false_and, if_false]
  · rintro it it' x en h
    simp only [keygen.keys_of_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem fill_rows (disk : keygen.disk.Disk) (dn : keygen.Done) (t : RustSets) (a : Rows) (hm : disk.me.val < 4)
    (h0 : ∀ j < 4, Blank a j) : keygen.keys_of_loop0 disk ⟨0#usize, params.PARTIES⟩ dn.pieces dn.pair dn.names t
      a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 ⦃ (r : Rows) =>
        ∀ j < 4, if j = disk.me.val then Blank r j else Filled disk.me.val dn t r j ⦄ := by
  have h4 := parties
  unfold keygen.keys_of_loop0
  refine index_loop _ (fun k (r : Rows) => ∀ j < 4, if j < k ∧ j ≠ disk.me.val then Filled disk.me.val dn t r j else Blank r j)
    _ 0#usize params.PARTIES a (by simp) (by simpa using h0) ?_ ?_
  · rintro j it it' ⟨a3, a4, a5, a6, a7⟩ hj en h
    have lt : j.val < 4 := by omega
    simp only [keygen.keys_of_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    split
    swap
    · rename_i c
      have c' : j.val = disk.me.val := by simpa [UScalar.eq_equiv] using c
      refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
      have := h i hi
      simpa only [show (i < j.val + 1 ∧ i ≠ disk.me.val) ↔ (i < j.val ∧ i ≠ disk.me.val) by omega] using this
    rename_i c
    have c' : j.val ≠ disk.me.val := by simpa [UScalar.eq_equiv] using c
    step with Nunatak.at_array dn.pieces j lt as ⟨v, ev⟩
    rw [vec_copy, bind_tc_ok]
    step
    step as ⟨v2, back, ev2, eb⟩
    step as ⟨a9, ea9⟩
    step with Nunatak.at_array dn.pair j lt as ⟨o, eo⟩
    have pair : (match o with | none => ok a3 | some k => a3.update j k : Result _) ⦃ r =>
        r.val = a3.val.set j.val (o.getD a3.val[j.val]!) ⦄ := by
      cases o
      · simp [lt]
      · step as ⟨r, er⟩; simp [er]
    step with pair as ⟨a10, ea10⟩
    step with Nunatak.at_array dn.pair j lt as ⟨o2, eo2⟩
    step as ⟨a11, ea11⟩
    step with Nunatak.at_array dn.names j lt as ⟨a12, ea12⟩
    step as ⟨a13, ea13⟩
    step with givers_spec disk.me j hm lt c' as ⟨g, g0, g1⟩
    obtain ⟨eg, f1, f2, -⟩ := givers_facts hm lt c'
    step with copy_sets t a7 j g lt (fun e he => by interval_cases e <;> omega) as ⟨a14, ea14⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    have old := h i hi
    have e9 : a9.val = a6.val.set j.val v := by simp [ea9, eb, ev2]
    by_cases d : i = j.val
    · subst d
      rw [if_neg (by omega)] at old
      rw [if_pos ⟨by omega, c'⟩]
      obtain ⟨o1, -, -, -, o5⟩ := old
      refine ⟨?_, ?_, ?_, ?_, fun u hu => ?_⟩ <;> dsimp only at *
      · rw [ea10, set_at _ _ _ _ (by simpa using lt), if_pos rfl, eo, o1]
      · rw [ea11, Array.set_val_eq, set_at _ _ _ _ (by simpa using lt), if_pos rfl, eo2]
      · rw [ea13, Array.set_val_eq, set_at _ _ _ _ (by simpa using lt), if_pos rfl, ea12]
      · rw [e9, set_at _ _ _ _ (by simpa using lt), if_pos rfl, ev]
      · have : (∃ e < 2, u = (g.val[e]!).val) ↔ u ∈ others disk.me.val j.val := by
          rw [eg, ← g0, ← g1]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun ⟨e, he, h⟩ => by interval_cases e <;> simp [h], fun h => h.elim (⟨0, by omega, ·⟩) (⟨1, by omega, ·⟩)⟩
        rw [ea14 _ hi _ hu]
        simp only [true_and, this]
        split_ifs
        exacts [rfl, o5 u hu]
    · simp only [show (i < j.val + 1 ∧ i ≠ disk.me.val) ↔ (i < j.val ∧ i ≠ disk.me.val) by omega]
      have s1 : a10.val[i]! = a3.val[i]! := by rw [ea10, set_at _ _ _ _ (by simpa using lt), if_neg d]
      have s2 : a11.val[i]! = a4.val[i]! := by rw [ea11, Array.set_val_eq, set_at _ _ _ _ (by simpa using lt), if_neg d]
      have s3 : a13.val[i]! = a5.val[i]! := by rw [ea13, Array.set_val_eq, set_at _ _ _ _ (by simpa using lt), if_neg d]
      have s4 : a9.val[i]! = a6.val[i]! := by rw [e9, set_at _ _ _ _ (by simpa using lt), if_neg d]
      have s5 (u) (hu : u < 4) : (a14.val[i]!).val[u]! = (a7.val[i]!).val[u]! := by rw [ea14 _ hi _ hu, if_neg fun x => d x.1]
      split_ifs at old ⊢
      · exact ⟨s1 ▸ old.1, s2 ▸ old.2.1, s3 ▸ old.2.2.1, s4 ▸ old.2.2.2.1, fun u hu => s5 u hu ▸ old.2.2.2.2 u hu⟩
      · exact ⟨s1 ▸ old.1, s2 ▸ old.2.1, s3 ▸ old.2.2.1, s4 ▸ old.2.2.2.1, fun u hu => s5 u hu ▸ old.2.2.2.2 u hu⟩
  · rintro it it' ⟨a3, a4, a5, a6, a7⟩ en h
    simp only [keygen.keys_of_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    have := h j hj
    by_cases c : j = disk.me.val <;> simpa [c, h4, hj] using this

theorem publicKey_length (ρ : Bytes) (t : List Fq) : (publicKey ρ t).length = 1952 := by
  rw [publicKey, PK.encode_form, List.length_append, List.length_ofFn, bitPack_length]
theorem publicKey_rho {ρ : Bytes} (t : List Fq) (h : ρ.length = 32) : Fips204.part (publicKey ρ t) 0 32 = ρ := by
  simp only [publicKey, PK.encode_form, PK.of, ofFn_fix 32 ρ h, Fips204.part, List.drop_zero]
  rw [← h, List.take_left]
theorem partsOf_self (E : Setting) (σ s j) : E.partsOf σ s j j = none := by simp [Setting.partsOf]
variable [Outside] {E : Setting}
theorem keys_of_spec (disk : keygen.disk.Disk) (dn : keygen.Done) (l : keygen.disk.Last) {f} (g : GoodDisk disk)
    (gl : GoodLast l) (h : IsFinal E (toDisk disk) dn f) (hr : disk.rules.val = E.rules) :
    keygen.keys_of disk dn l.tags ⦃ r => match r with
      | .Ok k => Expands f.ρ ∧ IsStored E (toDisk disk) f (toLast l) k ∧ Stateless.Shaped k
      | .Err _ => ¬ Expands f.ρ ⦄ := by
  have hm := g.me
  have me : (toDisk disk).me = disk.me.val := rfl
  unfold keygen.keys_of
  obtain ⟨o, eo, some_iff, ho⟩ := spec_imp_exists (Mldsa.public_expand_spec .MlDsa65 dn.pk.deref)
  have len : dn.pk.val.length = 1952 := by rw [← bytes_length, h.key.2.1, publicKey_length]
  have opens : o.isSome ↔ Expands f.ρ := by
    rw [some_iff, deref_val, h.key.2.1, Fips204.pkDecode, publicKey_rho _ h.key.1, len]
    exact and_iff_right rfl
  simp only [eo, bind_tc_ok]
  cases o with
  | none => exact (spec_ok _).2 fun x => by simpa using opens.2 x
  | some pub =>
    simp only [vec_copy, bind_tc_ok]
    step with Stateless.Stored.no_key_tags_spec as ⟨a4, ea4⟩
    step with fill_rows disk dn l.tags ⟨Array.repeat 4#usize (Array.repeat 32#usize 0#u8), Array.repeat 4#usize false,
      Array.repeat 4#usize link.UNNAMED, Array.make 4#usize [.new U32, .new U32, .new U32, .new U32], a4⟩ hm
      (fun j hj => ⟨by interval_cases j <;> rfl, by interval_cases j <;> rfl, by unfold link.UNNAMED; interval_cases j <;> rfl,
        by interval_cases j <;> rfl, ea4 j hj⟩) as ⟨a5, a6, a7, a8, a9, rows⟩
    have own : Blank (a5, a6, a7, a8, a9) disk.me.val := by simpa using rows _ hm
    have peer (j) (hj : j < 4) (ne : j ≠ disk.me.val) : Filled disk.me.val dn l.tags (a5, a6, a7, a8, a9) j := by
      simpa [ne] using rows j hj
    have pr (j) (hj : j < 4) : E.signingPair (toDisk disk) f j = (dn.pair.val[j]!).map (bytes ·.val) := by
      rw [← h.pairs.1, toKeys_at _ hj]
    have none_own : E.signingPair (toDisk disk) f disk.me.val = none := by
      simp [Setting.signingPair, Setting.pairKey, me, partsOf_self]
    have sets (W) (hW : W < 4) (i) (hi : i < 4) : let u := ((a9.val[W]!).val[i]!).val
        (u = [] ∨ u.length = 2816) ∧ (∀ x ∈ u, Low x.val) ∧
        tagged u = if W ≠ disk.me.val ∧ i ∈ others disk.me.val W then ((toLast l).sets W i).elim [] (·.1) else [] := by
      by_cases c : W = disk.me.val
      · subst c; have := own.2.2.2.2 i hi; dsimp only at this ⊢; rw [this]; simp [tagged]
      have := (peer W hW c).2.2.2.2 i hi
      have gs := gl.2.2 W hW i hi
      dsimp only at this gs ⊢
      rw [this]
      simp only [ne_eq, c, not_false_eq_true, true_and, toLast, toSets, hW, hi, and_self, if_true]
      split_ifs with d
      · cases e : (l.sums.val[W]!).val[i]! <;> simp only [e, reduceCtorEq, if_true, if_false] at gs
        · rw [gs]; simp [tagged]
        · exact ⟨.inr gs.1, gs.2, rfl⟩
      · simp [tagged]
    have t0 := Nunatak.ints_iff.1 h.key.2.2
    refine ⟨opens.1 rfl, ⟨⟨rfl, h.names.1, hr, h.names.2.2.2⟩, ⟨h.key.2.1, eo, h.key.2.2⟩, ?_, ⟨?_, ?_, ?_⟩, fun i hi => ?_,
      fun W hW i hi => (sets W hW i hi).2⟩, hm, by simpa using ho pub rfl, ⟨t0.1, fun i hi => ?_⟩, fun j hj ne => ?_,
      fun W hW i hi => ?_⟩
    · refine four_ext (by simp) fun i hi => ?_
      rw [strings_getElem! (by simpa using hi)]
      split_ifs with c
      exacts [c ▸ h.seeds.2, h.seeds.1 i hi c]
    · refine four_ext (by simp) fun i hi => ?_
      rw [strings_getElem! (by simpa using hi)]
      by_cases c : i = disk.me.val
      · rw [c, none_own, own.1]; rfl
      · rw [(peer i hi c).1, pr i hi]; cases dn.pair.val[i]! <;> rfl
    · refine four_ext a6.property fun i hi => ?_
      by_cases c : i = disk.me.val
      · rw [c, own.2.1]; simp [me]
      · rw [(peer i hi c).2.1, pr i hi]; cases dn.pair.val[i]! <;> simp [me, c]
    · refine four_ext (by simp) fun i hi => ?_
      rw [strings_getElem! (by simpa using hi)]
      by_cases c : i = disk.me.val
      · rw [c, own.2.2.1, Setting.pairName, me, partsOf_self]; rfl
      · rw [(peer i hi c).2.2.1, ← strings_getElem! (by simpa using hi), h.pairs.2, four_getElem! _ hi]
    · by_cases c : i = disk.me.val
      · rw [if_pos (c.trans me.symm), c, own.2.2.2.1]; exact ⟨nofun, rfl⟩
      · rw [if_neg (by rwa [me]), (peer i hi c).2.2.2.1]; exact h.pieces i hi c
    · rw [t0.2 ⟨i, hi⟩]
      simp only [low_form, modpm]
      split <;> omega
    · have := h.pieces j hj ne
      rw [(peer j hj ne).2.2.2.1]
      refine ⟨this.length, fun i hi => ?_⟩
      rw [getElem!_pos _ i (this.length ▸ hi)]
      exact this.1 _ (List.getElem_mem _)
    · obtain ⟨s1, s2, -⟩ := sets W hW i hi
      refine s1.imp id fun n => ⟨n, fun a ha r hr => ?_⟩
      rw [getElem!_pos _ a (n ▸ ha), getElem!_pos _ r (by simpa using hr)]
      exact s2 _ (List.getElem_mem _) _ (List.getElem_mem _)

end Refine.StatelessKeygen
