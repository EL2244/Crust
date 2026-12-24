import Refine.Aggregate.Proof.Rounds.ClimbPairs
import Refine.Aggregate.Proof.Rounds.Perm
import Refine.Aggregate.Proof.Rounds.Round
open Aggregate.Reader aggregate_verify aggregate_verify.aggregate_hash.frame aggregate_verify.outer.rounds

namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open aggregate_verify.outer.rounds (Rounds)

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val} {I : Implements X g} {bits : ℕ} {tr : outer.rounds.Rounds} {t : Tx}

def rowsOf (xs : List U64) (rows : List Word) (words : ℕ) : List (ℕ × List Word) :=
  xs.mapIdx fun j x => (x.val, (rows.drop (j * words)).take words)

def Climbed (I : Implements X g) (bits : ℕ) (t : Tx) (o : Option (List Word))
    (r : core.result.Result Unit base.Error) (tr' : outer.rounds.Rounds) : Prop :=
  match r with
  | .Ok _ => ∃ rest, o = some rest ∧ Rep I bits tr' { t with rest := rest }
  | .Err _ => o = none

noncomputable def atRoot (root : Dig) (x : List (ℕ × Dig) × List Word) : Option (List Word) :=
  open Classical in if x.1.map Prod.snd = [root] then some x.2 else none

omit X in
theorem flattened_spec (s : Slice (Array U64 4#usize)) (h : s.val.length ≤ 2 ^ 16) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (·.val) ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  rw [dif_pos (by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 4) fun x _ => by simp, List.map_const', List.sum_replicate_nat]
    scalar_tac)]
  simp

theorem climb_loop_spec (root : Array U64 4#usize) (tree : U8) (e : Usize) (he : e.val ≤ 256) (he1 : 1 ≤ e.val)
    (ix : alloc.vec.Vec U64) (ds : alloc.vec.Vec (Array U64 4#usize)) (hl : ds.val.length = ix.val.length)
    (hx : ix.val.length ≤ 2 ^ 16) (h : Rep I bits tr t) :
    Rounds.climb_loop ⟨1#usize, e⟩ tr.chain tr.block tr.block_bits tr.taken tr.rest root tree ix ds ⦃ r tr' => Climbed I bits t
      ((up g (byte tree) 1 (e.val - 1) (known ix.val ds.val) t.rest).bind (atRoot (fn root))) r tr' ⦄ := by
  unfold Rounds.climb_loop
  apply loop.spec_decr_nat (fun q => e.val - q.1.start.val)
    (fun q => q.1.«end» = e ∧ 1 ≤ q.1.start.val ∧ q.1.start.val ≤ e.val ∧
      q.2.2.2.2.2.2.2.val.length = q.2.2.2.2.2.2.1.val.length ∧ q.2.2.2.2.2.2.1.val.length ≤ 2 ^ 16 ∧
      ∃ rest, Rep I bits ⟨q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1⟩ { t with rest := rest } ∧
      up g (byte tree) 1 (e.val - 1) (known ix.val ds.val) t.rest =
        up g (byte tree) q.1.start.val (e.val - q.1.start.val) (known q.2.2.2.2.2.2.1.val q.2.2.2.2.2.2.2.val) rest)
  · rintro ⟨it, c, s, i, i1, s1, ix1, ds1⟩ ⟨h1, h2, h3, h4, h5, rest, hr, hu⟩
    simp only at h1 h2 h3 h4 h5 hr hu ⊢
    unfold Rounds.climb_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', e2, e3, e4⟩
      subst e2
      rw [h1] at hlt
      obtain ⟨n, hn⟩ : ∃ n, e.val - it.start.val = n + 1 := ⟨e.val - it.start.val - 1, by omega⟩
      rw [hn, up] at hu
      simp only []
      step with paired_spec ix1.deref ds1.deref (by simpa [Rust.deref_val] using h4)
        (by simpa [Rust.deref_val] using h5) hr as ⟨r, self1, hp⟩
      simp only [Rust.deref_val] at hp
      cases r with
      | Err er =>
        replace hp : pairs (known ix1.val ds1.val) rest = none := hp
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Climbed, hu, hp]
      | Ok x =>
        obtain ⟨above, flat⟩ := x
        obtain ⟨P, rest', hp, hP, hr'⟩ := hp
        replace hp : pairs (known ix1.val ds1.val) rest = some (P, rest') := hp
        simp only at hP
        have hle : P.length ≤ ix1.val.length := by
          have := (pairs_le _ _ hp).1
          rwa [known_length h4] at this
        have hlen := hP.len
        have h4' : OUTER_DIGEST.val = 4 := by unfold OUTER_DIGEST; rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        step as ⟨hh, hhh⟩
        step as ⟨i2, hi2⟩
        have hv : hh.val = it.start.val := by rw [hhh]; scalar_tac
        have h0 : hh ≠ 0#u8 := fun c => by rw [c] at hv; simp at hv; omega
        have h8 : i2.val = 8 := by omega
        step with I.placed tree hh i2 above.deref flat.deref hr'.link
          (by simp only [Rust.deref_val]; rw [h8]; omega) (by rw [if_neg h0]; exact h8) as ⟨out, ho⟩
        simp only [alloc.vec.Vec.deref, Slice.from_val, h8] at ho
        have hk := known_nodes g hP tree hh it.start.val h0
          (Fin.ext (by rw [byte_val, hv, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)])) out.val ho
        refine ⟨by rw [e4, h1], by omega, by omega, by simpa using congrArg List.length ho, by omega, ⟨rest', hr', ?_⟩, by omega⟩
        rw [hu, hp, Option.bind_some, hk, e3, show e.val - (it.start.val + 1) = n by omega]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by scalar_tac) as ⟨o, it', e2⟩
      have e3 : o = none := e2
      subst e3
      rw [h1] at hlt
      rw [show e.val - it.start.val = 0 by omega, up] at hu
      simp only []
      step with flattened_spec ds1.deref (by simp only [Rust.deref_val]; omega) as ⟨s1, hs1⟩
      step as ⟨top, ht⟩
      simp only [Rust.deref_val] at hs1
      have hne : ∀ x y : U64, core.cmp.PartialEqU64.ne x y ⦃ b => b ↔ ¬ (x = y) ⦄ := fun x y => by
        simp [core.cmp.impls.PartialEqU64.ne]
      obtain ⟨b, hb, hb'⟩ := WP.spec_imp_exists
        (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 s1 root.to_slice hne)
      have hiff : b = true ↔ (known ix1.val ds1.val).map Prod.snd = [fn root] := by
        rw [hb', Slice.eq_iff, hs1, Array.val_to_slice]
        exact top_iff h4 root
      simp only [bind_tc_ok, lift,
        alloc.vec.Vec.index, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFullSlice.index, ← ht, base.check]
      cases b with
      | true => simpa [hb, Climbed, hu, atRoot, hiff.1 rfl] using hr
      | false => simpa [hb, Climbed, hu, atRoot] using fun c => Bool.false_ne_true (hiff.2 c)
  · exact ⟨rfl, le_rfl, he1, hl, hx, t.rest, h, rfl⟩

@[step] theorem climb_spec (h : Rep I bits tr t) (level depth : Usize) (xs rows : Slice U64) (words : Usize)
    (root : Array U64 4#usize) (hl : level.val < 64) (hd : depth.val < 256) (hx : xs.length ≤ 2 ^ 16)
    (hr : xs.length * words.val ≤ rows.length) (hw : words.val < 2 ^ 16) :
    tr.climb (level, depth) xs (rows, words) root ⦃ r tr' => Meets (Rep I bits) (fun _ _ => True) r tr'
      ((climb (treeOf level.val) depth.val (rowsOf xs.val (wds rows.val) words.val) (fn root)).on g t) ⦄ := by
  unfold Rounds.climb
  simp only []
  step with root_tree_spec level hl as ⟨tree, ht⟩
  step as ⟨ix, hix⟩
  have hv : ix.val = xs.val := by rw [hix]; rfl
  step with I.placed tree 0#u8 words ix.deref rows h.link (by rw [Rust.deref_val, hv]; exact hr)
    (by simp only [if_true]; exact hw) as ⟨out, ho⟩
  simp only [Rust.deref_val] at ho
  step as ⟨e, he⟩
  refine WP.spec_mono (climb_loop_spec root tree e (by omega) (by omega) ix out (by simpa using congrArg List.length ho)
    (by rw [hv]; exact hx) h) ?_
  rintro ⟨r, tr'⟩ hc
  have hm := on_climb g (treeOf level.val) depth.val (rowsOf xs.val (wds rows.val) words.val) (fn root) t
  have hc' : Climbed I bits t (climbed g (treeOf level.val) depth.val (rowsOf xs.val (wds rows.val) words.val) (fn root)
      t.rest) r tr' := by
    rw [known_leaves g _ _ _ _ _ ho, ht, hv, he, Nat.add_sub_cancel] at hc
    exact hc
  simp only [WP.uncurry']
  cases r with
  | Err er =>
    rw [show climbed _ _ _ _ _ _ = none from hc'] at hm
    cases ho' : (climb (treeOf level.val) depth.val (rowsOf xs.val (wds rows.val) words.val) (fn root)).on g t with
    | none => trivial
    | some y => rw [ho'] at hm; exact hm
  | Ok u =>
    obtain ⟨rest, h1, h2⟩ := hc'
    rw [h1] at hm
    cases ho' : (climb (treeOf level.val) depth.val (rowsOf xs.val (wds rows.val) words.val) (fn root)).on g t with
    | none => rw [ho'] at hm; exact hm
    | some y =>
      rw [ho'] at hm
      obtain ⟨_, k1, k2, k3, k4⟩ := hm
      exact ⟨trivial, k1 ▸ h2.link, k2 ▸ h2.block, h2.bits, k3 ▸ h2.taken, h2.rest.trans k4.symm, fits_climb ho' h.fits, k2 ▸ h2.size⟩

end Refine.Aggregate.Rounds
