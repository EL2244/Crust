import Refine.Nunatak.Proof.Signer.Codes
import Refine.Nunatak.Proof.Signer.Reader
import Refine.Nunatak.Proof.Dealer.Forms
import Refine.Nunatak.Proof.Dealer.Chain
import Refine.Nunatak.Proof.AdderPlanes
/-! # The readers and writers of bytes in engine.rs -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine

theorem wide_words (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have := Usize.max_def; unfold Words64 at W; simp_all [Usize.numBits]
theorem cut_short {n : ℕ} {z : Bytes} (h : z.length < n) : cut n z = .error .Malformed := if_pos h
theorem cut_long {n : ℕ} {z : Bytes} (h : n ≤ z.length) : cut n z = .ok (z.take n, z.drop n) := if_neg (by omega)
theorem bind_error {α β : Type} {r : Reader α} {f : α → Reader β} {z e} (h : r z = .error e) : (r >>= f) z = .error e := by
  show (r z >>= fun p => f p.1 p.2) = _
  rw [h]; rfl
theorem bind_val {α β : Type} {r : Reader α} {f : α → Reader β} {z v w} (h : r z = .ok (v, w)) : (r >>= f) z = f v w := by
  show (r z >>= fun p => f p.1 p.2) = _
  rw [h]; rfl
theorem map_error {α β : Type} {r : Reader α} {f : α → β} {z e} (h : r z = .error e) : (f <$> r) z = .error e := by
  rw [← bind_pure_comp]; exact bind_error h
theorem map_val {α β : Type} {r : Reader α} {f : α → β} {z v w} (h : r z = .ok (v, w)) : (f <$> r) z = .ok (f v, w) := by
  rw [← bind_pure_comp]; exact bind_val h
theorem Follows.error {α β : Type} {r : Reader α} {y : Slice U8} {a a' : ℕ} {Q : α → β → Prop} {e}
    (h : r ((bytes y.val).drop a) = .error e) : Follows r y a (.Err e) a' Q := by unfold Follows; rw [h]
theorem Follows.ok {α β : Type} {r : Reader α} {y : Slice U8} {a a' : ℕ} {Q : α → β → Prop} {v z}
    (h : r ((bytes y.val).drop a) = .ok (v, (bytes y.val).drop a')) (l : a ≤ a') (l' : a' ≤ y.val.length) (q : Q v z) :
    Follows r y a (.Ok z) a' Q := by unfold Follows; rw [h]; exact ⟨z, rfl, l, l', rfl, q⟩
theorem Follows.cases {α β : Type} {r : Reader α} {y : Slice U8} {a a' : ℕ} {Q : α → β → Prop} {res} (h : Follows r y a res a' Q) :
    (∃ e, r ((bytes y.val).drop a) = .error e ∧ res = .Err e) ∨ ∃ v z, r ((bytes y.val).drop a) = .ok (v, (bytes y.val).drop a') ∧
      res = .Ok z ∧ a ≤ a' ∧ a' ≤ y.val.length ∧ Q v z := by
  unfold Follows at h
  split at h
  · exact .inl ⟨_, ‹_›, h⟩
  · obtain ⟨z, b, c, d, rfl, q⟩ := h; exact .inr ⟨_, z, ‹_›, b, c, d, q⟩
theorem cut_at (y : Slice U8) {a n : ℕ} (h : a + n ≤ y.val.length) :
    cut n ((bytes y.val).drop a) = .ok (bytes (y.val.slice a (a + n)), (bytes y.val).drop (a + n)) := by
  rw [cut_long (by simp; omega), List.drop_drop, List.slice, bytes_take, bytes_drop, Nat.add_sub_cancel_left]
theorem get_range (y : Slice U8) (a b : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) y ⟨a, b⟩ ⦃ o => match o with
      | some s => a.val ≤ b.val ∧ b.val ≤ y.val.length ∧ s.val = y.val.slice a.val b.val
      | none => ¬ (a.val ≤ b.val ∧ b.val ≤ y.val.length) ⦄ := by
  show core.slice.index.SliceIndexRangeUsizeSlice.get ⟨a, b⟩ y ⦃ _ ⦄
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  split
  · rename_i h; exact (WP.spec_ok _).2 ⟨by scalar_tac, by scalar_tac, by simp⟩
  · rename_i h; exact (WP.spec_ok _).2 fun z => h ⟨by scalar_tac, by scalar_tac⟩

theorem take_spec (W : Words64) (y : Slice U8) (a n : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40)
    (hn : n.val < 2 ^ 40) : nunatak.engine.take y a n ⦃ r a' => Follows (cut n.val) y a.val r a'.val fun v s => bytes s.val = v ∧ a'.val = a.val + n.val ⦄ := by
  have := wide_words W
  unfold nunatak.engine.take
  simp only
  rw [if_neg (by scalar_tac)]
  step as ⟨d, ed⟩
  split
  · exact (WP.spec_ok _).2 (Follows.error (cut_short (by simp; scalar_tac)))
  · step as ⟨e, ee⟩
    step as ⟨s, es⟩
    step as ⟨e', ee'⟩
    have l : a.val + n.val ≤ y.val.length := by scalar_tac
    refine Follows.ok (by rw [ee']; exact cut_at y l) (by omega) (by omega) ⟨?_, ee'⟩
    rw [es, ee]
theorem get_at (W : Words64) (y : Slice U8) (a : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40) :
    nunatak.engine.get y a ⦃ r a' => Follows element y a.val r a'.val fun v z => gf z = v ∧ a'.val = a.val + 32 ⦄ := by
  have := wide_words W
  have f : FIELD.val = 32 := by unfold FIELD; rfl
  unfold nunatak.engine.get
  step as ⟨e, ee⟩
  refine WP.spec_bind (get_range y a e) fun o ho => ?_
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame,
      core.convert.FromSame.from]
    exact (WP.spec_ok _).2 (Follows.error (map_error (cut_short (by simp; omega))))
  | some s =>
    obtain ⟨-, l, es⟩ := ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨e', ee'⟩
    have n : s.val.length = 32 := by rw [es]; simp [List.slice]; omega
    refine WP.spec_bind (Gf.gf_from_bytes_spec s n) ?_
    rintro _ ⟨z, rfl, ez⟩
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    refine (WP.spec_ok _).2 (Follows.ok (map_val (by rw [ee', f]; exact cut_at y (by omega))) (by omega) (by omega) ⟨?_, by omega⟩)
    rw [← f, ← ee, ← es, fieldAt, List.drop_zero, List.take_of_length_le (by simp [n]), ← ez]; rfl
theorem get_spec (W : Words64) (y : Slice U8) (a : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40) :
    nunatak.engine.get y a ⦃ r a' => Follows element y a.val r a'.val fun v z => gf z = v ⦄ :=
  WP.spec_mono (get_at W y a ha hy) fun ⟨_, _⟩ h => by
    rcases Follows.cases h with ⟨e, h₁, rfl⟩ | ⟨v, z, h₁, rfl, l, l', q, -⟩
    exacts [Follows.error h₁, Follows.ok h₁ l l' q]
theorem get_into_spec (W : Words64) (y : Slice U8) (a : Usize) (out : alloc.vec.Vec nunatak.field.Gf256) (ha : a.val ≤ y.val.length)
    (hy : y.val.length < 2 ^ 40) (ho : out.val.length < 2 ^ 40) : get_into y a out ⦃ r a' out' =>
      Follows element y a.val r a'.val fun v _ => out'.val.map gf = out.val.map gf ++ [v] ∧ a'.val = a.val + 32 ⦄ := by
  have := wide_words W
  unfold get_into
  refine WP.spec_bind (get_at W y a ha hy) fun ⟨r, a'⟩ h => ?_
  rcases Follows.cases h with ⟨e, h₁, rfl⟩ | ⟨v, z, h₁, rfl, l, l', q, ea⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame,
      core.convert.FromSame.from]
    exact (WP.spec_ok _).2 (Follows.error h₁)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨o, eo⟩
    exact Follows.ok h₁ l l' ⟨by simp [eo, q], ea⟩
theorem gets_spec (W : Words64) (y : Slice U8) (a n : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40) :
    gets y a n ⦃ r a' => Follows ((List.range n.val).mapM fun _ => element) y a.val r a'.val
      fun v z => z.val.val.map gf = v ∧ a'.val = a.val + 32 * n.val ⦄ := by
  unfold gets gets_loop
  let J (i : ℕ) (s : Usize × alloc.vec.Vec nunatak.field.Gf256 × Bool × Abort) : Prop :=
    if s.2.2.1 then ((List.range i).mapM fun _ => element) ((bytes y.val).drop a.val) =
      .ok (s.2.1.val.map gf, (bytes y.val).drop s.1.val) ∧ s.1.val = a.val + 32 * i ∧ s.1.val ≤ y.val.length ∧ s.2.1.val.length = i
    else ((List.range i).mapM fun _ => element) ((bytes y.val).drop a.val) = .error s.2.2.2
  refine WP.spec_bind (index_loop _ J (J n.val) 0#usize n _ (Nat.zero_le _) ⟨rfl, rfl, ha, rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨p, out, good, why⟩ - e h
    simp only [gets_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have next : (List.range (i.val + 1)).mapM (fun _ => element) =
        ((List.range i.val).mapM (fun _ => element) >>= fun l => element >>= fun v => pure (l ++ [v]) : Reader (List GF)) := by
      rw [List.range_succ, List.mapM_append]; simp
    cases good
    · exact (WP.spec_ok _).2 ⟨_, rfl, by simp only [J, next] at h ⊢; exact bind_error h⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      dsimp only at h₁ h₂ h₃ h₄
      simp only [if_true]
      refine WP.spec_bind (get_into_spec W y p out h₃ hy (by omega)) fun ⟨r, p', out'⟩ g => ?_
      rcases Follows.cases g with ⟨e, g₁, rfl⟩ | ⟨v, z, g₁, rfl, l, l', q, ea⟩
      · exact (WP.spec_ok _).2 ⟨_, rfl, by simp only [J, next]; exact (bind_val h₁).trans (bind_error g₁)⟩
      · refine (WP.spec_ok _).2 ⟨_, rfl, ?_, by dsimp only at *; omega, l', ?_⟩
        · rw [next, bind_val h₁, bind_val g₁]; exact congrArg (fun l => Except.ok (l, _)) q.symm
        · simpa [h₄] using congrArg List.length q
  · rintro it it' ⟨p, out, good, why⟩ e h
    simp only [gets_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨p, out, good, why⟩ h
    simp only [zeroize.Zeroizing.new, bind_tc_ok, Std.uncurry_apply_pair]
    cases good
    · exact (WP.spec_ok _).2 (Follows.error h)
    · obtain ⟨h₁, h₂, h₃, -⟩ := h
      exact (WP.spec_ok _).2 (Follows.ok h₁ (by dsimp only at *; omega) h₃ ⟨rfl, h₂⟩)
theorem read_flag_spec (W : Words64) (y : Slice U8) (a : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40) :
    read_flag y a ⦃ r a' => Follows flagged y a.val r a'.val fun v z => z = v ∧ a'.val = a.val + 1 ⦄ := by
  unfold read_flag
  refine WP.spec_bind (take_spec W y a 1#usize ha hy (by decide)) fun ⟨r, a'⟩ h => ?_
  rcases Follows.cases h with ⟨e, h₁, rfl⟩ | ⟨v, z, h₁, rfl, l, l', rfl, ea⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame,
      core.convert.FromSame.from]
    exact (WP.spec_ok _).2 (Follows.error (bind_error h₁))
  · have ea' : a'.val = a.val + 1 := ea
    obtain ⟨u, eu⟩ : ∃ u, z.val = [u] := by
      have := (Prod.mk.inj (Except.ok.inj ((cut_long (by simp; omega)).symm.trans h₁))).1
      exact List.length_eq_one_iff.1 (by have := congrArg List.length this; simp at this; omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, ei⟩
    obtain rfl : i = u := by simp [ei, eu]
    simp only [ct.open, bind_tc_ok, Std.uncurry_apply_pair]
    have F : flagged ((bytes y.val).drop a.val) = (if [byte i] = [0] then pure false else if [byte i] = [1] then pure true
        else throw .Malformed : Reader Bool) ((bytes y.val).drop a'.val) := (bind_val h₁).trans (by rw [eu]; rfl)
    have b (k : Fin 256) : [byte i] = [k] ↔ i.val = k.val := by rw [List.singleton_inj, Fin.ext_iff]; rfl
    split
    · exact (WP.spec_ok _).2 (Follows.error (F.trans (by
        rw [if_neg (by rw [b]; scalar_tac), if_neg (by rw [b]; scalar_tac)]; rfl)))
    · refine (WP.spec_ok _).2 (Follows.ok (v := decide (i = 1#u8)) (F.trans ?_) l l' ⟨rfl, ea'⟩)
      by_cases c : i.val = 0
      · rw [if_pos ((b 0).2 c), decide_eq_false (by scalar_tac)]; rfl
      · rw [if_neg (mt (b 0).1 c), if_pos ((b 1).2 (by scalar_tac)), decide_eq_true (by scalar_tac)]; rfl
theorem total_spec (f : Fixed S I P x) : total x.plan ⦃ n => n.val = I.total ⦄ := by
  have fr := f.plan.1.fresh
  have := usize_big
  unfold total Inputs.total Inputs.nonceOpenings
  split
  · step with openings_shape as ⟨a, ea⟩
    step with openings_shape as ⟨b, eb⟩
    have : a.val = 16 ∧ b.val = 15 := ⟨ea, eb⟩
    step as ⟨n, en⟩
    rw [if_pos (by scalar_tac)]; omega
  · simp only [bind_tc_ok, Std.uncurry_apply_pair]
    step with openings_shape as ⟨b, eb⟩
    have : b.val = 15 := eb
    step as ⟨n, en⟩
    rw [if_neg (by scalar_tac)]; scalar_tac
variable [nunatak.Ext]
/-- The signer that a flag names. -/
theorem label_of_flag {s : String} (h : bytes (Rust.toStr s).val = ascii s) (hl : s.toList.length ≤ 64) {first : Bool} {i : Protocol.Signer}
    (e : first = decide (i = 0)) : label (Rust.toStr s) first ⦃ y => bytes y.val = labelOf s i ⦄ := by
  have : (if first then 0 else 1 : Protocol.Signer) = i := by subst e; revert i; decide
  exact this ▸ label_spec s first h hl
theorem not_first (f : Fixed S I P x) : (decide (¬ x.first = true)) = decide (I.other = 0) := by
  rw [f.me]; unfold Inputs.other; generalize I.me = i; revert i; decide
theorem exchange_key_spec (R : Serves S I) {k : Arr 32#usize} {sid : Arr 64#usize} (hk : bytes k.val = S.common) (hs : bytes sid.val = b64Bytes I.sid) :
    exchange_key k sid ⦃ z => bytes z.val.val = b32Bytes (I.seedC I.sid).exchangeMac ⦄ := by
  unfold exchange_key
  step as ⟨l, el⟩
  step with R.seeds.2.1.exchangeMac I.sid k sid l 0#u32 hk hs (by rw [el]; decide) rfl as ⟨f, st, gv, hf⟩
  step as ⟨s₂, back, e₂, eb⟩
  step with Mldsa.squeeze_spec st s₂ gv as ⟨st', s₃, n₃, e₃, g₃⟩
  have n₂ : s₂.val.length = 32 := by rw [e₂]; simp
  have v : (back s₃).val = s₃.val := by rw [eb]; simp [Array.from_slice, n₃, n₂]
  step as ⟨z, ez⟩
  rw [ez, v, e₃, n₂, hf]
/-- The pad and the MAC of body number n of signer i come off. -/
theorem unframe_spec (W : Words64) (R : Serves S I) {k : Arr 32#usize} {sid : Arr 64#usize} (hk : bytes k.val = S.common) (hs : bytes sid.val = b64Bytes I.sid)
    {first : Bool} {i : Protocol.Signer} (e : first = decide (i = 0)) (n : U32) (T y : Slice U8) (hT : T.val.length < 2 ^ 40)
    (hy : y.val.length < 2 ^ 40) : unframe k sid first n T y ⦃ r => match unwrap S I i n.val (bytes T.val) (bytes y.val) with
      | .error a => r = .Err a
      | .ok m => ∃ z, r = .Ok z ∧ bytes z.val.val = m ∧ z.val.val.length + 32 = y.val.length ⦄ := by
  have := wide_words W
  unfold unframe unwrap
  simp only [bytes_length]
  by_cases c : y.val.length < 32
  · rw [if_pos (by scalar_tac), if_pos c]; exact (WP.spec_ok _).2 rfl
  rw [if_neg (by scalar_tac), if_neg c]
  simp only [to_vec_eq, bind_tc_ok, Std.uncurry_apply_pair]
  step with R.padName sid T as ⟨nm, en⟩
  step with label_of_flag label_names.2.2.2.1 (by decide) e as ⟨lp, elp⟩
  simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_bind (pad_spec k nm lp.deref n y (P := (· = S.pad (bytes nm.val) i n.val))
    (WP.spec_mono (R.pad k nm _ n i hk (by rw [deref_val]; exact elp)) fun _ g => ⟨_, g, rfl⟩)) ?_
  rintro z ⟨_, rfl, ez⟩
  have ez' : bytes z.val = xorWith (bytes y.val) (padOf S I i n.val (bytes T.val) y.val.length) := by
    rw [ez, en, hs]; rfl
  have lz : z.val.length = y.val.length := by
    have := congrArg List.length ez; simpa [xorWith, Mldsa.read] using this
  rw [← ez']
  have lz' : 32 ≤ z.val.length := by omega
  step as ⟨m, hm⟩
  · simpa using lz'
  have em' : m.val = y.val.length - 32 := by simp at hm; omega
  simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
  refine WP.spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨m⟩ z (by simp [Slice.length]; omega))
    fun t ⟨et, _⟩ => ?_
  have et' : t.val = z.val.drop (y.val.length - 32) := by simpa [em'] using et
  have lt : t.val.length = 32 := by rw [et']; simp; omega
  step as ⟨t', et₂⟩
  step as ⟨bd, eb⟩
  have eb' : bd.val = z.val.take (y.val.length - 32) := by simpa [em'] using eb
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.uncurry_apply_pair]
  step with joined_spec T bd.deref (by rw [deref_val, eb']; simp; omega) as ⟨d, ed⟩
  step with exchange_key_spec R hk hs as ⟨key, ek⟩
  step with label_of_flag label_names.2.2.2.2.2.1 (by decide) e as ⟨lb, elb⟩
  step with R.mac key.val lb.deref d.deref as ⟨tag, eg⟩
  have eg' : bytes tag.val = bodyMac S I i (bytes T.val) ((bytes z.val).take (y.val.length - 32)) := by
    rw [eg, ek, deref_val, deref_val, elb, ed, deref_val, eb', bytes_append, bytes_take]; rfl
  have back : ((Array.repeat 32#usize 0#u8).from_slice t').val = z.val.drop (y.val.length - 32) := by
    rw [Array.from_slice_val _ _ (by rw [et₂, et']; simp; omega), et₂, et']
  simp only [equal_decide, ct.open, bind_tc_ok, Std.uncurry_apply_pair, Array.val_to_slice, ← eg', ← bytes_drop, ne_eq, bytes_inj]
  erw [back]
  by_cases q : tag.val = z.val.drop (y.val.length - 32)
  · simp only [q, decide_true, if_true, not_true_eq_false, if_false]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rw [eb', bytes_take], by rw [eb']; simp; omega⟩
  · simp [q, Ne.symm q]
/-- The end of the other signer, at place a after its flag. -/
theorem read_end_spec (W : Words64) (R : Serves S I) (f : Fixed S I P x) (told' : bytes x.transcript.val = told S I P st)
    (short : x.transcript.val.length < 2 ^ 40) (normal : NormalRun I.rq.plan (I.transcript 0 st.mine st.theirs).2)
    (ended : x.peer_ended = decide (Ended st.theirs)) (y : Slice U8) (a : Usize) (ha : a.val ≤ y.val.length)
    (hy : y.val.length < 2 ^ 40) (b) (e : b.fin = none)
    (read : Ended st.theirs ∨ st.mine.length + I.me.val = st.theirs.length + 1 ∧ Normal I.rq.plan (atTheirs I st) b ∧
      (bytes y.val).take a.val = (bodyBytes gfEnc I.rq.plan (atTheirs I st) b).dropLast ++ [1]) :
    nunatak.engine.Signer.read_end x y a ⦃ r x' => x'.failed = x.failed ∧ Follows (readEnd S I P st b) y a.val r (a.val + 32) fun _ _ =>
      x' = { x with peer_ended := true } ⦄ := by
  have := wide_words W
  unfold nunatak.engine.Signer.read_end
  step as ⟨u, eu⟩
  refine WP.spec_bind (get_range y a u) fun o ho => ?_
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame,
      core.convert.FromSame.from]
    exact (WP.spec_ok _).2 ⟨rfl, Follows.error (bind_error (map_error (cut_short (by simp at eu ⊢; omega))))⟩
  | some s =>
    obtain ⟨-, l, es⟩ := ho
    have eu' : u.val = a.val + 32 := eu
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨h, eh⟩
    have eh' : h.val = y.val.take a.val := by simpa using eh
    step with joined_spec x.transcript.deref h (by rw [deref_val, eh']; simp; omega) as ⟨d, ed⟩
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.uncurry_apply_pair]
    step with exchange_key_spec R f.common f.sid as ⟨key, ek⟩
    step with label_of_flag label_names.2.2.2.2.1 (by decide) (not_first f) as ⟨lb, elb⟩
    step with R.mac key.val lb.deref d.deref as ⟨tag, eg⟩
    have C := cut_at y (eu' ▸ l)
    rw [← eu', ← es, eu'] at C
    have ns : (bytes s.val).length = 32 := by rw [es]; simp [List.slice]; omega
    have E : readEnd S I P st b ((bytes y.val).drop a.val) = (refuse (Ended st.theirs ∨ b32At (bytes s.val) ≠ _) .Mac >>=
        fun _ => pure (b32At (bytes s.val)) : Reader B32) ((bytes y.val).drop (a.val + 32)) := bind_val (map_val C)
    have no (q) : Follows (readEnd S I P st b) y a.val (.Err .Mac : core.result.Result Unit Abort) (a.val + 32)
        fun _ _ => x = { x with peer_ended := true } := Follows.error (E.trans (bind_error (by unfold refuse; rw [if_pos q]; rfl)))
    by_cases c : Ended st.theirs
    · rw [ended, decide_eq_true c, if_pos rfl]; exact (WP.spec_ok _).2 ⟨rfl, no (.inl c)⟩
    obtain ⟨turn, nb, pre⟩ := read.resolve_left c
    have law := R.fin I.other (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).1
      (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 b (by simp [Inputs.transcript]) e (normal_take normal nb turn).2
    have dat := end_theirs (S := S) (P := P) b e turn
    dsimp only at law dat
    rw [dat] at law
    have tg : bytes tag.val = b32Bytes (S.ans (.mac (I.seedC I.sid).exchangeMac (.fin I.other
        ((I.transcript (val S.ans (I.digests P)) st.mine st.theirs).1,
          (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 ++ [b])))) := by
      rw [eg, ek, deref_val, deref_val, elb, ed, deref_val, eh', bytes_append, bytes_take, told', pre, ← List.append_assoc, ← law]
    have same : tag.val = s.val ↔ b32At (bytes s.val) = S.ans (.mac (I.seedC I.sid).exchangeMac (.fin I.other
        ((I.transcript (val S.ans (I.digests P)) st.mine st.theirs).1,
          (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 ++ [b]))) := by
      have at' (z : Bytes) : b32At z = toB32 z := by
        funext i; simp only [b32At, toB32, bitsFrom, bitIn, Adder.bit, Nat.mul_zero, Nat.zero_add, ZMod.natCast_mod]
      rw [← bytes_inj, tg, at']
      exact ⟨fun w => by rw [← w, toB32_b32Bytes], fun w => by rw [← w, b32Bytes_toB32 ns]⟩
    rw [ended, decide_eq_false c, if_neg (by decide)]
    simp only [Std.lift, equal_decide, ct.open, bind_tc_ok, Std.uncurry_apply_pair, Array.val_to_slice]
    by_cases q : tag.val = s.val
    · simp only [q, decide_true, if_true]
      refine (WP.spec_ok _).2 ⟨rfl, Follows.ok (E.trans (bind_val (v := ()) (refuse_ok.2 ⟨not_or.2 ⟨c, not_not.2 (same.1 q)⟩, rfl⟩)))
        (by omega) (by omega) rfl⟩
    · simp only [q, decide_false, Bool.false_eq_true, if_false]
      exact (WP.spec_ok _).2 ⟨rfl, no (.inr (mt same.2 q))⟩

/-! ## The forms of Methods -/

omit [nunatak.Ext] in
theorem method_append (W : Words64) (a : alloc.vec.Vec U8) (b : Slice U8) (ha : a.val.length < 2 ^ 40)
    (hb : b.val.length < 2 ^ 40) : append a b ⦃ y => y.val = a.val ++ b.val ⦄ :=
  append_spec a b (by rw [wide_words W]; omega)
theorem method_label : ∀ s ∈ ["pad", "body", "end"], ∀ (first : Bool) i, first = decide (i = 0) →
    label (Rust.toStr s) first ⦃ l => bytes l.val = labelOf s i ⦄ := by
  intro s hs first i e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  exacts [label_of_flag label_names.2.2.2.1 (by decide) e, label_of_flag label_names.2.2.2.2.2.1 (by decide) e,
    label_of_flag label_names.2.2.2.2.1 (by decide) e]
theorem method_key (R : Serves S I) (x) (f : Fixed S I P x) :
    exchange_key x.common x.sid ⦃ k => bytes k.val.val = b32Bytes (I.seedC I.sid).exchangeMac ⦄ :=
  exchange_key_spec R f.common f.sid
theorem method_pad (R : Serves S I) (k s) (l : Slice U8) (n i) (y : Slice U8) (hk : bytes k.val = S.common)
    (hl : bytes l.val = labelOf "pad" i) : pad k s l n y ⦃ z =>
      bytes z.val = xorWith (bytes y.val) (Mldsa.read (S.pad (bytes s.val) i n.val) 0 y.val.length) ⦄ :=
  WP.spec_mono (pad_spec k s l n y (P := (· = S.pad (bytes s.val) i n.val))
    (WP.spec_mono (R.pad k s l n i hk hl) fun _ g => ⟨_, g, rfl⟩)) fun _ ⟨_, e, h⟩ => e ▸ h
theorem method_unframe (W : Words64) (R : Serves S I) (k s) (first : Bool) (i n) (T y : Slice U8) (hk : bytes k.val = S.common)
    (hs : bytes s.val = b64Bytes I.sid) (e : first = decide (i = 0)) (hT : T.val.length < 2 ^ 40) (hy : y.val.length < 2 ^ 40) :
    unframe k s first n T y ⦃ r => match unwrap S I i n.val (bytes T.val) (bytes y.val) with
      | .error e => r = .Err e
      | .ok z => ∃ w, r = .Ok w ∧ bytes w.val.val = z ⦄ :=
  WP.spec_mono (unframe_spec W R hk hs e n T y hT hy) fun r h => by
    split <;> rename_i u <;> rw [u] at h
    exacts [h, h.imp fun _ g => ⟨g.1, g.2.1⟩]
theorem method_readEnd (W : Words64) (R : Serves S I) (st x) (y : Slice U8) (a : Usize) (b) (f : Fixed S I P x)
    (h₁ : bytes x.transcript.val = told S I P st) (h₂ : x.transcript.val.length < 2 ^ 40)
    (h₃ : NormalRun I.rq.plan (I.transcript 0 st.mine st.theirs).2) (h₄ : x.peer_ended = decide (Ended st.theirs))
    (h₅ : Ended st.theirs ∨ st.mine.length + I.me.val = st.theirs.length + 1) (ha : a.val ≤ y.val.length)
    (hy : y.val.length < 2 ^ 40) (e : b.fin = none) (nb : Normal I.rq.plan (atTheirs I st) b)
    (pre : (bytes y.val).take a.val = (bodyBytes gfEnc I.rq.plan (atTheirs I st) b).dropLast ++ [1]) :
    nunatak.engine.Signer.read_end x y a ⦃ r x' => x'.failed = x.failed ∧
      Follows (readEnd S I P st b) y a.val r (a.val + 32) fun _ _ => x' = { x with peer_ended := true } ⦄ :=
  read_end_spec W R f h₁ h₂ h₃ h₄ y a ha hy b e (h₅.imp_right fun t => ⟨t, nb, pre⟩)

end Refine.Nunatak.Engine.Exchange
