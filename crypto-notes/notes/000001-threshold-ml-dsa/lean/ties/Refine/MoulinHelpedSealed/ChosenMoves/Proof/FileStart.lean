import Refine.MoulinHelped.Proof.Short.Online
import Refine.MoulinHelped.Proof.Committee.Small
import Refine.MoulinHelpedSealed.Layer.Proof.Wrap
import Refine.MoulinHelped.Proof.Task.Places
import Refine.MoulinHelped.Proof.Task.Spec
import Refine.MoulinHelped.Proof.Labels
import Refine.MoulinHelped.Proof.Key.LateShare
import Rust.MoulinHelpedFile.Funs
open Common MoulinMajority MoulinHelped
/-! # The call that signs a key file -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {H : Here G} {keep : OutputShares} {p : ReadyBatch} {b : sign.Batch}

theorem file_free (h : ReadyAs role pub b H keep p) (nb : Slice U8) (c : Bool) :
    key_file.spend_loop0 ⟨0#usize, nb.len⟩ b nb c ⦃ r => r.1 = b ∧
      (r.2 = true ↔ c = true ∧ (nats nb.val).Pairwise (· < ·) ∧ ∀ τ ∈ nats nb.val, p.image τ ≠ none) ⦄ := by
  let f (i : ℕ) := (nats nb.val).getD i 0
  let P (i : ℕ) := (i = 0 ∨ f (i - 1) < f i) ∧ p.image (f i) ≠ none
  have fa (i : ℕ) (hi : i < nb.val.length) : f i = nb.val[i].val := by simp [f, nats, hi]
  unfold key_file.spend_loop0
  refine index_loop _ (fun k (x : Bool) => x = true ↔ c = true ∧ ∀ j < k, P j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e hx
    replace hi : i.val < nb.val.length := by simpa using hi
    suffices key_file.spend_loop0.body b nb it x ⦃ r => ∃ x', r = .cont (it', x') ∧ (x' = true ↔ x = true ∧ P i.val) ⦄ by
      refine spec_mono this ?_
      rintro _ ⟨x', rfl, e'⟩
      refine ⟨x', rfl, ?_⟩
      rw [e', hx, Nat.forall_lt_succ_right, and_assoc]
    simp only [key_file.spend_loop0.body, e, bind_tc_ok, Std.lift]
    step as ⟨n, en⟩
    replace en : n.val = f i.val := by rw [fa _ hi, en]
    refine spec_bind (Pₘ := fun y : Bool => y = true ↔ p.image (f i.val) ≠ none) ?_ fun y hy => ?_
    · split <;> rename_i w
      · have w' : n.val < b.attempts.val.length := by scalar_tac
        step as ⟨v, ev⟩
        replace ev : v.val = n.val := by rw [en, fa _ hi, ev]
        have cv : (UScalar.cast .Usize v).val = n.val := by scalar_tac
        step as ⟨o, eo⟩
        have ha := h.attempts n w'
        rw [show b.attempts.val[n.val] = o by rw [eo]; simp only [cv], en] at ha
        generalize p.image (f i.val) = z at ha ⊢
        cases ha <;> simp
      · exact (spec_ok _).2 (by simpa using by_contra fun u => w (by have := (h.low u).1; scalar_tac))
    cases x
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    rw [if_pos rfl]
    split <;> rename_i z
    · exact (spec_ok _).2 ⟨_, rfl, hy.trans ⟨fun u => ⟨rfl, .inl (by scalar_tac), u⟩, fun u => u.2.2⟩⟩
    · have : i.val ≠ 0 := fun u => z (by scalar_tac)
      step as ⟨j, ej⟩
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      replace eu : u.val = f (i.val - 1) := by rw [fa _ (by omega), eu]; simp only [ej]
      replace ew : w.val = f i.val := by rw [fa _ hi, ew]
      split <;> rename_i c'
      · exact (spec_ok _).2 ⟨_, rfl, hy.trans ⟨fun v => ⟨.inr (by scalar_tac), v⟩, fun v => v.2⟩⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff, P]; rintro ⟨a | a, -⟩ <;> scalar_tac⟩
  · rintro it it' x e hx
    simp only [key_file.spend_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, hx.trans (and_congr_right fun _ => ?_)⟩
    have g (j : ℕ) (hj : j < (nats nb.val).length) : (nats nb.val)[j] = f j := (List.getD_eq_getElem _ _ hj).symm
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem, List.forall_mem_iff_getElem, show nb.len.val = (nats nb.val).length by simp]
    refine ⟨fun a => ⟨fun j hj => ?_, fun j hj => g j hj ▸ (a j hj).2⟩, fun ⟨a, c⟩ j u => ⟨?_, g j u ▸ c j u⟩⟩
    · rw [g, g]; exact (a (j + 1) hj).1.resolve_left (by omega)
    · rcases j with _ | j
      · exact .inl rfl
      · have := a j u
        rw [g, g] at this; exact .inr this
theorem file_move (h : ReadyAs role pub b H keep p) (nb : Slice U8) {ts} (e : nats nb.val = ts) (ha : Asked ts) (hl : ∀ τ ∈ ts, p.image τ ≠ none) :
    key_file.spend_loop1 ⟨0#usize, nb.len⟩ b nb (alloc.vec.Vec.new _) ⦃ r => r.1.ch = b.ch ∧ r.1.key = b.key ∧ r.1.extra = b.extra ∧
      ReadyAs role pub r.1 H keep (less p ts) ∧ LiveIs role keep pub (imageIn p ts) r.2.val ts ⦄ := by
  have ln : nb.val.length = ts.length := by rw [← e]; simp
  have h32 := ha.le
  unfold key_file.spend_loop1
  refine index_loop _ (fun k (x : sign.Batch × alloc.vec.Vec (Option sign.Attempt)) => x.1.ch = b.ch ∧ x.1.key = b.key ∧ x.1.extra = b.extra ∧
    ReadyAs role pub x.1 H keep (less p (ts.take k)) ∧ LiveIs role keep pub (imageIn p ts) x.2.val (ts.take k)) _ _ _ _
    (by simp) ⟨rfl, rfl, rfl, by simpa [less] using h, by simp [LiveIs]⟩ ?_ ?_
  · rintro i it it' ⟨x, live⟩ hi en ⟨e1, e2, e0, hx, hv⟩
    dsimp only at e1 e2 e0 hx hv
    replace hi : i.val < nb.val.length := by simpa using hi
    have hk : i.val < ts.length := by omega
    have ll : live.val.length ≤ 32 := by rw [hv.length_eq, List.length_take]; omega
    simp only [key_file.spend_loop1.body, en, bind_tc_ok]
    step as ⟨n, e3⟩
    replace e3 : n.val = ts[i.val] := by subst e; simp [nats, e3]
    have cn : (UScalar.cast .Usize n).val = ts[i.val] := by scalar_tac
    have fresh : ts[i.val] ∉ ts.take i.val := fun u => by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem u
      rw [List.getElem_take, ha.nodup.getElem_inj_iff] at ej
      simp at hj; omega
    have mem := List.getElem_mem hk
    have im : (less p (ts.take i.val)).image ts[i.val] = p.image ts[i.val] := if_neg fresh
    have lt := (hx.low (im ▸ hl _ mem)).1
    have at' := hx.attempts _ lt
    simp only [Std.lift, bind_tc_ok]
    step as ⟨o, back, eo, eb⟩
    rw [show x.attempts.val[ts[i.val]] = o by rw [eo]; simp only [cn], im] at at'
    step as ⟨live', el⟩
    have t1 : ts.take (i.val + 1) = ts.take i.val ++ [ts[i.val]] := List.take_succ_eq_append_getElem hk
    refine ⟨_, rfl, e1, e2, e0, ⟨⟨hx.ch, hx.task, hx.past, hx.keyed, hx.key, hx.table, hx.params, hx.difference, hx.gram, hx.s1⟩,
      by simpa [eb] using hx.count, fun τ u => ?_, fun τ u => ?_⟩, ?_⟩
    · have := hx.beyond τ u
      simp only [less, t1, List.mem_append] at this ⊢
      split_ifs at this ⊢ <;> simp_all
    · simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set, cn, less, t1, List.mem_append, List.mem_singleton]
      split <;> rename_i c
      · rw [if_pos (.inr c.symm)]; exact .none
      · have := hx.attempts τ (by simpa [eb] using u)
        simp only [less] at this
        rw [if_congr (or_iff_left (Ne.symm c)) rfl rfl]; exact this
    · rw [el, t1]
      refine List.rel_append hv (.cons ?_ .nil)
      obtain ⟨z, ez⟩ := Option.ne_none_iff_exists'.1 (hl _ mem)
      rw [ez] at at'
      cases at' with
      | some u => exact ⟨_, rfl, by rw [imageIn, if_pos mem, ez]; exact u⟩
  · rintro it it' ⟨x, live⟩ en ⟨e1, e2, e0, hx, hv⟩
    simp only [key_file.spend_loop1.body, en, bind_tc_ok]
    rw [show nb.len.val = ts.length by simpa using ln, List.take_length] at hx hv
    exact (spec_ok _).2 ⟨_, rfl, e1, e2, e0, hx, hv⟩
/-- The attempts rise and are left. -/
def Free (p : ReadyBatch) (ts : List ℕ) : Prop := ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none
theorem Free.asked {ts} (a : Free p ts) (h : ReadyAs role pub b H keep p) : Asked ts := ⟨a.1, a.2.1, fun τ hτ => (h.low (a.2.2 τ hτ)).2⟩
/-- The attempts leave the batch, if they rise and are left. -/
theorem file_spend (h : ReadyAs role pub b H keep p) (nb m : Slice U8) (ln : nb.val.length < 2 ^ 60) {kind : Slice U8} {k : Fin 256} (hk : bytes kind.val = [k]) :
    key_file.spend (X := X.ext) b nb m kind ⦃ r => let ts := nats nb.val
      (Free p ts → ∃ s, r.1 = .Ok s ∧ r.2.key = b.key ∧ ReadyAs role pub r.2 H keep (less p ts) ∧ LiveIs role keep pub (imageIn p ts) s.live.val ts ∧
        ChannelIs role false 0 s.ch (opened X H p.maskedKey ts (bytes m.val) k) ∧ nats s.numbers.val = ts ∧ r.2.ch = b.ch ∧ r.2.extra = b.extra) ∧
      (¬ Free p ts → r = (.Err .Task, b)) ⦄ := by
  have mx : Usize.max = 2 ^ 64 - 1 := h.ch.group.sound.max
  unfold key_file.spend
  simp only [Std.lift, bind_tc_ok, LawfulMonad.bind_assoc, h.numbered, req_true, try_ok]
  refine spec_bind (core.slice.Slice.is_empty_spec nb) fun z hz => spec_bind (file_free h nb _) ?_
  rintro ⟨b0, free⟩ ⟨e0, hf⟩
  obtain rfl : b = b0 := e0.symm
  have zn : (decide ¬ z = true) = true ↔ nats nb.val ≠ [] := by simp [hz, nats, List.length_eq_zero_iff]
  rw [zn] at hf
  cases free
  · simp only [req_false, try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨fun a => absurd (hf.2 a) nofun, fun _ => rfl⟩
  have a : Free p (nats nb.val) := hf.1 rfl
  simp only [req_true, try_ok, bind_tc_ok, uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine spec_bind (file_move h nb rfl (a.asked h) a.2.2) ?_
  rintro ⟨b', live⟩ ⟨e1, e2, e0, hb', hl⟩
  dsimp only at e1 e2 e0 hb' hl
  simp only [uncurry_apply_pair, LawfulMonad.bind_assoc, bind_tc_ok]
  refine spec_bind (counted_eq nb (by omega)) fun cv ecv => ?_
  refine spec_bind (branch_kind (X := X) hb'.ch (by have := h.past; show H.l.n ≠ 0; omega) _ m hk) fun c ⟨hc₀, _⟩ => ?_
  refine spec_bind (to_vec_spec nb) fun nv env => spec_bind (Fips.mu_spec (X := X.core) hb'.key m) fun _ _ => (spec_ok _).2 ⟨fun _ => ⟨_, rfl, e2, hb', hl, hc₀.congr rfl rfl rfl rfl ?_ rfl rfl fun _ => rfl, by show nats nv.val = _; rw [env], e1, e0⟩, fun u => absurd a u⟩
  rw [Gate.deref_val, ecv]; rfl
theorem file_guards {Gd : ℕ → moulin_helped.deposit.Guard → Prop} (nb : Slice U8) {ts} (es : nats nb.val = ts) (ha : Asked ts) (v : alloc.vec.Vec (Option moulin_helped.deposit.Guard))
    (hv : ∀ τ ∈ ts, ∃ g, v.val[τ]? = some (some g) ∧ Gd τ g) :
    moulin_helped.deposit.Ready.filed_loop ⟨0#usize, nb.len⟩ v nb (alloc.vec.Vec.new _) ⦃ r => r.1.val.length = v.val.length ∧
      (∀ τ ∉ ts, r.1.val[τ]? = v.val[τ]?) ∧ List.Forall₂ (fun o τ => ∃ g, o = some g ∧ Gd τ g) r.2.val ts ⦄ := by
  have ln : nb.val.length = ts.length := by rw [← es]; simp
  have h32 := ha.le
  unfold moulin_helped.deposit.Ready.filed_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec (Option moulin_helped.deposit.Guard) × alloc.vec.Vec (Option moulin_helped.deposit.Guard)) => x.1.val.length = v.val.length ∧
    (∀ τ ∉ ts.take k, x.1.val[τ]? = v.val[τ]?) ∧ List.Forall₂ (fun o τ => ∃ g, o = some g ∧ Gd τ g) x.2.val (ts.take k)) _ _ _ _
    (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, out⟩ hi en ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    replace hi : i.val < ts.length := by simpa [ln] using hi
    have lo : out.val.length ≤ 32 := by rw [e3.length_eq, List.length_take]; omega
    have fresh : ts[i.val] ∉ ts.take i.val := fun u => by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem u
      rw [List.getElem_take, ha.nodup.getElem_inj_iff] at ej
      simp at hj; omega
    obtain ⟨g, eg, hg⟩ := hv _ (List.getElem_mem hi)
    rw [← e2 _ fresh] at eg
    obtain ⟨lt, eg⟩ := List.getElem?_eq_some_iff.1 eg
    simp only [moulin_helped.deposit.Ready.filed_loop.body, en, bind_tc_ok]
    step as ⟨n, e4⟩
    replace e4 : n.val = ts[i.val] := by subst es; simp [nats, e4]
    have cn : (UScalar.cast .Usize n).val = ts[i.val] := by scalar_tac
    simp only [Std.lift, bind_tc_ok]
    step as ⟨o, back, eo, eb⟩
    step as ⟨out', el⟩
    rw [List.take_succ_eq_append_getElem hi]
    refine ⟨_, rfl, by simp [eb, e1], fun τ u => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or] at u
      simp only [eb, alloc.vec.Vec.set_val_eq, cn]
      rw [List.getElem?_set_ne (Ne.symm u.2), e2 _ u.1]
    · rw [el]; exact List.rel_append e3 (.cons ⟨g, by rw [eo, ← eg]; simp only [cn], hg⟩ .nil)
  · rintro it it' ⟨x, out⟩ en h
    simp only [moulin_helped.deposit.Ready.filed_loop.body, en, bind_tc_ok]
    rw [show nb.len.val = ts.length by simpa using ln, List.take_length] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The report on a sharing. -/
def reportOf (X : Tables) (y view : Bytes) (key : KeyInfo) (old : Bytes) : Bytes :=
  encode [List.ofFn (X.hashOf "cohort" [y]), view, List.ofFn key.rho, MoulinHelped.pack [(true, 1536)] (ofQ (nth key.t)), text "moulin-h-1", old]
theorem report_spec (hG : Laid G) (hw : System.Platform.numBits = 64) {on : committee.Shared} {view key y} (h : SharedIs (G := G) X on view key y) (old : Slice U8) (hl : old.val.length < 2 ^ 60) :
    key_file.report (X := X.ext) on old ⦃ r => bytes r.val = reportOf X y view key (bytes old.val) ⦄ := by
  have := usize_big
  have mx : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
  unfold key_file.report
  simp only [fips.PublicKey.impl.matrix, fips.Matrix.impl.rho, fips.PublicKey.impl.t, committee.Committee.impl.form, Std.lift, bind_tc_ok, Moulin.secret_deref]
  refine spec_bind (Bits.write_q (n := 6 * 256) (below_holdsQ.1 (by simpa using h.2.2.2.1)) (by omega)) fun v hv => ?_
  refine spec_bind ((h.2.1.indexed hG).hash_spec X) fun d hd => ?_
  have e : parts (Array.to_slice (Array.make 6#usize [Array.to_slice d, Array.to_slice on.name, Array.to_slice on.key.matrix.rho, v.deref, on.committee.form.version.deref, old])).val =
      [List.ofFn (X.hashOf "cohort" [y]), view, List.ofFn key.rho, MoulinHelped.pack [(true, 1536)] (ofQ (nth key.t)), text "moulin-h-1", bytes old.val] := by
    have er : bytes on.key.matrix.rho.val = List.ofFn key.rho := by rw [← h.2.2.1.1]; exact (ofFn_fixed 32 _ (by simp)).symm
    rw [← er]; simp [parts, Array.make, hd, hv, h.1, h.2.1.2.2.2.1.2.2.2.1, bytes_arr64]
  have lv : view.length = 64 := by rw [← h.1]; simp
  have lp : (MoulinHelped.pack [(true, 1536)] (ofQ (nth key.t))).length = 4416 := by rw [Byte.pack_length]; rfl
  have lt : (text "moulin-h-1").length = 10 := rfl
  refine spec_bind (encode_spec' _ (by
    rw [e]; simp only [Code.short_cons, lv, lp, lt, List.length_ofFn, bytes_length]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, Code.short_nil⟩) (by
    rw [e]; simp only [Code.roomOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lv, lp, lt, List.length_ofFn, bytes_length]; omega)) fun w ew => ?_
  refine spec_mono (to_vec_spec _) fun r er => ?_
  rw [er, Gate.deref_val, ew, e, reportOf]
theorem message_spec (y : Slice U8) : key_file.message (X := X.ext) y ⦃ r => bytes r.val = 255 :: List.ofFn (X.hashOf "holds" [bytes y.val]) ⦄ := by
  have := usize_big
  have a : Labels key_file.HOLDS "holds" := by unfold key_file.HOLDS; exact names_toStr _ _
  unfold key_file.message
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun v hv => spec_bind (X.hash_spec a _) fun d hd => spec_mono (extend_spec _ _ (by simp [hv]; omega)) fun r e => ?_
  rw [e, bytes_append, hv, hd]; simp [parts, Array.make, bytes_arr64]; rfl
theorem arrays_ne {N : Usize} (a b : Array U8 N) :
    core.cmp.impls.PartialEqShared.ne (moulin_helped.Array.Insts.CoreCmpPartialEqArray N core.cmp.PartialEqU8) a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.impls.PartialEqShared.ne, core.array.equality.PartialEqArray.ne, Rust.array_eq]
theorem values_ne (a b : Slice field.Fq) : core.cmp.impls.PartialEqShared.ne
    (moulin_helped.Slice.Insts.CoreCmpPartialEqSlice field.Fq.Insts.CoreCmpPartialEqFq) a b = ok (decide (a.val ≠ b.val)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec field.Fq.Insts.CoreCmpPartialEqFq a b
    fun x y => by simp [core.cmp.PartialEq.ne.default, field.Fq.Insts.CoreCmpPartialEqFq.eq])
  have : r = decide (a.val = b.val) := Bool.eq_iff_iff.2 (h.trans ((Slice.eq_iff a b).trans decide_eq_true_iff.symm))
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, e, this]
/-- The test of the names, after the test of the key and of the count of holders. -/
theorem names_eq (r : moulin_helped.deposit.Ready) (on : committee.Shared) (d : Array U8 64#usize) : (do
    let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) d ()
    let (v, v1) := r.named
    let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    if b1 then do
      let s2 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) on.name ()
      let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v1 ()
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 s3
    else ok false) = ok (decide (bytes d.val = bytes r.named.1.val ∧ bytes on.name.val = bytes r.named.2.val)) := by
  obtain ⟨u, v⟩ := r.named
  have ix {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
  have iv (a : alloc.vec.Vec U8) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) a () = ok a.slice := rfl
  simp only [ix, iv, bind_tc_ok, Rust.slice_eq, bytes_inj, uncurry_apply_pair]
  show (if decide (d.to_slice.val = u.val) = true then ok (decide (on.name.to_slice.val = v.val)) else ok false) = _
  by_cases c : d.val = u.val <;> simp [c]
/-- The request of the coordinator. -/
theorem file_request_spec (hG : Laid G) (hw : System.Platform.numBits = 64) {on : committee.Shared} {view key y} (h : SharedIs (G := G) X on view key y)
    (r : moulin_helped.deposit.Ready) (nb old : Slice U8) (ln : nb.val.length < 2 ^ 60) (ho : old.val.length < 2 ^ 60) (k : U8) :
    moulin_helped.deposit.Ready.file_request (X := X.ext) r nb on old k ⦃ q => bytes q.val = encode [bytes r.batch.ch.session.val, counted (nats nb.val),
      255 :: List.ofFn (X.hashOf "holds" [reportOf X y view key (bytes old.val)]), [byte k]] ⦄ := by
  have mx : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
  unfold moulin_helped.deposit.Ready.file_request
  refine spec_bind (report_spec hG hw h old ho) fun v ev => spec_bind (message_spec (X := X) _) fun m em => ?_
  rw [Gate.deref_val, ev] at em
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (request_raw mx r.batch nb m.deref (by rw [Gate.deref_val, ← bytes_length, em]; simp) ln (kind_bytes k)) fun q e => ?_
  rw [e, Gate.deref_val, em]
/-- The call returns on each request, and gives the attempts of the request that the coordinator forms. -/
theorem asked_spec (hG : Laid G) (hw : System.Platform.numBits = 64) {on : committee.Shared} {view key y} (h : SharedIs (G := G) X on view key y)
    (r : moulin_helped.deposit.Ready) (request old : Slice U8) (lr : request.val.length < 2 ^ 60) (ho : old.val.length < 2 ^ 60) (k : U8) :
    moulin_helped.deposit.Ready.asked (X := X.ext) r request on old k ⦃ z => (z = .Err .Task ∨ ∃ v, z = .Ok v) ∧
      ∀ nb : Slice U8, bytes request.val = encode [bytes r.batch.ch.session.val, counted (nats nb.val),
        255 :: List.ofFn (X.hashOf "holds" [reportOf X y view key (bytes old.val)]), [byte k]] → ∃ v, z = .Ok v ∧ v.deref = nb ⦄ := by
  generalize em : (255 :: List.ofFn (X.hashOf "holds" [reportOf X y view key (bytes old.val)]) : Bytes) = m
  have short {x : Bytes} (e : bytes request.val = encode [bytes r.batch.ch.session.val, x, m, [byte k]]) : Code.ShortParts [bytes r.batch.ch.session.val, x, m, [byte k]] :=
    Code.short_of_length (by rw [← e, bytes_length]; omega)
  unfold moulin_helped.deposit.Ready.asked
  refine spec_bind (spans_spec request 4#usize) fun o ho' => ?_
  cases o with
  | none => exact (spec_ok _).2 ⟨.inl rfl, fun nb e => absurd e.symm (ho' _ (short e) rfl)⟩
  | some l =>
  obtain ⟨q, h1, h2, h3, h4⟩ := ho'
  refine Code.vec_part_bind h1 1#usize (by rw [show q.length = 4 from h3]; decide) fun s es => ?_
  have ls : s.val.length < 2 ^ 60 := by
    obtain ⟨a1, a2, a3⟩ := h1.get 1 (by rw [h1.length, show q.length = 4 from h3]; decide)
    rw [← bytes_length, es]
    show (q.getD 1 []).length < _
    rw [← a3, Code.between_length a2]; rw [bytes_length] at a2; omega
  have part {nb : Slice U8} (e : bytes request.val = encode [bytes r.batch.ch.session.val, counted (nats nb.val), m, [byte k]]) :
      s.val ≠ [] ∧ s.val.drop 1 = nb.val := by
    have : bytes s.val = counted (nats nb.val) := by rw [es, Code.encode_inj h2 (short e) (h4.trans e)]; rfl
    rw [counted_nats] at this
    refine ⟨fun c => (by rw [c] at this; cases this), bytes_inj.1 ?_⟩
    rw [bytes_drop, this]; rfl
  refine spec_bind (core.slice.Slice.is_empty_spec s) fun z hz => ?_
  by_cases c : s.val = []
  · obtain rfl : z = true := by simp [hz, c]
    simp only [not_true_eq_false, decide_false, req_false, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨.inl rfl, fun nb e => absurd c (part e).1⟩
  obtain rfl : z = false := Bool.eq_false_iff.2 fun u => c (List.length_eq_zero_iff.1 (hz ▸ u))
  have l1 : 1 ≤ s.val.length := List.length_pos_iff.2 c
  simp only [Bool.false_eq_true, not_false_eq_true, decide_true, req_true, try_ok, bind_tc_ok]
  step as ⟨s1, e1⟩
  refine spec_bind (file_request_spec hG hw h r s1 old (by rw [e1]; simp; omega) ho k) fun v ev => ?_
  rw [vec_eq, bind_tc_ok, ev, em]
  by_cases u : encode [bytes r.batch.ch.session.val, counted (nats s1.val), m, [byte k]] = bytes request.val
  · simp only [u, decide_true, req_true, try_ok, bind_tc_ok]
    step as ⟨s2, e2⟩
    refine spec_bind (to_vec_spec s2) fun w ew => (spec_ok _).2 ⟨.inr ⟨_, rfl⟩, fun nb e => ⟨_, rfl, Slice.ext _ _ ?_⟩⟩
    rw [Gate.deref_val, ew, e2]; exact (part e).2
  · simp only [u, decide_false, req_false, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨.inl rfl, fun nb e => absurd (by rw [e, e1, (part e).2]) u⟩
variable {r : moulin_helped.deposit.Ready} {share : committee.Share} {i : Party G} {key : KeyInfo} {y : Bytes} {x : Stored} {t : MoulinHelped.Task G}
/-- The first two tests of the call, on a batch of the committee of the share. c says if the keys of the share are those of the batch. -/
theorem own_file (hG : Laid G) (hs : ShareIs X share i key y x) (hg : GroupIs r.batch.ch.group t) {S K} (et : t = .batch S key K) (nb old : Slice U8) :
    ∃ (ks : alloc.vec.Vec U8) (c : Bool), (∀ j, KeysIn ks.val t j fun i => x.keys (G.point i)) ∧
      (c = true ↔ bytes ks.val = bytes (show alloc.vec.Vec U8 from r.batch.ch.pair_keys).val) ∧
      moulin_helped.deposit.Ready.sign_own_file (X := X.ext) r nb share old =
        if c then moulin_helped.deposit.Ready.asked (X := X.ext) r nb share.public old moulin_helped.deposit.SHORT >>= fun
          | .Ok v => moulin_helped.deposit.Ready.filed (X := X.ext) r v.deref share.public old | .Err a => ok (.Err a, r) else ok (.Err .Task, r) := by
  have T := hg.sound
  have cm : t.committee = key.committee := by rw [et]; rfl
  have rc : t.receivers = ∅ := by rw [et]; rfl
  obtain ⟨_, ew, hw⟩ := spec_imp_exists (Own.whole_spec share (Own.ShareIs.whole X hG hs).2)
  obtain rfl := hw.2 (Own.ShareIs.whole X hG hs).1
  obtain ⟨a, ea, ha⟩ := spec_imp_exists ((hs.shared.2.1.indexed hG).admits_spec r.batch.ch.group.old.deref)
  have e : nats r.batch.ch.group.old.deref.val = _ := (congrArg nats (deref_val _)).trans hg.old
  have big : G.threshold key.committee ≤ t.parties.card := by
    have := T.task.2.2.1
    subst et
    exact (this.2.1.ge.trans (Finset.card_le_card this.2.2)).trans Finset.card_image_le
  obtain rfl : a = true := ha.2 ⟨e ▸ sorted_points hG.ok T.task.1, by
    have l := congrArg List.length e; rw [nats_length, List.length_map, Task.partyList, Finset.length_sort] at l; exact l ▸ big, e ▸ cm ▸ hG.points_le T.task.1⟩
  obtain ⟨ks, ek, hk⟩ := spec_imp_exists (placed_spec X hG hs hg cm)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (same_spec (alloc.vec.Vec.deref (show alloc.vec.Vec U8 from ks)) (alloc.vec.Vec.deref (show alloc.vec.Vec U8 from r.batch.ch.pair_keys)))
  refine ⟨ks, c, hk _ (fun _ _ => rfl) (by simp [rc]), by rw [hc, Gate.deref_val, Gate.deref_val], ?_⟩
  unfold moulin_helped.deposit.Ready.sign_own_file
  simp only [ew, ea, ek, if_true, bind_tc_ok, uncurry_apply_pair, req_true, try_ok, Moulin.secret_deref]
  erw [ec]
  cases c <;> simp only [req_true, req_false, try_ok, try_err, try_back, bind_tc_ok, if_true, Bool.false_eq_true, if_false]
  refine congrArg _ (funext fun z => ?_)
  cases z <;> simp only [try_ok, try_err, try_back, bind_tc_ok]
/-- With no guard the call refuses. -/
theorem filed_bare (h : r.guards.val = []) (nb old : Slice U8) (on) : moulin_helped.deposit.Ready.filed (X := X.ext) r nb on old = ok (.Err .Task, r) := by
  unfold moulin_helped.deposit.Ready.filed
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, h, List.isEmpty_nil, if_true, req_false, try_err, try_back]
theorem file_bare (hG : Laid G) (hs : ShareIs X share i key y x) (hg : GroupIs r.batch.ch.group t) {S K} (et : t = .batch S key K) (h : r.guards.val = []) (nb old : Slice U8)
    (ln : nb.val.length < 2 ^ 60) (ho : old.val.length < 2 ^ 60) :
    moulin_helped.deposit.Ready.sign_own_file (X := X.ext) r nb share old = ok (.Err .Task, r) := by
  obtain ⟨_, c, -, -, e⟩ := own_file hG hs hg et nb old
  obtain ⟨z, ez, ⟨rfl | ⟨v, rfl⟩, -⟩⟩ := spec_imp_exists (asked_spec hG hg.sound.wide hs.shared r nb old ln ho moulin_helped.deposit.SHORT) <;>
    simp only [e, ez, bind_tc_ok, filed_bare h, ite_self]
open Refine.Helped.Short (GuardIs Signer ShortAt sentAs placeAs) in
/-- At a signer, on the share of the batch, the call starts four rounds on the string of the report. -/
theorem file_sign (hG : Laid G) {o} (h : ReadyIn .live pub (GuardIs H.l.task o) r H keep p) (hb : Signer .live r H keep o p) (hd : r.guards.val ≠ [])
    (hs : ShareIs X share H.l.party p.key y x)
    (keys : ∀ i ∈ H.l.task.parties, i ≠ H.l.party → H.keys i = x.keys (G.point i)) (mine : H.keys H.l.party = []) (zero : x.keys (G.point H.l.party) = List.replicate 64 0)
    (named : bytes r.named.1.val = List.ofFn (X.hashOf "cohort" [y]) ∧ bytes r.named.2.val = x.view)
    (request nb old : Slice U8) (ho : old.val.length < 2 ^ 60) (ln : nb.val.length < 2 ^ 60) (lr : request.val.length < 2 ^ 60)
    (asks : bytes request.val = encode [bytes r.batch.ch.session.val, counted (nats nb.val), 255 :: List.ofFn (X.hashOf "holds" [reportOf X y x.view p.key (bytes old.val)]), [1]]) :
    moulin_helped.deposit.Ready.sign_own_file (X := X.ext) r request share old ⦃ z => let ts := nats nb.val
      let m := 255 :: List.ofFn (X.hashOf "holds" [reportOf X y x.view p.key (bytes old.val)])
      (Free p ts → let H' := sentAs X .live o (opened X H p.maskedKey ts m 1) (Short.first p ts)
        ∃ s v, z.1 = .Ok (s, v) ∧ bytes v.val = sentAt X .live H' H'.l.last ∧ ReadyIn .live pub (GuardIs H.l.task o) z.2 H keep (less p ts) ∧ Same z.2 r ∧
          ShortAt X .live pub H keep o p ts (muAt X p m) 0 0 s H' (Short.after1 H.l.task (placeAs .live H) p ts (muAt X p m))) ∧
      (¬ Free p ts → z = (.Err .Task, r)) ⦄ := by
  have hg : GroupIs r.batch.ch.group H.l.task := h.batch.ch.group
  have T := hg.sound
  obtain ⟨S, K, Z, et⟩ := h.batch.task
  have rc : H.l.task.receivers = ∅ := by rw [et]; rfl
  obtain ⟨ks, c, hk, hc, e⟩ := own_file hG hs hg et request old
  have sized (n) : x.keys n ≠ [] := fun u => by have := hs.sized n; rw [u] at this; cases this
  obtain ⟨k₁, k₂⟩ := (if_pos rfl).mp h.batch.ch.keys
  obtain rfl : c = true := hc.2 (by
    rw [Key.flat_blocks 64 (partyList H.l.task).length (bytes ks.val) (by rw [bytes_length]; exact (hk H.l.party).1),
      Key.flat_blocks 64 (partyList H.l.task).length (bytes (show alloc.vec.Vec U8 from r.batch.ch.pair_keys).val) (by rw [bytes_length]; exact k₁)]
    refine List.flatMap_congr fun n hn => ?_
    have lt := List.mem_range.1 hn
    have mj := List.getElem_mem lt
    rw [← T.placeOf_at lt]
    generalize (partyList H.l.task)[n] = j at mj
    have mp : j ∈ H.l.task.parties := (mem_partiesOf.1 mj).resolve_right (by simp [rc])
    obtain ⟨o, -, no⟩ := Finset.exists_mem_ne (s := H.l.task.parties) (by
      have lo := (hs.shared.2.1.indexed hG).low
      have := T.task.2.2.1
      rw [et] at this ⊢
      have := (this.2.1.ge.trans (Finset.card_le_card this.2.2)).trans Finset.card_image_le
      show 1 < S.card
      omega) j
    rw [(hk o).2 j mj no.symm (sized _)]
    by_cases u : j = H.l.party
    · rw [u]; exact zero.trans (h.batch.ch.own rfl mine).symm
    · exact ((k₂ j mj u (by show H.keys j ≠ []; rw [keys j mp u]; exact sized _)).trans (keys j mp u)).symm)
  have one : byte moulin_helped.deposit.SHORT = 1 := by unfold moulin_helped.deposit.SHORT; rfl
  obtain ⟨_, ez, -, yes⟩ := spec_imp_exists (asked_spec hG T.wide hs.shared r request old lr ho moulin_helped.deposit.SHORT)
  obtain ⟨v₀, rfl, rfl⟩ := yes nb (one ▸ asks)
  rw [e, if_pos rfl, ez, bind_tc_ok]
  dsimp only
  generalize v₀.deref = nb at *
  unfold moulin_helped.deposit.Ready.filed
  have kb : share.public.key.bytes = r.batch.key.bytes := by
    have := hs.shared.2.2.2.2.trans h.batch.key.2.2.symm
    exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun a b e => UScalar.eq_of_val_eq (congrArg Fin.val e)) this)
  have kt : share.public.key.t.deref.val = r.batch.key.t.deref.val := by
    rw [Gate.deref_val, Gate.deref_val]
    exact List.map_injective_iff.2 (fun a b e => UScalar.eq_of_val_eq e) (hs.shared.2.2.2.1.trans h.batch.key.2.1.symm)
  have serves : moulin_helped.deposit.Ready.serves (X := X.ext) r share.public = ok true := by
    have wide := h.batch.toLoaded.wide; have top := r.batch.ch.group.old.property
    obtain ⟨i, ei, -⟩ := spec_imp_exists (Usize.add_spec (x := r.batch.ch.group.f) (y := 1#usize) (by scalar_tac))
    obtain ⟨_, ed, rfl⟩ := spec_imp_exists ((hs.shared.2.1.indexed hG).hash_spec X)
    unfold moulin_helped.deposit.Ready.serves
    simp only [fips.PublicKey.impl.bytes, fips.PublicKey.impl.t, bind_tc_ok, kb, arrays_ne, values_ne, kt, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, ei, ed]
    split
    · rfl
    · exact (names_eq r _ _).trans (congrArg ok (decide_eq_true ⟨(bytes_arr64 _).trans named.1.symm, hs.shared.1.trans named.2.symm⟩))
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, List.isEmpty_iff, hd, if_false, serves, req_true, try_ok]
  refine spec_bind (report_spec hG T.wide hs.shared old ho) fun v ev => spec_bind (message_spec (X := X) _) fun m em => ?_
  rw [Gate.deref_val, ev] at em
  rw [← em, ← Gate.deref_val m]
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (file_spend (X := X) h.batch nb m.deref ln (kind_bytes moulin_helped.deposit.SHORT)) ?_
  rintro ⟨z, b'⟩ ⟨yes, no⟩
  rw [one] at yes
  by_cases a : Free p (nats nb.val)
  swap
  · cases no a
    simp only [try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨fun u => absurd u a, fun _ => rfl⟩
  obtain ⟨s, rfl, ek, hb', hl, hc', es, ec, ex⟩ := yes a
  replace ex (u : Role.live = .live) : alloc.vec.Vec.val b'.extra.1 = [] ∧ alloc.vec.Vec.val b'.extra.2 = [] := (show b'.extra = _ from ex) ▸ h.extra u
  have ask := a.asked h.batch
  obtain ⟨g1, g2⟩ := h.guards.resolve_left hd
  simp only [try_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (file_guards (Gd := GuardIs H.l.task o) nb rfl ask r.guards fun τ u => g2 τ (a.2.2 τ u)) ?_
  rintro ⟨w, gs⟩ ⟨l1, l2, l3⟩
  have rd : ReadyIn .live pub (GuardIs H.l.task o) { r with batch := b', guards := w } H keep (less p (nats nb.val)) := ⟨hb', h.live, .inr ⟨l1.trans g1, fun τ u => by
    have : τ ∉ nats nb.val := fun c => u (if_pos c)
    rw [show w.val[τ]? = _ from l2 τ this]; exact g2 τ fun c => u ((if_neg this).trans c)⟩, ex⟩
  have sm : Same { r with batch := b', guards := w } r := ⟨rfl, rfl, rfl, by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]; exact l1 ▸ .rfl, ek, ec, rfl⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (Short.start_spec (p := p) (H := opened X H p.maskedKey (nats nb.val) (bytes m.deref.val) 1) (hb.same sm (hb'.toLoaded.of_eq rfl rfl rfl) h.live) ask
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl⟩ hc' hl l3 es (counted_back _ ask.low) rfl m.deref) fun q hq => (spec_ok _).2 ⟨fun _ => ⟨_, _, rfl, hq.1, rd, sm, hq.2⟩, fun u => absurd a u⟩

/-! ## What the calls on a batch keep -/
open Refine.HelpedLayer (of_bind)
theorem spend_kept {y m k z r'} (h : moulin_helped.deposit.Ready.spend (X := X.ext) r y m k = ok (z, r')) : r'.dropped = r.dropped ∧ r'.named = r.named := by
  unfold moulin_helped.deposit.Ready.spend at h
  repeat' first | (cases Result.ok_injective h; exact ⟨rfl, rfl⟩) | (obtain ⟨_, -, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem signing_kept {y m z r'} (h : moulin_helped.deposit.Ready.signing (X := X.ext) r y m = ok (z, r')) : r'.dropped = r.dropped ∧ r'.named = r.named := by
  unfold moulin_helped.deposit.Ready.signing at h
  dsimp only at h
  repeat' first | (cases Result.ok_injective h; first | exact ⟨rfl, rfl⟩ | exact spend_kept ‹_›) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem opening_kept {y m z r'} (h : moulin_helped.deposit.Ready.opening (X := X.ext) r y m = ok (z, r')) : r'.dropped = r.dropped ∧ r'.named = r.named := by
  unfold moulin_helped.deposit.Ready.opening at h
  repeat' first | (cases Result.ok_injective h; first | exact ⟨rfl, rfl⟩ | exact spend_kept ‹_›) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem short_kept {y m z r'} (h : moulin_helped.deposit.Ready.sign_short (X := X.ext) r y m = ok (z, r')) : r'.dropped = r.dropped ∧ r'.named = r.named := by
  unfold moulin_helped.deposit.Ready.sign_short at h
  repeat' first | exact opening_kept h | (cases Result.ok_injective h; exact ⟨rfl, rfl⟩) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem long_kept {y m z r'} (h : moulin_helped.deposit.Ready.sign_long (X := X.ext) r y m = ok (z, r')) : r'.dropped = r.dropped ∧ r'.named = r.named := by
  unfold moulin_helped.deposit.Ready.sign_long at h
  repeat' first | (cases Result.ok_injective h; first | exact ⟨rfl, rfl⟩ | exact signing_kept ‹_›) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem help_kept {y m z r'} (h : moulin_helped.deposit.Ready.help_long (X := X.ext) r y m = ok (z, r')) : r'.dropped = r.dropped ∧ r'.named = r.named := by
  unfold moulin_helped.deposit.Ready.help_long at h
  repeat' first | (cases Result.ok_injective h; first | exact ⟨rfl, rfl⟩ | exact signing_kept ‹_›) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem after_kept {T : Type} {s z : core.result.Result T Abort} {r'} (h : moulin_helped.deposit.Ready.after r s = ok (z, r')) :
    r'.batch.ch.group = r.batch.ch.group ∧ r'.named = r.named := by
  unfold moulin_helped.deposit.Ready.after at h
  obtain ⟨_, -, h⟩ := of_bind h
  repeat' first | (cases Result.ok_injective h; exact ⟨rfl, rfl⟩) | (obtain ⟨_, -, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem short_round_kept {s y z s' r'} (h : moulin_helped.short.Short.round (X := X.ext) s r y = ok (z, s', r')) :
    r'.batch.ch.group = r.batch.ch.group ∧ r'.named = r.named := by
  unfold moulin_helped.short.Short.round at h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨⟨_, _⟩, -, h⟩ := of_bind h
  obtain ⟨⟨u, _⟩, e, h⟩ := of_bind h
  rcases u with (_ | _) | _ <;> simp only [uncurry_apply_pair, bind_tc_ok] at h <;>
    repeat' first | (cases Result.ok_injective h; exact after_kept e) | (obtain ⟨_, _, h⟩ := of_bind h) | split at h
theorem long_round_kept {s y z s' r'} (h : moulin_helped.deposit.Long.round (X := X.ext) s r y = ok (z, s', r')) :
    r'.batch.ch.group = r.batch.ch.group ∧ r'.named = r.named := by
  unfold moulin_helped.deposit.Long.round at h
  repeat' first | (cases Result.ok_injective h; first | exact ⟨rfl, rfl⟩ | exact after_kept ‹_›) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem of_live {b sg u v r'} (h : moulin_helped.deposit.Ready.of b sg u v = ok r') : r'.dropped = false := by
  unfold moulin_helped.deposit.Ready.of at h
  repeat' first | (cases Result.ok_injective h; rfl) | (obtain ⟨_, -, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem deposit_live {b sg r' v} (h : moulin_helped.deposit.Ready.deposit (X := X.ext) b sg = ok (r', v)) : r'.dropped = false := by
  unfold moulin_helped.deposit.Ready.deposit at h
  repeat' first | (cases Result.ok_injective h; first | rfl | exact of_live ‹_›) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [uncurry] at h) | split at h
theorem round_live {s y r' v s'} (h : moulin_helped.sealed.Prepare.round (X := X.ext) s y = ok (.Ok (.Done (some r') v), s')) : r'.dropped = false := by
  unfold moulin_helped.sealed.Prepare.round at h
  obtain ⟨⟨z, q⟩, -, h⟩ := of_bind h
  rcases z with (_ | ⟨_ | _, _⟩) | _ <;> simp only [uncurry_apply_pair, try_ok, try_err, try_back, bind_tc_ok] at h
  · cases Result.ok_injective h
  · cases Result.ok_injective h
  · iterate 2 obtain ⟨_, -, h⟩ := of_bind h
    obtain ⟨⟨_, _⟩, e, h⟩ := of_bind h
    repeat' first | (cases Result.ok_injective h; exact (deposit_live e :)) | (obtain ⟨_, _, h⟩ := of_bind h) | (simp only [uncurry] at h)
  · cases Result.ok_injective h
end Refine.Helped.Sign
