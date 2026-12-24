import Refine.Freshet.Proof.Prepare.Shape
import Refine.Freshet.Proof.Label
/-! # label.rs of the preparation: joined inputs, digests and values -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (alen zref znew empty_val)

theorem chain_spec (a b c d : Slice U8) (h : a.val.length + b.val.length + c.val.length + d.val.length ≤ Usize.max := by
      have := max_eq ‹_›; simp only [alen, deref_val, Short] at *; scalar_tac) :
    label.chain a b c d ⦃ r => bytes r.val = bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val ∧
      r.val.length = a.val.length + b.val.length + c.val.length + d.val.length ⦄ := by
  unfold label.chain
  step*
  all_goals simp_all
  all_goals omega
theorem lot_name_spec (i : U8) (a : Usize) : label.lot_name i a ⦃ r => bytes r.val = lotName i.val a.val ⦄ := by
  unfold label.lot_name
  simp only [lift, bind_tc_ok]
  have : 8 < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨j, hj⟩
  rw [lotName, le_one]
  simp [Array.make, bytes, be, le, List.range_succ, Refine.RangeKeys.byte_cast8, hj, Nat.shiftRight_eq_div_pow]
/-- The last two bytes of the name of a lot. -/
theorem lot_tail (r : Std.Array U8 3#usize) {i a : ℕ} (h : bytes r.val = lotName i a) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) r ⟨1#usize⟩ ⦃ s =>
      bytes s.val = be 2 a ∧ s.val.length = 2 ⦄ := by
  have := r.property
  step as ⟨s, hs⟩
  have e : bytes s.val = be 2 a := by rw [hs, bytes_drop, to_slice_val, h]; simp [lotName, le]
  exact ⟨e, by simpa using congrArg List.length e⟩
theorem opening_from_spec (x : Slice U8) (a : Usize) (h : a.val + 48 ≤ x.val.length) :
    nilas.commit.opening_from x a ⦃ r => bytes r.val = cut (bytes x.val) a.val 48 ⦄ :=
  spec_mono (Refine.Nilas.opening_from_spec x a h) fun r hr => Refine.RangeKeys.bytes_of_fixed r.property (by simp; omega) hr
@[simp] theorem bytesG_length (lab : String) (x : Bytes) (n : ℕ) : (bytesG O lab x n).length = n := by simp [bytesG, first]
theorem cut_whole (lab : String) (x : Bytes) (n : ℕ) : cut (bytesG O lab x n) (0#usize).val n = bytesG O lab x n :=
  List.take_of_length_le (by simp)

variable [X : Ext]
theorem label_on_spec (hX : Runs X O) (l a b c d : Slice U8) (n : Usize) {lab : String} {z : Bytes} {k : ℕ} (hn : n.val = k)
    (hl : bytes l.val = label lab) (hz : bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val = z)
    (h : a.val.length + b.val.length + c.val.length + d.val.length ≤ Usize.max := by
      have := max_eq ‹_›; simp only [alen, deref_val, Short] at *; scalar_tac)
    (h0 : 0 < (label lab).length ∧ (label lab).length ≤ 64 := by decide) :
    label.on l a b c d n ⦃ r => r.val.val.length = k ∧ bytes r.val.val = bytesG O lab z k ⦄ := by
  unfold label.on
  apply spec_bind (chain_spec a b c d h)
  rintro v ⟨hv, -⟩
  apply spec_bind (g_bytes hX l v.deref n hl (by rw [deref_val, hv, hz]) hn h0)
  intro u hu
  simp only [znew, bind_tc_ok]
  apply spec_bind (wipe_bytes v)
  intro _ _
  exact (spec_ok _).2 hu
theorem on_digest (hX : Runs X O) (l a b c d : Slice U8) {i} {lab : String} {z : Bytes}
    (hl : bytes l.val = label lab) (hz : bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val = z)
    (h : a.val.length + b.val.length + c.val.length + d.val.length ≤ Usize.max := by
      have := max_eq ‹_›; simp only [alen, deref_val, Short] at *; scalar_tac)
    (h0 : 0 < (label lab).length ∧ (label lab).length ≤ 64 := by decide) :
    (do let y ← label.on l a b c d 64#usize
        let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i y
        nilas.commit.digest_from v.deref 0#usize) ⦃ r => bytes r.val = bytesG O lab z 64 ⦄ := by
  apply spec_bind (label_on_spec hX l a b c d _ rfl hl hz h h0)
  rintro v ⟨h1, h2⟩
  simp only [zref, bind_tc_ok]
  exact spec_mono (Refine.RangeKeys.digest_from_spec _ _ (by simp [h1])) fun r hr => by rw [hr, deref_val, h2]; exact cut_whole ..
theorem on_salt (hX : Runs X O) (l a b c d : Slice U8) {i} {lab : String} {z : Bytes}
    (hl : bytes l.val = label lab) (hz : bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val = z)
    (h : a.val.length + b.val.length + c.val.length + d.val.length ≤ Usize.max := by
      have := max_eq ‹_›; simp only [alen, deref_val, Short] at *; scalar_tac)
    (h0 : 0 < (label lab).length ∧ (label lab).length ≤ 64 := by decide) :
    (do let y ← label.on l a b c d 32#usize
        let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i y
        nilas.commit.salt_from v.deref 0#usize) ⦃ r => bytes r.val = bytesG O lab z 32 ⦄ := by
  apply spec_bind (label_on_spec hX l a b c d _ rfl hl hz h h0)
  rintro v ⟨h1, h2⟩
  simp only [zref, bind_tc_ok]
  exact spec_mono (Refine.RangeKeys.salt_from_spec _ _ (by simp [h1])) fun r hr => by rw [hr, deref_val, h2]; exact cut_whole ..
theorem on_opening (hX : Runs X O) (l a b c d : Slice U8) {i} {lab : String} {z : Bytes}
    (hl : bytes l.val = label lab) (hz : bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val = z)
    (h : a.val.length + b.val.length + c.val.length + d.val.length ≤ Usize.max := by
      have := max_eq ‹_›; simp only [alen, deref_val, Short] at *; scalar_tac)
    (h0 : 0 < (label lab).length ∧ (label lab).length ≤ 64 := by decide) :
    (do let y ← label.on l a b c d 48#usize
        let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i y
        nilas.commit.opening_from v.deref 0#usize) ⦃ r => bytes r.val = bytesG O lab z 48 ⦄ := by
  apply spec_bind (label_on_spec hX l a b c d _ rfl hl hz h h0)
  rintro v ⟨h1, h2⟩
  simp only [zref, bind_tc_ok]
  exact spec_mono (opening_from_spec _ _ (by simp [h1])) fun r hr => by rw [hr, deref_val, h2]; exact cut_whole ..
@[step] theorem label_once_seed_spec (hX : Runs X O) (hw : Wide) (seed : A64) (lasting : A32) (d : A64) (i : U8)  :
    label.once_seed seed lasting d i ⦃ r => bytes r.val = onceSeed O (bytes seed.val) (bytes lasting.val) (bytes d.val) i.val ⦄ := by
  unfold label.once_seed
  simp only [lift, bind_tc_ok]
  exact on_salt hX _ _ _ _ _ (by decide) (by simp [Array.make, le_one])
@[step] theorem label_key_spec (hX : Runs X O) (hw : Wide) (k : Slice U8)  :
    label.key k ⦃ r => bytes r.val = keyDig O (bytes k.val) ⦄ := by
  unfold label.key
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_session_spec (hX : Runs X O) (hw : Wide) (m : Std.Array U8 96#usize) (ls x : Slice U8) (h : Short ls.val) (h' : Short x.val) :
    label.session m ls x ⦃ r => ∀ sh : Shape, bytes x.val = sh.bytes → bytes r.val = sessionId O (bytes m.val) (bytes ls.val) sh ⦄ := by
  unfold label.session
  simp only [lift, bind_tc_ok]
  exact spec_mono (on_digest hX _ _ _ _ _ (lab := "freshet/session") (by decide) rfl) fun r hr sh e => by
    rw [hr]; simp [sessionId, e, empty_val]
/-- The coordinator's test of its group. -/
theorem checking_on {grp : shape.Group} {g : Group} (U : At X O grp g) (x : coordinator.Checking) (h : Short x.lives.val) (h' : x.shape.note.val.length < 2 ^ 60) :
    x.on grp = ok (decide (x.keys.val.length = g.s.n ∧ (checkingOf x).Began g O)) := by
  have hn := U.group.setting.n
  refine Refine.RangeKeys.eq_ok ?_
  unfold coordinator.Checking.on
  dsimp only
  split
  swap
  · exact (spec_ok _).2 (decide_eq_false fun c => by scalar_tac).symm
  simp only [lift, bind_tc_ok]
  apply spec_bind (mark_spec U.group)
  intro a ha
  apply spec_bind (shape_encode_spec U.wide x.shape (by rw [Short]; omega))
  rintro v ⟨hv, lv⟩
  apply spec_bind (label_session_spec U.runs U.wide _ _ _ (by rw [deref_val]; exact h) (by rw [Short, deref_val]; omega))
  intro sid hsid
  replace hsid := hsid _ (by rw [deref_val, hv])
  refine spec_mono (Refine.RangeKeys.equal_spec U.runs.range _ _) fun r hr => eq_decide ?_
  rw [hr, to_slice_val, to_slice_val, hsid, ha, deref_val, and_iff_right (by scalar_tac)]
  rfl
theorem began_on {grp : shape.Group} {g : Group} (U : At X O grp g) {x : coordinator.Checking} (hx : (checkingOf x).Ok g)
    (hb : (checkingOf x).Began g O) : x.on grp = ok true := by
  have := U.group.setting.ok.2
  have a : x.lives.val.length = 64 * g.s.n := (bytes_length _).symm.trans hx.2.1
  have b : x.shape.note.val.length ≤ 255 := (bytes_length _).ge.trans hx.1.2.2.1
  rw [checking_on ⟨U.wide, U.runs, U.group⟩ x (by rw [Short]; omega) (by omega),
    decide_eq_true ⟨(List.length_map _).symm.trans hx.2.2.1, hb⟩]
@[step] theorem label_kem_seed_spec (hX : Runs X O) (hw : Wide) (seed : A64) (lasting : A32) (sid : A64) (l i : U8) :
    label.kem_seed seed lasting sid l i ⦃ r => bytes r.val =
      bytesG O "freshet/kem" (bytes seed.val ++ bytes lasting.val ++ bytes sid.val ++ le 1 l.val ++ le 1 i.val) 64 ⦄ := by
  unfold label.kem_seed
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [Array.make, le_one])
@[step] theorem label_echo_spec (hX : Runs X O) (hw : Wide) (k : A98) (d : A64) :
    label.echo k d ⦃ r => bytes r.val = echoTag O (bytes k.val) (bytes d.val) ⦄ := by
  unfold label.echo
  simp only [lift, bind_tc_ok]
  exact on_salt hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_leaf_spec (hX : Runs X O) (hw : Wide) (p y : Slice U8) (h : Short p.val) (h' : Short y.val) :
    label.leaf p y ⦃ r => bytes r.val = leaf O (bytes p.val) (bytes y.val) ⦄ := by
  unfold label.leaf
  simp only [lift, bind_tc_ok]
  exact on_opening hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_stamp_spec (hX : Runs X O) (hw : Wide) (k : A98) (y : Slice U8) (h : Short y.val) :
    label.stamp k y ⦃ r => bytes r.val = stamp O (bytes k.val) (bytes y.val) ⦄ := by
  unfold label.stamp
  simp only [lift, bind_tc_ok]
  exact on_salt hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_root_spec (hX : Runs X O) (hw : Wide) (y : Slice U8) :
    label.root y ⦃ r => bytes r.val = root O (bytes y.val) ⦄ := by
  unfold label.root
  simp only [lift, bind_tc_ok]
  exact on_opening hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_digests_spec (hX : Runs X O) (hw : Wide) (y : Slice U8) :
    label.digests y ⦃ r => bytes r.val = digestsDig O (bytes y.val) ⦄ := by
  unfold label.digests
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_back_spec (hX : Runs X O) (hw : Wide) (y : Slice U8) :
    label.back y ⦃ r => bytes r.val = backDig O (bytes y.val) ⦄ := by
  unfold label.back
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_parcel_spec (hX : Runs X O) (hw : Wide) (k y : Slice U8) (h : Short k.val) (h' : Short y.val) :
    label.parcel k y ⦃ r => bytes r.val = parcelDig O (bytes k.val) (bytes y.val) ⦄ := by
  unfold label.parcel
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_header_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i : U8) (y : Slice U8) (h : Short y.val) :
    label.header sid i y ⦃ r => bytes r.val = headerDig O (bytes sid.val) i.val (bytes y.val) ⦄ := by
  unfold label.header
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [Array.make, empty_val, le_one])
@[step] theorem label_deal_spec (hX : Runs X O) (hw : Wide) (sid : A64) (req hs : Slice U8) (h : Short req.val) (h' : Short hs.val) :
    label.deal sid req hs ⦃ r => bytes r.val = dealDig O (bytes sid.val) (bytes req.val) (bytes hs.val) ⦄ := by
  unfold label.deal
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_plan_spec (hX : Runs X O) (hw : Wide) (d : A64) (req : Slice U8) (h : Short req.val) :
    label.plan d req ⦃ r => bytes r.val = planDig O (bytes d.val) (bytes req.val) ⦄ := by
  unfold label.plan
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [empty_val])
@[step] theorem label_join_spec (hX : Runs X O) (hw : Wide) (sid : A64) (l : U8) (keys : Slice U8) (h : Short keys.val) :
    label.join sid l keys ⦃ r => bytes r.val = bytesG O "freshet/join" (bytes sid.val ++ le 1 l.val ++ bytes keys.val) 64 ⦄ := by
  unfold label.join
  simp only [lift, bind_tc_ok]
  exact on_digest hX _ _ _ _ _ (by decide) (by simp [Array.make, empty_val, le_one])
@[step] theorem label_grain_spec (hX : Runs X O) (hw : Wide) (k : A98) (a : Usize) :
    label.grain k a ⦃ r => bytes r.val = bytesG O "freshet/grain" (bytes k.val ++ be 2 a.val) 32 ⦄ := by
  unfold label.grain
  simp only [lift, bind_tc_ok]
  apply spec_bind (lot_name_spec _ a)
  intro n hn
  apply spec_bind (lot_tail n hn)
  rintro s ⟨e, ls⟩
  exact on_salt hX _ _ _ _ _ (by decide) (by simp [e, empty_val])
@[step] theorem join_body_spec (hX : Runs X O) (hw : Wide) (sid : A64) (l : Usize) (keys : Slice U8) (h : Short keys.val) :
    party.join_body sid l keys ⦃ r => bytes r.val = joinBody O (bytes sid.val) l.val (bytes keys.val) ∧ r.val.length = 65 ⦄ := by
  have := usize_big
  unfold party.join_body
  step as ⟨v, hv⟩
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_mono (Refine.RangeKeys.aext 64 v a (by simp [hv]; omega)) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨?_, by rw [h2, hv]; rfl⟩
  rw [h1, ha, hv, joinBody, le_one, byte_cast]
  unfold members.JOIN
  rfl
@[step] theorem label_dealer_spec (hX : Runs X O) (hw : Wide) (seed : A64) (lasting : A32) (sid : A64) (req : Slice U8) (head n : Usize) :
    label.dealer seed lasting sid req head n ⦃ b v =>
      let x := bytes seed.val ++ bytes lasting.val ++ bytes sid.val ++ bytesG O "freshet/request" (bytes req.val) 64
      bytes b.val = bytesG O "freshet/dealer" x head.val ∧ b.val.length = head.val ∧ Red v.val ∧ v.val.length = n.val ∧
        fq v.val = valsG O "freshet/dealer" x head.val n.val ⦄ := by
  unfold label.dealer
  simp only [lift, bind_tc_ok]
  apply spec_bind (label_on_spec hX _ _ _ _ _ _ (lab := "freshet/request") (z := bytes req.val) (k := 64) rfl (by decide)
    (by simp [empty_val]))
  rintro z ⟨h1, h2⟩
  simp only [zref, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _)
  rintro v ⟨hv, -⟩
  apply spec_bind (g_vals hX _ v.deref head n (lab := "freshet/dealer") (by decide) rfl)
  rintro ⟨b, w⟩ ⟨k1, k2, k3, k4⟩
  apply spec_bind (wipe_bytes v)
  intro _ _
  simp only [deref_val, hv, to_slice_val, h2] at k1 k4
  exact (spec_ok _).2 ⟨k1, by simpa using congrArg List.length k1, k2, k3, k4⟩
@[step] theorem label_stream_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i l : U8) (secret : A32) (n : Usize) :
    label.stream sid i l secret n ⦃ r => Red r.val ∧ r.val.length = n.val ∧
      fq r.val = stream O (bytes sid.val) i.val l.val (bytes secret.val) n.val ⦄ := by
  unfold label.stream
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _)
  rintro v ⟨hv, -⟩
  apply spec_bind (g_vals hX _ v.deref 0#usize n (lab := "freshet/stream") (z := pair (bytes sid.val) i.val l.val ++ bytes secret.val)
    (by decide) (by simp [hv, pair, Array.make, empty_val, le_one]))
  rintro ⟨b, w⟩ ⟨-, k⟩
  apply spec_bind (wipe_bytes v)
  intro _ _
  exact (spec_ok _).2 k
@[step] theorem label_column_spec (hX : Runs X O) (hw : Wide) (k : A98) (n : Usize) :
    label.column k n ⦃ r => Red r.val ∧ r.val.length = n.val ∧ fq r.val = columnPad O (bytes k.val) n.val ⦄ := by
  unfold label.column
  simp only [lift, bind_tc_ok]
  apply spec_bind (g_vals hX _ _ 0#usize n (lab := "freshet/column") (z := bytes k.val) (by decide) (by simp))
  rintro ⟨b, w⟩ ⟨-, k⟩
  exact (spec_ok _).2 k
@[step] theorem label_coins_spec (hX : Runs X O) (hw : Wide) (seed : Slice U8) (n : Usize) :
    label.coins seed n ⦃ r => Red r.val ∧ r.val.length = n.val ∧ fq r.val = coins O (bytes seed.val) n.val ⦄ := by
  unfold label.coins
  simp only [lift, bind_tc_ok]
  apply spec_bind (g_vals hX _ _ 0#usize n (lab := "freshet/coins") (z := bytes seed.val) (by decide) rfl)
  rintro ⟨b, w⟩ ⟨-, k⟩
  exact (spec_ok _).2 k
@[step] theorem label_weights_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i : U8) (y : Slice U8) (n : Usize) (h : Short y.val) :
    label.weights sid i y n ⦃ r => Red r.val ∧ r.val.length = n.val ∧
      fq r.val = valsG O "freshet/weights" (bytes sid.val ++ le 1 i.val ++ bytes y.val) 0 n.val ⦄ := by
  unfold label.weights
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _)
  rintro v ⟨hv, -⟩
  apply spec_bind (g_vals hX _ v.deref 0#usize n (lab := "freshet/weights") (z := bytes sid.val ++ le 1 i.val ++ bytes y.val)
    (by decide) (by simp [hv, Array.make, empty_val, le_one]))
  rintro ⟨b, w⟩ ⟨-, k⟩
  exact (spec_ok _).2 k
@[step] theorem label_spot_spec (hX : Runs X O) (hw : Wide) (d : A64) (i : U8) (n : Usize) :
    label.spot d i n ⦃ r => Red r.val ∧ r.val.length = n.val ∧ fq r.val = valsG O "freshet/spot" (bytes d.val ++ le 1 i.val) 0 n.val ⦄ := by
  unfold label.spot
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _)
  rintro v ⟨hv, -⟩
  apply spec_bind (g_vals hX _ v.deref 0#usize n (lab := "freshet/spot") (z := bytes d.val ++ le 1 i.val)
    (by decide) (by simp [hv, Array.make, empty_val, le_one]))
  rintro ⟨b, w⟩ ⟨-, k⟩
  exact (spec_ok _).2 k
@[step] theorem label_spares_spec (hX : Runs X O) (hw : Wide) (d : A64) (i : U8) (n : Usize) :
    label.spares d i n ⦃ r => Red r.val ∧ r.val.length = n.val ∧ fq r.val = valsG O "freshet/spares" (bytes d.val ++ le 1 i.val) 0 n.val ⦄ := by
  unfold label.spares
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _)
  rintro v ⟨hv, -⟩
  apply spec_bind (g_vals hX _ v.deref 0#usize n (lab := "freshet/spares") (z := bytes d.val ++ le 1 i.val)
    (by decide) (by simp [hv, Array.make, empty_val, le_one]))
  rintro ⟨b, w⟩ ⟨-, k⟩
  exact (spec_ok _).2 k
@[step] theorem label_spins_spec (hX : Runs X O) (hw : Wide) (p : A64) (v n : Usize) (h : n.val ≤ 128) :
    label.spins p v n ⦃ r => r.val.length = n.val ∧
      ∀ j < n.val, (r.val[j]!).val < 512 ∧ ((r.val[j]!).val : ZMod 512) = spin O (bytes p.val) v.val j ⦄ := by
  unfold label.spins
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _)
  rintro u ⟨hu, -⟩
  refine spec_mono (Refine.Nilas.exponents_spec hX.range.nilas _ u.deref n h) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, fun j hj => ⟨(h2 j hj).1, ?_⟩⟩
  have e : bytes u.deref.val = bytes p.val ++ be 4 v.val := by
    rw [deref_val, hu]
    simp only [to_slice_val, u32_to_be, empty_val, bytes_nil, List.append_nil, UScalar.cast_val_eq]
    simp [be, le, List.range_succ, Fin.ext_iff]
    omega
  rw [(h2 j hj).2, e, show bytes _ = label "freshet/spins" by decide]
  simp [spin, Refine.Nilas.words, Nat.mod_eq_of_lt (show j < 128 by omega)]

end Refine.Freshet.Prepare
