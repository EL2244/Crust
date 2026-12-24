import Refine.Nunatak.Proof.Signer.OpenNew
import Refine.Nunatak.Proof.Signer.Bytes
/-! # The dealer's part as a signer reads it -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit bit Slot carryAt)

variable (S I) in
/-- The MAC that the dealer's part must carry: the model's at the length n of the part, read by rd. -/
def partMac (n : ℕ) (rd : Bytes → MacIn gfField etaMac) (z : Bytes) : Bytes :=
  if z.length = n then b32Bytes (S.ans (.mac (I.seedD I.sid).linkMac (rd z)))
  else .ofFn (S.mac (b32Bytes (I.seedD I.sid).linkMac) (lab "dealer") z)
theorem tags_some (P : Got) : (Part.tags gfField etaMac P).isNone ↔ ¬ match P with
    | .inl p => (∀ k, (decodeTag (p.2.2.2.1 k)).isSome) ∧ ∀ a, (decodeAttempt (p.2.2.2.2 a)).isSome
    | .inr p => (∀ k, (decodeTag (p.2.2.2.2.1 k)).isSome) ∧ ∀ a, (decodeAttempt (p.2.2.2.2.2 a)).isSome := by
  cases P <;> (unfold Part.tags; dsimp only; split <;> simp only [*, Option.isNone_some, Option.isNone_none] <;> simp)
theorem partIn_first (me : I.me = 0) (ok : I.rq.plan.Ok) (y : Bytes) {f}
    (pad : (I.seedD I.sid).padOne.restrict I.rq = oneOf I.rq.plan (Mldsa.read f 0 (oneLen I.rq.plan))) :
    let z := y.take (y.length - 32)
    let w := xorWith z (Mldsa.read f 0 z.length)
    partIn S I y = if y.length < 32 then .error .Malformed
      else if y.drop (y.length - 32) ≠ partMac S I (oneLen I.rq.plan) (fun x => .one (oneOf I.rq.plan x)) z then .error .Mac
      else if w.length = oneLen I.rq.plan ∧ TagsFit I.rq.plan.attempts.length (w.drop 608) then .ok (.inl (oneOf I.rq.plan w), z)
      else .error .Malformed := by
  intro z w
  have form : partIn S I y = if y.length < 32 then .error .Malformed
      else if y.length ≠ oneLen I.rq.plan + 32 then
        if y.drop (y.length - 32) ≠ .ofFn (S.mac (b32Bytes (I.seedD I.sid).linkMac) (lab "dealer") z) then .error .Mac
        else .error .Malformed
      else if y.drop (oneLen I.rq.plan) ≠ b32Bytes (S.ans (.mac (I.seedD I.sid).linkMac (.one (oneOf I.rq.plan y)))) then .error .Mac
      else if (Part.tags gfField etaMac (.inl ((oneOf I.rq.plan y -
          (I.seedD I.sid).padOne).restrict I.rq))).isNone
        then .error .Malformed
      else .ok (.inl ((oneOf I.rq.plan y -
        (I.seedD I.sid).padOne).restrict I.rq),
        y.take (oneLen I.rq.plan)) := by
    obtain ⟨_, _, _, _, _, _, _⟩ := I
    cases me; rfl
  rw [form]
  by_cases short : y.length < 32
  · rw [if_pos short, if_pos short]
  rw [if_neg short, if_neg short]
  have lz : z.length = y.length - 32 := by simp [z]
  have lw : w.length = z.length := xorWith_length (by simp [Mldsa.read])
  by_cases other : y.length ≠ oneLen I.rq.plan + 32
  · rw [if_pos other, partMac, if_neg (show ¬ z.length = _ by omega), if_neg (c := w.length = _ ∧ _) fun h => by omega]
  have n : y.length - 32 = oneLen I.rq.plan := by omega
  have one : oneOf I.rq.plan y = oneOf I.rq.plan z := by
    conv_lhs => rw [← List.take_append_drop (y.length - 32) y]
    exact oneOf_append (lz.trans n)
  have sum := oneOf_xor (p := I.rq.plan) (lw.trans (lz.trans n)) (show (Mldsa.read f 0 z.length).length = _ by simp [Mldsa.read]; omega)
  rw [xorWith_xorWith (by simp [Mldsa.read]), lz, n, ← pad, ← one] at sum
  have part : (oneOf I.rq.plan y -
      (I.seedD I.sid).padOne).restrict I.rq = oneOf I.rq.plan w := by
    have := restrict_add_one (rq := I.rq) (oneOf I.rq.plan y -
      (I.seedD I.sid).padOne)
      (I.seedD I.sid).padOne
    rw [sub_add_cancel, oneOf_restrict] at this
    exact add_right_cancel (this.symm.trans sum)
  have fit := tail_fits (n := I.rq.plan.attempts.length) ok.2.2.1 w 384 (lw.trans (lz.trans n))
  rw [if_neg other, part, partMac, if_pos (lz.trans n), one, n]
  refine if_congr Iff.rfl rfl ?_
  by_cases t : TagsFit I.rq.plan.attempts.length (w.drop 608)
  · rw [if_neg fun h => (tags_some _).1 h (fit.2 t), if_pos ⟨lw.trans (lz.trans n), t⟩, ← n]
  · rw [if_pos ((tags_some _).2 fun h => t (fit.1 h)), if_neg fun h => t h.2]
theorem partIn_second (me : I.me = 1) (ok : I.rq.plan.Ok) (y : Bytes) {f}
    (pad : ((I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq =
      twoOf I.rq.plan (Mldsa.read f 0 (twoLen I.rq.plan))) :
    let z := y.take (y.length - 32)
    let w := xorWith z (Mldsa.read f 0 z.length)
    partIn S I y = if y.length < 32 then .error .Malformed
      else if y.drop (y.length - 32) ≠ partMac S I (twoLen I.rq.plan) (fun x => .two (twoOf I.rq.plan x)) z then .error .Mac
      else if w.length = twoLen I.rq.plan ∧
          TagsFit I.rq.plan.attempts.length (w.drop (dealtLen I.rq.plan + levelsLen I.rq.plan + 224)) then
        .ok (.inr (twoOf I.rq.plan w), z)
      else .error .Malformed := by
  intro z w
  have form : partIn S I y = if y.length < 32 then .error .Malformed
      else if y.length ≠ twoLen I.rq.plan + 32 then
        if y.drop (y.length - 32) ≠ .ofFn (S.mac (b32Bytes (I.seedD I.sid).linkMac) (lab "dealer") z) then .error .Mac
        else .error .Malformed
      else if y.drop (twoLen I.rq.plan) ≠ b32Bytes (S.ans (.mac (I.seedD I.sid).linkMac (.two (twoOf I.rq.plan y)))) then .error .Mac
      else if (Part.tags gfField etaMac (.inr ((twoOf I.rq.plan y -
          (I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq))).isNone
        then .error .Malformed
      else .ok (.inr ((twoOf I.rq.plan y -
        (I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq),
        y.take (twoLen I.rq.plan)) := by
    obtain ⟨_, _, _, _, _, _, _⟩ := I
    cases me; rfl
  rw [form]
  by_cases short : y.length < 32
  · rw [if_pos short, if_pos short]
  rw [if_neg short, if_neg short]
  have lz : z.length = y.length - 32 := by simp [z]
  have lw : w.length = z.length := xorWith_length (by simp [Mldsa.read])
  by_cases other : y.length ≠ twoLen I.rq.plan + 32
  · rw [if_pos other, partMac, if_neg (show ¬ z.length = _ by omega), if_neg (c := w.length = _ ∧ _) fun h => by omega]
  have n : y.length - 32 = twoLen I.rq.plan := by omega
  have one : twoOf I.rq.plan y = twoOf I.rq.plan z := by
    conv_lhs => rw [← List.take_append_drop (y.length - 32) y]
    exact twoOf_append (lz.trans n)
  have sum := twoOf_xor (p := I.rq.plan) (lw.trans (lz.trans n)) (show (Mldsa.read f 0 z.length).length = _ by simp [Mldsa.read]; omega)
  rw [xorWith_xorWith (by simp [Mldsa.read]), lz, n, ← pad, ← one] at sum
  have part : (twoOf I.rq.plan y -
      (I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq = twoOf I.rq.plan w := by
    have := restrict_add_two (rq := I.rq) (twoOf I.rq.plan y -
      (I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length))
      ((I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length))
    rw [sub_add_cancel, twoOf_restrict] at this
    exact add_right_cancel (this.symm.trans sum)
  have fit := tail_fits (n := I.rq.plan.attempts.length) ok.2.2.1 w _ (lw.trans (lz.trans n))
  rw [if_neg other, part, partMac, if_pos (lz.trans n), one, n]
  refine if_congr Iff.rfl rfl ?_
  by_cases t : TagsFit I.rq.plan.attempts.length (w.drop (dealtLen I.rq.plan + levelsLen I.rq.plan + 224))
  · rw [if_neg fun h => (tags_some _).1 h (fit.2 t), if_pos ⟨lw.trans (lz.trans n), t⟩, ← n]
  · rw [if_pos ((tags_some _).2 fun h => t (fit.1 h)), if_neg fun h => t h.2]

theorem elements_eq {α : Type} (l : List α) (z : Bytes) : (l.mapM fun _ => element) z = if z.length < 32 * l.length then
    .error .Malformed else .ok ((List.range l.length).map fun k => fieldAt z (32 * k), z.drop (32 * l.length)) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.length_cons]
    by_cases h : z.length < 32
    · rw [bind_error (r := element) (map_error (cut_short h)), if_pos (by omega)]
    rw [bind_val (r := element) (map_val (cut_long (n := 32) (z := z) (by omega)))]
    have := ih (z.drop 32)
    split at this
    · rename_i s
      rw [bind_error this, if_pos (by simp at s; omega)]
    · rename_i s
      rw [bind_val this, if_neg (by simp at s; omega), List.range_succ_eq_map, List.map_cons, List.map_map, List.drop_drop,
        show 32 + 32 * l.length = 32 * (l.length + 1) by omega]
      refine congrArg (fun v => Except.ok (v, _)) (congrArg₂ _ (by simp [fieldAt, List.take_take]) (List.map_congr_left fun k _ => ?_))
      rw [fieldAt_drop]; exact congrArg _ (by simp; omega)
variable (W : Words64) (y : Slice U8) (a : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40)
include W ha hy
theorem take_if (n : Usize) (hn : n.val < 2 ^ 40) : nunatak.engine.take y a n ⦃ r a' => if y.val.length < a.val + n.val then
    r = .Err .Malformed else ∃ z, r = .Ok z ∧ bytes z.val = ((bytes y.val).drop a.val).take n.val ∧ a'.val = a.val + n.val ⦄ :=
  WP.spec_mono (take_spec W y a n ha hy hn) fun ⟨r, a'⟩ F => by
    show if _ then _ else _
    split
    · rcases follows_cases F with ⟨e, h, rfl⟩ | ⟨v, z, h, -, -, l, -, e⟩
      · rw [cut_short (by simp [bytes]; omega)] at h; cases h; rfl
      · omega
    · rcases follows_cases F with ⟨e, h, -⟩ | ⟨v, z, h, rfl, -, l, b, e⟩ <;> rw [cut_long (by simp [bytes]; omega)] at h
      · cases h
      · exact ⟨z, rfl, b.trans (Prod.mk.inj (Except.ok.inj h)).1.symm, e⟩
theorem get_if : nunatak.engine.get y a ⦃ r a' => if y.val.length < a.val + 32 then r = .Err .Malformed else
    ∃ z, r = .Ok z ∧ gf z = fieldAt (bytes y.val) a.val ∧ a'.val = a.val + 32 ⦄ :=
  WP.spec_mono (get_at W y a ha hy) fun ⟨r, a'⟩ F => by
    show if _ then _ else _
    split
    · rcases follows_cases F with ⟨e, h, rfl⟩ | ⟨v, z, h, -, -, l, -, e⟩
      · rw [element, map_error (cut_short (by simp [bytes]; omega))] at h; cases h; rfl
      · omega
    · rcases follows_cases F with ⟨e, h, -⟩ | ⟨v, z, h, rfl, -, l, b, e⟩ <;>
        rw [element, map_val (cut_long (by simp [bytes]; omega))] at h
      · cases h
      · exact ⟨z, rfl, b.trans ((Prod.mk.inj (Except.ok.inj h)).1.symm.trans (by simp [fieldAt, List.take_take])), e⟩
theorem gets_if : nunatak.engine.gets y a nunatak.params.LEVELS ⦃ r a' => if y.val.length < a.val + 160 then r = .Err .Malformed
    else ∃ z, r = .Ok z ∧ z.val.val.map gf = List.ofFn (fun k : Fin 5 => fieldAt (bytes y.val) (a.val + 32 * k.val)) ∧
      a'.val = a.val + 160 ⦄ :=
  WP.spec_mono (gets_spec W y a _ ha hy) fun ⟨r, a'⟩ F => by
    show if _ then _ else _
    rw [levels5] at F
    split
    · rcases follows_cases F with ⟨e, h, rfl⟩ | ⟨v, z, h, -, -, l, -, e⟩
      · rw [elements_eq, if_pos (by simp [bytes]; omega)] at h; cases h; rfl
      · omega
    · rcases follows_cases F with ⟨e, h, -⟩ | ⟨v, z, h, rfl, -, l, b, e⟩ <;>
        rw [elements_eq, if_neg (by simp [bytes]; omega)] at h
      · cases h
      · refine ⟨z, rfl, b.trans ((Prod.mk.inj (Except.ok.inj h)).1.symm.trans ?_), e⟩
        simp only [fieldAt_drop]; rfl
omit W ha hy
theorem unseal_part [nunatak.Ext] (R : Serves S I) (ok : I.rq.plan.Ok) {k sid} (K : Keyed k sid I.sid I.seedD) {n rd}
    (seals : Seals (I.seedD I.sid).linkMac n rd S.ans) (l : Slice U8) (hl : bytes l.val = lab "dealer") :
    nunatak.engine.unseal k sid l 0#u32 y ⦃ r => ∃ f, ((I.seedD I.sid).padOne.restrict I.rq =
        oneOf I.rq.plan (Mldsa.read f 0 (oneLen I.rq.plan)) ∧
        ((I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq =
          twoOf I.rq.plan (Mldsa.read f 0 (twoLen I.rq.plan))) ∧
      let z := (bytes y.val).take ((bytes y.val).length - 32)
      if (bytes y.val).length < 32 then r = .Err .Malformed
      else if (bytes y.val).drop ((bytes y.val).length - 32) ≠ partMac S I n rd z then r = .Err .Mac
      else ∃ w, r = .Ok w ∧ bytes w.val.val = xorWith z (Mldsa.read f 0 z.length) ⦄ := by
  have pads := K.seed.pads I.sid k sid l 0#u32 rfl K.named hl rfl
  obtain ⟨_, -, f₀, -, h₀⟩ := WP.spec_imp_exists pads
  refine WP.spec_mono (unseal_spec K l 0#u32 y pads (partMac S I n rd) fun k' x hk _ => ?_) fun r h => ?_
  · unfold partMac
    split
    · exact seals k' l x hk hl (by simpa [bytes] using ‹(bytes x.val).length = n›)
    · exact hk ▸ hl ▸ R.mac k' l x
  · rw [show (bytes y.val).length = y.val.length by simp [bytes]]
    dsimp only at h ⊢
    split_ifs at h ⊢
    · exact ⟨f₀, h₀ I.rq ok, h⟩
    · exact ⟨f₀, h₀ I.rq ok, h⟩
    · obtain ⟨w, f, a, b, c⟩ := h
      exact ⟨f, b I.rq ok, w, a, c⟩

end Refine.Nunatak.Engine.Exchange
