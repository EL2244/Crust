import Refine.Nunatak.Proof.Dealer.Sides
import Refine.Nunatak.Proof.KeyTags
import Refine.Nunatak.Proof.Wire
/-! # The tags for signing -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt maskAt prodAt)
open nunatak.adder (Planes Draw Shares)

theorem bitIn_le {n x c : ℕ} (h : c < 8 * n) : bitIn (le n x) c = bit x c := by
  have : c / 8 < n := by omega
  have e : ((le n x).getD (c / 8) 0).val = x / 2 ^ (8 * (c / 8)) % 2 ^ 8 := by
    simp [le, List.getD_eq_getElem?_getD, this, pow_mul]
  rw [bitIn, e, bit_mod _ (Nat.mod_lt _ (by norm_num))]
  simp only [bit, Nat.div_div_eq_div_mul, ← pow_add, Nat.div_add_mod]
theorem wordsAt_tag (u v : Bytes) (τ : Tag) {a : ℕ} (h : u.length = a) : wordsAt (u ++ (tagBytes τ ++ v)) a = encodeTag τ := by
  subst h
  funext r i
  have hr := r.2; have hi := i.2
  have d := ofDigits_digit 24 (List.ofFn fun r => (τ r).val) (fun y hy => by
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact lt_trans (ZMod.val_lt (τ k)) (by norm_num [q])) r.val (by simp)
  rw [List.getElem_ofFn] at d
  show bitIn _ (8 * (u.length + 3 * r.val) + i.val) = (((τ r).val / 2 ^ i.val % 2 : ℕ) : ZMod 2)
  rw [mul_add, add_assoc, bitIn_right, bitIn_left (by rw [tagBytes_length]; omega), tagBytes, bitPack_eq, bitIn_le (by omega),
    ZMod.natCast_mod, ← d]
  refine Eq.trans ?_ (bit_mod _ hi).symm
  simp only [bit, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show 8 * (3 * r.val) = 24 * r.val by ring]
theorem ranges_length (B : ℕ → Bytes) {m : ℕ} (h : ∀ t, (B t).length = m) (n : ℕ) : ((List.range n).flatMap B).length = m * n := by
  simp [List.length_flatMap, h, mul_comm]
theorem range_split (B : ℕ → Bytes) {m n t : ℕ} (h : ∀ t, (B t).length = m) (ht : t < n) :
    ∃ u v, (List.range n).flatMap B = u ++ (B t ++ v) ∧ u.length = m * t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt ht
  rw [add_assoc, List.range_add, List.flatMap_append, List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
  exact ⟨_, _, rfl, ranges_length B h t⟩
/-- The bytes of an attempt's tags. -/
def attemptBytes (τ : AttemptTags etaMac) : Bytes := fieldBytes τ.2.2 ++ tagBytes τ.1 ++ tagBytes τ.2.1
theorem attemptBytes_length (τ) : (attemptBytes τ).length = 86 := by
  have : (fieldBytes τ.2.2).length = 32 := fieldBytes_length _
  simp only [attemptBytes, List.length_append, tagBytes_length, this]
theorem tagsOf_bytes (U : Fin 256 → Tag) (T : Fin Engine.cap → AttemptTags etaMac) (n : ℕ) :
    tagsOf n (((List.range 256).flatMap fun k => tagBytes (U (.ofNat 256 k))) ++
      (List.range n).flatMap fun t => attemptBytes (T (toCap t))) 0 =
      (fun k => encodeTag (U k), fun a => if a.val < n then encodeAttempt (T a) else 0) := by
  refine Prod.ext (funext fun k => ?_) (funext fun a => ?_)
  · obtain ⟨u, v, e, l⟩ := range_split (fun k => tagBytes (U (.ofNat 256 k))) (fun _ => tagBytes_length _) k.2
    show wordsAt _ (0 + 27 * k.val) = _
    rw [e, List.append_assoc, List.append_assoc, wordsAt_tag _ _ _ (by omega), Fin.ofNat_val_eq_self]
  · refine if_congr Iff.rfl rfl rfl |>.trans (ite_congr rfl (fun y => ?_) fun _ => rfl)
    obtain ⟨u, v, e, l⟩ := range_split (fun t => attemptBytes (T (toCap t))) (fun _ => attemptBytes_length _) y
    have l₀ := ranges_length (fun k => tagBytes (U (.ofNat 256 k))) (fun _ => tagBytes_length _) 256
    rw [e, show toCap a.val = a from Fin.ext (toCap_val a.2), ← List.append_assoc]
    generalize hw : _ ++ u = w
    have lw : w.length = 0 + 6912 + 86 * a.val := by rw [← hw, List.length_append, l₀, l]
    have fl : (fieldBytes (T a).2.2).length = 32 := fieldBytes_length _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have := wordsAt_tag (w ++ fieldBytes (T a).2.2) (tagBytes (T a).2.1 ++ v) (T a).1
        (a := 0 + 6912 + 86 * a.val + 32) (by rw [List.length_append, lw, fl])
      simpa only [attemptBytes, encodeAttempt, List.append_assoc] using this
    · have := wordsAt_tag (w ++ fieldBytes (T a).2.2 ++ tagBytes (T a).1) v (T a).2.1
        (a := 0 + 6912 + 86 * a.val + 59) (by simp only [List.length_append, lw, fl, tagBytes_length])
      simpa only [attemptBytes, encodeAttempt, List.append_assoc] using this
    · simp only [attemptBytes, List.append_assoc]
      exact fieldAt_bytes _ _ _ _ lw
theorem tag_len : nunatak.tags.TAG_BYTES ⦃ r => r.val = 27 ⦄ := tag_bytes_spec
theorem attempt_len : nunatak.engine.ATTEMPT_TAGS ⦃ r => r.val = 86 ⦄ := by
  unfold nunatak.engine.ATTEMPT_TAGS
  rw [tag_field_len]
  step with tag_len as ⟨n, en⟩
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  omega
theorem join_two (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    nunatak.engine.joined a b ⦃ y => y.val = a.val ++ b.val ⦄ := by
  unfold nunatak.engine.joined
  step as ⟨cp, _⟩
  step with extend_spec' core.clone.CloneU8 (fun _ => rfl) (.with_capacity U8 cp) a (by simp) as ⟨u, eu⟩
  exact spec_mono (extend_spec' core.clone.CloneU8 (fun _ => rfl) u b (by simpa [eu] using h)) fun y e => by simpa [eu] using e
theorem encode_tags_spec (all : Slice RustTag) {U} (h : IsTags all.val U) : nunatak.engine.encode_tags all ⦃ y =>
    bytes y.val.val = (List.range 256).flatMap fun k => tagBytes (U (.ofNat 256 k)) ⦄ := by
  unfold nunatak.engine.encode_tags nunatak.engine.encode_tags_loop
  have l := h.1
  step with tag_len as ⟨n, en⟩
  step as ⟨cp, _⟩
  refine spec_bind (show _ ⦃ (o : alloc.vec.Vec U8) => bytes o.val = (List.range 256).flatMap fun k =>
    tagBytes (U (.ofNat 256 k)) ⦄ from ?_) fun o ho => by step as ⟨w, ew⟩; rw [ew]; exact ho
  refine index_loop (fun y : Span × _ => nunatak.engine.encode_tags_loop.body all y.1 y.2)
    (fun i o => bytes o.val = (List.range i).flatMap fun k => tagBytes (U (.ofNat 256 k))) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' o hi en ho
    have hi' : i.val < 256 := by simpa [l] using hi
    have lo : o.val.length = 27 * i.val := by
      rw [← bytes_length, ho]; exact ranges_length _ (fun _ => tagBytes_length _) _
    simp only [nunatak.engine.encode_tags_loop.body, en, bind_tc_ok]
    step as ⟨a, ea⟩
    have ha : IsTag a (U (.ofNat 256 i.val)) := by
      have := h.2 ⟨i.val, hi'⟩
      rw [getElem!_pos _ _ (by omega)] at this
      rw [ea, show Fin.ofNat 256 i.val = ⟨i.val, hi'⟩ from Fin.ext (Nat.mod_eq_of_lt hi')]; exact this
    step with Nunatak.encode_spec a o ha (by scalar_tac) as ⟨o', eo⟩
    exact ⟨_, rfl, by rw [eo, ho, List.range_succ, List.flatMap_append]; simp⟩
  · rintro it it' o en ho
    simp only [nunatak.engine.encode_tags_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [l] using ho⟩
theorem below_zeros {n : ℕ} {v : List U32} (h : v = List.replicate n 0#u32) : Below q v (0 : Fin n → Fq) :=
  below_iff.2 ⟨by simp [h], fun i => by simp [h]⟩

variable [nunatak.Ext] {k k' : Arr 32#usize} {sid : Arr 64#usize} {s : Sid} {own other : Seeds} {r : nunatak.engine.Plan}
  {rq : Request} {A : Mat}
theorem eta_key_spec (K : Keyed k sid s own) (n : U32) (j : Fin Engine.cap) (e : n.val = j.val) :
    nunatak.engine.eta_key k sid n ⦃ y => (gf y.1, gf y.2) = ((own s).attemptKey j).2.2 ⦄ := by
  unfold nunatak.engine.eta_key
  step with K.seed.etaKey k sid n s j rfl K.named e as ⟨δ, β, hκ⟩
  step as ⟨s₁, es₁⟩
  step with field_from_spec s₁ 0#usize (by simp [es₁]) as ⟨g, eg⟩
  step as ⟨s₂, es₂⟩
  step with field_from_spec s₂ 0#usize (by simp [es₂]) as ⟨g', eg'⟩
  rw [← hκ, eg, eg', es₁, es₂]; simp
theorem attempt_tags_spec (K : Keyed k sid s own) (K' : Keyed k' sid s other) (h : IsPlan r rq.plan) (ok : rq.plan.Ok) {m}
    (hm : IsMat m A) (J : Piece) (hJ : J ≠ 2) {chi} (hc : IsChi chi (other s).batchKey.1) (key) (t : Usize)
    (ht : t.val < rq.plan.attempts.length) : nunatak.engine.attempt_tags m r sid k k' chi t ⦃ y =>
      bytes y.val = attemptBytes ((signingTags A rq s own other J key).2 (toCap t.val)) ⦄ := by
  have f : rq.plan.attempts.length ≤ 64 := ok.2.2.1
  have e := h.lengths.2
  have c : (toCap t.val).val = t.val := toCap_val (by omega)
  have ln := nonce_len_val; have lc := commit_len_val
  unfold nunatak.engine.attempt_tags nunatak.pieces.eta nunatak.tags.tag_masks
  simp only
  step with at_vecu r.attempts t (by omega) as ⟨j, ej⟩
  have ej' : j.val = rq.plan.placeOf t.val := ej ▸ h.place ht
  step with nonce_piece_spec K h ok j (ej' ▸ placeOf_lt ok ht) as ⟨x, hx⟩
  step with cast32 t (by omega) as ⟨n, en⟩
  step with attempt_expand K n (toCap t.val) (by rw [en, c]) as ⟨d, hd⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with commitment_spec m A x _ d _ J 0 none hm hx hd hJ as ⟨w, hw⟩
  step with commit_x_spec w.deref d.dither2.deref false J _ _ (deref_val w ▸ hw) (deref_val d.dither2 ▸ hd.2.2)
    (by simpa using hJ) as ⟨z, hz⟩
  step with xi_spec x _ hx as ⟨ξ, hξ⟩
  step with commit_xi_spec z.deref _ (deref_val z ▸ hz) as ⟨xi2, hxi2⟩
  step with cast32 t (by omega) as ⟨n₂, en₂⟩
  step with K.seed.eta k sid n₂ s (toCap t.val) rfl K.named (by rw [en₂, c]) as ⟨η, hη⟩
  step with cast32 t (by omega) as ⟨n₁, en₁⟩
  refine spec_bind (eta_key_spec K' n₁ (toCap t.val) (by rw [en₁, c])) fun ek κ => ?_
  step with attempt_len as ⟨cp, _⟩
  obtain ⟨g, g'⟩ := ek
  simp only [uncurry_apply_pair] at κ ⊢
  step with eta_tag_spec g g' η.deref (deref_val η ▸ hη) as ⟨y, ey⟩
  step with field_bytes_spec y as ⟨b, eb⟩
  step as ⟨s₃, es₃⟩
  step with extend_spec' core.clone.CloneU8 (fun _ => rfl) (.with_capacity U8 cp) s₃
    (by rw [with_capacity_val, List.length_nil, zero_add]; exact s₃.property) as ⟨o, eo⟩
  have eo' : bytes o.val = fieldBytes (gf y) := by
    rw [← eb]; exact congrArg bytes (by simpa [es₃] using eo)
  have lo : o.val.length = 32 := by rw [← bytes_length, eo', fieldBytes_length]
  step with cast32 t (by omega) as ⟨n₃, en₃⟩
  step with K'.seed.masks k' sid n₃ s (toCap t.val) rfl K'.named (by rw [en₃, c]) as ⟨μ, μ', hμ, hμ'⟩
  step with zeros _ clone32 as ⟨z₁, ez₁⟩
  step with apply_spec chi ξ.deref z₁.deref (v := (_, 0)) hc
    ⟨deref_val ξ ▸ hξ, below_zeros (by rw [deref_val, ez₁, lc])⟩ as ⟨a₁, ha₁⟩
  step with plus_spec a₁ μ ha₁ hμ as ⟨a₂, ha₂⟩
  step with Nunatak.encode_spec a₂ o ha₂ (by scalar_tac) as ⟨o₁, eo₁⟩
  have lo₁ : o₁.val.length = 59 := by rw [← bytes_length, eo₁, List.length_append, bytes_length, lo, tagBytes_length]
  step with zeros _ clone32 as ⟨z₂, ez₂⟩
  step with apply_spec chi z₂.deref xi2.deref (v := (0, _)) hc
    ⟨below_zeros (by rw [deref_val, ez₂, ln]), deref_val xi2 ▸ hxi2⟩ as ⟨a₃, ha₃⟩
  step with plus_spec a₃ μ' ha₃ hμ' as ⟨a₄, ha₄⟩
  step with Nunatak.encode_spec a₄ o₁ ha₄ (by scalar_tac) as ⟨o₂, eo₂⟩
  simp only [zeroize.Zeroize.Blanket.zeroize]
  have zero : nunatak.field.Gf256.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄ := by
    simp [nunatak.field.Gf256.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
  refine spec_bind zero fun _ _ => spec_bind zero fun _ _ => ?_
  step; step
  rw [eo₂, eo₁, eo', ey, show etaMac.tag (gf g, gf g') _ = _ from congrArg (etaMac.tag · _) κ, ej']
  simp only [attemptBytes, signingTags, attemptTags, c]
  rfl
theorem attempts_tags_spec (K : Keyed k sid s own) (K' : Keyed k' sid s other) (h : IsPlan r rq.plan) (ok : rq.plan.Ok) {m}
    (hm : IsMat m A) (J : Piece) (hJ : J ≠ 2) {chi} (hc : IsChi chi (other s).batchKey.1) (key) :
    nunatak.engine.attempts_tags m r sid k k' chi ⦃ y => bytes y.val.val = (List.range rq.plan.attempts.length).flatMap fun t =>
      attemptBytes ((signingTags A rq s own other J key).2 (toCap t)) ⦄ := by
  have f : rq.plan.attempts.length ≤ 64 := ok.2.2.1
  have e := h.lengths.2
  unfold nunatak.engine.attempts_tags nunatak.engine.attempts_tags_loop
  step with attempt_len as ⟨n, en⟩
  step as ⟨cp, _⟩
  refine spec_bind (show _ ⦃ (o : alloc.vec.Vec U8) => bytes o.val = (List.range rq.plan.attempts.length).flatMap fun t =>
    attemptBytes ((signingTags A rq s own other J key).2 (toCap t)) ⦄ from ?_) fun o ho => by step as ⟨w, ew⟩; rw [ew]; exact ho
  refine index_loop (fun y : Span × _ => nunatak.engine.attempts_tags_loop.body m r.roles r.fresh r.old r.attempts sid k k' chi
    y.1 y.2) (fun i o => bytes o.val = (List.range i).flatMap fun t =>
      attemptBytes ((signingTags A rq s own other J key).2 (toCap t))) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' o hi en ho
    have hi' : i.val < rq.plan.attempts.length := by simpa [e] using hi
    have lo : o.val.length = 86 * i.val := by
      rw [← bytes_length, ho]; exact ranges_length _ (fun _ => attemptBytes_length _) _
    simp only [nunatak.engine.attempts_tags_loop.body, en, bind_tc_ok]
    step with attempt_tags_spec K K' h ok hm J hJ hc key i hi' as ⟨v, ev⟩
    have lv : v.val.length = 86 := by rw [← bytes_length, ev, attemptBytes_length]
    step with extend_spec' core.clone.CloneU8 (fun _ => rfl) o v.deref (by rw [deref_val]; scalar_tac) as ⟨w, ew⟩
    step
    exact ⟨_, rfl, by rw [ew, deref_val, bytes_append, ho, ev, List.range_succ, List.flatMap_append]; simp⟩
  · rintro it it' o en ho
    simp only [nunatak.engine.attempts_tags_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [e] using ho⟩
omit [nunatak.Ext] in
theorem own_piece_spec (h : IsPlan r rq.plan) (i : Signer) (b : Bool) (hb : b = decide (i = 0)) :
    nunatak.engine.own_piece r.roles b ⦃ x => x.val = (rq.plan.roles (lacking (pieceOf i))).val ⦄ := by
  subst hb
  fin_cases i
  exacts [(spec_ok _).2 h.roles.2.2, (spec_ok _).2 h.roles.2.1]
theorem signing_tags_spec (keys) {r sid} {rq : Request} {s A key key' own other} (i : Signer) (first : Bool)
    (hi : first = decide (i = 0)) (h : IsPlan r rq.plan) (ok : rq.plan.Ok) (named : bytes sid.val = b64Bytes s)
    (hm : IsMat keys.a A) (a : HoldsSeed keys rq.plan.roles (pieceOf i) key own)
    (b : HoldsSeed keys rq.plan.roles (pieceOf i.rev) key' other) :
    nunatak.engine.signing_tags keys r sid first ⦃ y => let t := signingTags A rq s own other (pieceOf i) key
      y.val.val.length = 6912 + 86 * rq.plan.attempts.length ∧ tagsOf rq.plan.attempts.length (bytes y.val.val) 0 =
        (fun k => encodeTag (t.1 k), fun a => if a.val < rq.plan.attempts.length then encodeAttempt (t.2 a) else 0) ⦄ := by
  have f : rq.plan.attempts.length ≤ 64 := ok.2.2.1
  have l₁ := (rq.plan.roles (lacking (pieceOf i))).2; have l₂ := (rq.plan.roles (lacking (pieceOf i.rev))).2
  unfold nunatak.engine.signing_tags nunatak.tags.Chi.of nunatak.tags.key_masks
  simp only [bind_assoc_eq, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with own_piece_spec h i first hi as ⟨p, ep⟩
  step with own_piece_spec h i.rev (decide (¬ first = true)) (by subst hi; fin_cases i <;> rfl) as ⟨p', ep'⟩
  have a₁ := a.piece; have a₂ := a.seed; have b₂ := b.seed
  rw [← ep, getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)] at a₁
  rw [← ep, getElem!_pos _ _ (by simp; omega)] at a₂
  rw [← ep', getElem!_pos _ _ (by simp; omega)] at b₂
  step as ⟨k, ek⟩
  step as ⟨k', ek'⟩
  have K : Keyed k sid s own := ⟨named, ek ▸ a₂⟩
  have K' : Keyed k' sid s other := ⟨named, ek' ▸ b₂⟩
  obtain ⟨c₁, c₂, -⟩ := K'.seed.batchKey k' sid s rfl named
  step with c₁ as ⟨χ, hχ⟩
  step with c₂ as ⟨μ, hμ⟩
  step as ⟨v, ev⟩
  step as ⟨v', ev'⟩
  step with key_tags_spec ⟨χ⟩ μ.deref v.deref v'.deref (s := key) hχ (deref_val μ ▸ hμ)
    (by rw [deref_val, deref_val, ev, ev']; exact a₁) as ⟨u, hu⟩
  step with encode_tags_spec u.deref (deref_val u ▸ hu) as ⟨o, eo⟩
  step with attempts_tags_spec K K' h ok hm (pieceOf i) (by fin_cases i <;> decide) hχ key as ⟨w, ew⟩
  have lo : o.val.val.length = 6912 := by rw [← bytes_length, eo]; exact ranges_length _ (fun _ => tagBytes_length _) _
  have lw : w.val.val.length = 86 * rq.plan.attempts.length := by
    rw [← bytes_length, ew]; exact ranges_length _ (fun _ => attemptBytes_length _) _
  step with join_two o.val.deref w.val.deref (by rw [deref_val, deref_val]; scalar_tac) as ⟨y, ey⟩
  rw [deref_val, deref_val] at ey
  exact ⟨by rw [ey, List.length_append, lo, lw], by rw [ey, bytes_append, eo, ew]; exact tagsOf_bytes _ _ _⟩

end Refine.Nunatak.Engine
