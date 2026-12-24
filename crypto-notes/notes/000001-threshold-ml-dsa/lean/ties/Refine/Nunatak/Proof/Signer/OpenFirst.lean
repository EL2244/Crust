import Refine.Nunatak.Proof.Signer.OpenPart
import Refine.Nunatak.Proof.Signer.Write
/-! # open_first -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit bit Slot carryAt)

theorem to_vec_same {T : Type} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec i s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec i s fun y _ => h y)
  simp [e]
theorem point_bytes [nunatak.Ext] (L : Check.GfLaws) (ρ) :
    nunatak.engine.coin_bytes (.Point ρ) ⦃ r => ∃ z, r = .Ok z ∧ bytes z.val = fieldBytes (gf ρ) ⦄ := by
  unfold nunatak.engine.coin_bytes
  step as ⟨s, back, hs, hb⟩
  refine WP.spec_bind (L.1.to_bytes ρ s trivial (by simp [hs]; rfl)) fun t h => ?_
  have l : t.val.length = 32 := by
    have := congrArg List.length h
    rw [(L.1.code _).1] at this
    exact (List.length_map _).symm.trans this
  exact (WP.spec_ok _).2 ⟨_, rfl, by rw [hb, Array.from_slice_val _ _ l]; exact h⟩
theorem len_bytes (w : Slice U8) (h : w.val.length < 2 ^ 30) :
    bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 w.len)).val = le 4 w.val.length :=
  (u32_to_le _).trans (congrArg _ (by scalar_tac))
theorem digests_bytes {w : Bytes} (h : 384 ≤ w.length) :
    (List.ofFn fun i : Fin 6 => bitsFrom 512 w (64 * i.val)).flatMap b64Bytes = w.take 384 := by
  have one (a : ℕ) (l : a + 64 ≤ w.length) : b64Bytes (bitsFrom 512 w a) = (w.drop a).take 64 := by
    rw [← b64Bytes_toB64 (x := (w.drop a).take 64) (by simp; omega)]
    refine congrArg _ (funext fun i => ?_)
    simp only [toB64, bitsFrom]
    rw [bitIn_take (by omega), bitIn_drop]; simp
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, Fin.val_zero, Fin.val_succ]
  repeat rw [one _ (by omega)]
  rw [show (384 : ℕ) = 64 + (64 + (64 + (64 + (64 + 64)))) from rfl]
  simp only [List.take_add, List.drop_drop, List.drop_zero, List.append_nil]
  rfl
theorem told_blank : told S I P (blank P) = (List.ofFn (val S.ans (I.digests P))).flatMap b64Bytes := by
  simp [told, transcriptBytes, Nunatak.Engine.Inputs.transcript, interleave]
theorem normal_blank : NormalRun I.rq.plan (I.transcript 0 (blank P).mine (blank P).theirs).2 := by
  simp [NormalRun, Nunatak.Engine.Inputs.transcript, interleave, InTurn]
theorem reply_blank : reply S I P (blank P) = .ok (some (val S.ans (I.nextBody P (blank P)))) := by
  unfold reply
  dsimp only
  rw [if_neg fun h => lt_irrefl _ h.1, if_neg fun h => h.1 rfl, if_neg fun h => by
    have := h.1; rw [nextBody_with] at this; cases this]

theorem open_first_spec [nunatak.Ext] (W : Words64) (L : Check.GfLaws) (H : Check.Proves Check.gfReading gfInst) (R : Serves S I)
    (M : ∀ P, Methods S I P) {keys} {old : alloc.vec.Vec _} (B : Starts S I keys old.val) (me : I.me = 0) (rq y w : Slice U8)
    (hq : bytes rq.val = requestBytes S.tr I.rq) (hy : y.val.length < 2 ^ 30) (hw : w.val.length < 2 ^ 30) :
    nunatak.engine.open_first keys rq old y w ⦃ r => match partIn S I (bytes y.val) with
      | .error e => r = .Err e
      | .ok (P, _) =>
        let out := sent S I P ⟨some P, [], [], false⟩ (val S.ans (I.nextBody P ⟨some P, [], [], false⟩))
        ∃ x z, r = .Ok (x, z) ∧ bytes z.val = le 4 w.val.length ++ bytes w.val ++ out.1 ∧ SignerAt S I P out.2 x ∧
          HoldsTags I P (bytes x.tags.val) ⦄ := by
  have ok := B.tr.2.2
  have room := wide_words W
  obtain ⟨f₁, -, f₂, f₃, -⟩ := id ok
  simp only [Engine.cap] at f₁ f₂
  have short : rq.val.length < 2 ^ 30 := by
    have := requestBytes_length keys.tr ok; rw [B.tr.1, ← hq] at this; simp [bytes] at this; omega
  unfold nunatak.engine.open_first
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with forms.readRequest keys.tr rq short as ⟨o, ho⟩
  rcases o with _ | ⟨r, n₁, n₂⟩
  · exact absurd (B.tr.1 ▸ hq) (ho I.rq ok B.once)
  obtain ⟨rq', h, ok', -, -, e⟩ := ho
  obtain rfl : I.rq = rq' := requestBytes_inj ok ok' (by rw [← e, hq, B.tr.1])
  have al := h.lengths
  have fr := h.fresh
  simp only [core.option.Option.ok_or, res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  have party : r.roles.first = keys.party := UScalar.eq_of_val_eq (by rw [h.roles.2.1, B.keys.1, me]; rfl)
  rw [if_neg (by simp [party]),
    if_neg (by have := B.old.1; simp; scalar_tac)]
  step with R.oracles.sid rq I.rq.n₁ I.rq.n₂ hq as ⟨sid, hs⟩
  replace hs : bytes sid.val = b64Bytes I.sid := by rw [hs, B.tr.2.1]
  have piece : nunatak.Roles.a r.roles ⦃ x => x.val = (I.rq.plan.roles (lacking (pieceOf I.me))).val ⦄ :=
    own_piece_spec h I.me true (by simp [me])
  step with piece as ⟨i, hi⟩
  step with pair_at keys i _ hi as ⟨k, hk⟩
  have K : Keyed k sid I.sid I.seedD := ⟨hs, by rw [hk, B.keys.2.2.1]; exact R.seeds.1⟩
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_bind (unseal_part y R ok K ((if_pos me).mp R.dealt) _ (by decide)) fun u ⟨f, pad, hu⟩ => ?_
  rw [partIn_first me ok _ pad.1]
  dsimp only at hu ⊢
  by_cases s₁ : (bytes y.val).length < 32
  · rw [if_pos s₁] at hu ⊢; subst hu; simp
  rw [if_neg s₁] at hu ⊢
  split at hu
  · rw [if_pos ‹_›]; subst hu; simp
  rw [if_neg ‹_›]
  obtain ⟨⟨v⟩, rfl, hv⟩ := hu
  rw [← hv]
  have lv : v.val.length < 2 ^ 30 := by
    have := congrArg List.length hv
    rw [xorWith_length (by simp [Mldsa.read])] at this; simp [bytes] at this; omega
  have bad (z : v.val.length < 608 ∨ ¬ TagsFit I.rq.plan.attempts.length ((bytes v.val).drop 608)) :
      ¬ ((bytes v.val).length = oneLen I.rq.plan ∧ TagsFit I.rq.plan.attempts.length ((bytes v.val).drop 608)) := fun t =>
    z.elim (fun z => by have := t.1; simp [bytes, oneLen] at this; omega) (· t.2)
  simp only [res_branch_ok, bind_tc_ok]
  have five := levels5
  step as ⟨a₁, h₁⟩
  step as ⟨a₂, h₂⟩
  have dv := vec_deref v
  have lv' : v.deref.val.length < 2 ^ 40 := by rw [dv]; omega
  refine WP.spec_bind (take_if W v.deref 0#usize (by simp) lv' a₂ (by omega)) fun ⟨r₁, p₁⟩ g₁ => ?_
  replace h₂ : a₂.val = 384 := by omega
  simp only [dv, h₂] at g₁
  split at g₁
  · rw [if_neg (bad (.inl (by scalar_tac)))]; subst g₁; simp
  obtain ⟨d, rfl, hd, e₁⟩ := g₁
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_bind (get_if W v.deref p₁ (by rw [dv]; scalar_tac) lv') fun ⟨r₂, p₂⟩ g₂ => ?_
  simp only [dv] at g₂
  split at g₂
  · rw [if_neg (bad (.inl (by scalar_tac)))]; subst g₂; simp
  obtain ⟨t₁, rfl, ht₁, e₂⟩ := g₂
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_bind (get_if W v.deref p₂ (by rw [dv]; scalar_tac) lv') fun ⟨r₃, p₃⟩ g₃ => ?_
  simp only [dv] at g₃
  split at g₃
  · rw [if_neg (bad (.inl (by scalar_tac)))]; subst g₃; simp
  obtain ⟨t₂, rfl, ht₂, e₃⟩ := g₃
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_bind (gets_if W v.deref p₃ (by rw [dv]; scalar_tac) lv') fun ⟨r₄, p₄⟩ g₄ => ?_
  simp only [dv] at g₄
  split at g₄
  · rw [if_neg (bad (.inl (by scalar_tac)))]; subst g₄; simp
  obtain ⟨⟨sh⟩, rfl, hsh, e₄⟩ := g₄
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  replace e₁ : p₁.val = 384 := by scalar_tac
  replace e₂ : p₂.val = 416 := by omega
  replace e₃ : p₃.val = 448 := by omega
  replace e₄ : p₄.val = 608 := by omega
  step as ⟨tg, htg, htg'⟩
  have tb : bytes tg.val = (bytes v.val).drop 608 := by rw [htg, e₄]; simp [bytes, List.map_drop]
  step with check_tags_spec tg r.attempts.len (by scalar_tac) as ⟨ck, hck⟩
  rw [tb, show r.attempts.len.val = I.rq.plan.attempts.length from al.2] at hck
  split at hck
  swap
  · rw [if_neg (bad (.inr ‹_›))]; subst hck; simp
  rename_i fit
  subst hck
  have len : (bytes v.val).length = oneLen I.rq.plan := by have := fit.1; simp [bytes, oneLen] at this ⊢; scalar_tac
  rw [if_pos ⟨len, fit⟩]
  simp only [res_branch_ok, bind_tc_ok]
  generalize hP : (Sum.inl (oneOf I.rq.plan (bytes v.val)) : Got) = P
  have pos : 0 < r.attempts.len.val := by have := List.length_pos_iff.2 f₃; scalar_tac
  step with first_nonce_spec (P := P) (st := blank P) K h ok me as ⟨n, u, hn, pn, hu, pu⟩
  step with commit_indices_own K h ok B.keys.2.1 (pieceOf I.me) (by rw [me]; decide) as ⟨ia, hia⟩
  have dr := first_draws_spec K .commit r.attempts.len pos (by scalar_tac)
  simp only [rs, show r.attempts.len.val = I.rq.plan.attempts.length from al.2] at dr
  step with dr as ⟨dw, hdw, ed⟩
  step with first_part (side := .Commit) (words := 24 * I.rq.plan.attempts.length) (by omega) hia hdw
    (fun c hc l hl => ed c hc l (used_plane .commit l hl)) as ⟨c, hc, hp⟩
  step with hp as ⟨pt, hpt⟩
  simp only [core.slice.Slice.first, vec_deref, bind_tc_ok]
  have both : HoldsBoth I.rq (I.loc P (blank P)) n c := ⟨hn, pn, by rw [loc_first me]; exact hc⟩
  have sz := sized_dealer₁ (I.loc P (blank P))
  have tb' : I.dealerTables P (blank P) = batchTables I.rq fun s k c => Adder.dealerRel₁ s.shape (I.loc P (blank P) s k c) := by
    simp only [Nunatak.Engine.Inputs.dealerTables, me, if_true]
  step with tables_spec ok sz hu pu (by rw [loc_first me]; exact hpt) as ⟨uu, ll, tu, tl, lu, lw⟩
  obtain ⟨uu⟩ := uu
  obtain ⟨ll⟩ := ll
  step with lane_shape_plan h ok .Dealer as ⟨sp, hsp⟩
  have fst := batchTables_fst (rq := I.rq) sz
  obtain ⟨c₁, c₂⟩ := lane_le (proof := .Dealer) ok
  rw [← fst] at hsp c₁ c₂
  have new (C given) := H.first_new sp uu.deref ll.deref C given ⟨by rw [hsp]; omega, by rw [hsp]; omega⟩
    (fun _ _ => trivial) fun _ _ => trivial
  obtain ⟨x, e, -⟩ := WP.spec_imp_exists (new ⟨0, 0, 0, 0⟩ 0)
  simp only [e, WP.spec_ok, hsp] at new
  simp only [e, bind_tc_ok]
  rcases x with V | _
  swap
  · exact (new ⟨0, 0, 0, 0⟩ 0).2.elim (absurd (vec_deref uu ▸ lu)) (absurd (vec_deref ll ▸ lw))
  simp only [res_branch_ok, bind_tc_ok]
  refine WP.spec_bind (K.seed.proofDealer I.sid k sid _ 0#u32 rfl hs (by decide) rfl) fun sm ⟨g, hg, dg⟩ => ?_
  have gs : val S.ans (I.digests P) = fun i : Fin 6 => bitsFrom 512 (bytes v.val) (64 * i.val) := by subst hP; rfl
  have db : bytes d.val = (List.ofFn (val S.ans (I.digests P))).flatMap b64Bytes := by
    rw [gs, digests_bytes (by rw [len, oneLen]; omega), hd]; rfl
  let C : Check.Coins Check.gfReading := ⟨(val S.ans (I.dealerCoins (val S.ans (I.digests P)))).1,
    (val S.ans (I.dealerCoins (val S.ans (I.digests P)))).2, Check.drawn Check.gfReading g 0 (Check.offset
      (batchTables I.rq fun s k c => Adder.dealerRel₁ s.shape (I.loc P (blank P) s k c)).1.sum 4), 0⟩
  have cw := congrArg Prod.fst (val_dealerCoins (I := I) S.ans (val S.ans (I.digests P)))
  have cp := congrFun (congrArg Prod.snd (val_dealerCoins (I := I) S.ans (val S.ans (I.digests P))))
  refine WP.spec_bind (first_levels_spec L R.oracles hs db (by simp) (C := C) cw cp H (by omega) rfl hg (new C _).2) fun _ ⟨V', ex, hV⟩ => ?_
  subst ex
  simp only [res_branch_ok, bind_tc_ok]
  refine WP.spec_bind (last_point_spec R.oracles hs db (by simp)) fun _ ⟨ρ, ex, hρ⟩ => ?_
  subst ex
  simp only [res_branch_ok, bind_tc_ok]
  obtain ⟨z, e₅, post⟩ := WP.spec_imp_exists (H.first_finish V' _ _ _ C g 0 5 ρ hV trivial (hρ.trans (cp 4).symm) rfl)
  simp only [e₅, bind_tc_ok]
  rcases z with q | _
  swap
  · exact post.elim (fun x => absurd rfl x.1) fun x => (point_not_node _ (by
      have w : Check.IsNode gfOf (gf ρ) := x.2.2
      rw [hρ] at w; exact w)).elim
  simp only [res_branch_ok, bind_tc_ok]
  step with to_vec_same (core.clone.CloneallocvecVec core.clone.CloneU8) clone_bytes old.deref as ⟨old', ho'⟩
  step with new_spec (P := P) H R (old := old') (by rw [ho', vec_deref]; exact B) h hs (first := true) (by simp [me]) both as ⟨x, hx⟩
  step as ⟨T, hT⟩
  refine WP.spec_bind (point_bytes L ρ) fun _ ⟨la, ex, hla⟩ => ?_
  subst ex
  simp only [res_branch_ok, bind_tc_ok]
  step with to_vec_same nunatak.field.Gf256.Insts.CoreCloneClone (fun _ => rfl) sh.deref as ⟨sh', hsh'⟩
  step as ⟨tg', htg₂, htg₃⟩
  step as ⟨tags, htags⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  have own : val S.ans (I.firstPart P ⟨none, [], [], false⟩) = (gf ρ, gf q.1, gf q.2) := by
    have pq : (gf q.1, gf q.2) = _ := post.2.2.2.2.trans (pair₁_gf c₁ _ _ _ _ fun j => (dg j).trans (drawn_gf g j).symm)
    rw [(M P).first _ (blank P), pq, hρ.trans (cp 4).symm, vec_deref, vec_deref]
    simp only [Nunatak.Engine.Inputs.firstPart, val_bind, val_pure, tb', ← tu, ← tl]
    subst hP; rfl
  have core := (hx.core q (t₁, t₂) la sh' (by rw [own, hla]) (by rw [own]) (by rw [ht₁, ht₂, e₁, e₂, ← hP]; rfl)
    (by rw [hsh', vec_deref, hsh, e₃, ← hP]; rfl)).relink T x.count_sent x.count_got x.swapped x.ended x.peer_ended tags x.failed
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hx.link
  have dl : d.val.length = 384 := by have := congrArg List.length db; rw [digests_length] at this; simpa [bytes] using this
  refine WP.spec_bind (write_spec W R (M P) (st := blank P) (hs := []) ⟨(M P).at_ _ _ core, ⟨IsHalves.nil, rfl⟩,
    fun z => absurd z (by simp [theirsN, halvesOf, Nunatak.Engine.Inputs.total]), ⟨by rw [told_blank, ← db, ← hT],
      by show T.val.length ≤ _; rw [hT, dl]; omega⟩, normal_blank, ⟨k₁, k₂, Nat.zero_le _⟩,
    ⟨by simpa using k₃, by simpa [Ended] using k₄, by simpa [Ended] using k₅, fun z => absurd rfl z⟩, by rw [me]; rfl, rfl, rfl⟩)
    fun ⟨r', x', _⟩ ⟨fl, wrote⟩ => ?_
  rw [reply_blank] at wrote
  obtain ⟨tq, at', z, rfl, -, hz⟩ := wrote
  have zl : z.val.length ≤ 2 ^ 19 := by
    have := congrArg List.length hz
    have b := nextBody_length (S := S) (P := P) (st := blank P) ok
    simp only [sent, wrap, xorWith, List.length_zipWith, List.length_append, bodyMac, List.length_ofFn, bytes, List.length_map] at this
    omega
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨m₁, hm₁⟩
  have l₁ : m₁.val.length = 4 := by rw [hm₁]; simp
  step as ⟨m₂, hm₂⟩
  have l₂ : m₂.val.length + z.deref.val.length ≤ Usize.max := by rw [hm₂, vec_deref, List.length_append]; omega
  step as ⟨m₃, hm₃⟩
  refine ⟨x', m₃, rfl, ?_, ?_, ?_⟩
  · rw [← hz, hm₃, hm₂, hm₁]
    simp only [bytes, List.map_append, vec_deref]
    congr 2
    simpa [bytes] using len_bytes w hw
  · rw [show x' = { x' with failed := false } by rw [← fl.trans k₆]]; exact at'
  · rw [show x'.tags = tags from tq, htags, htg₂, e₄, show bytes (v.val.drop 608) = (bytes v.val).drop (384 + 224) by
      simp [bytes, List.map_drop], ← hP]
    exact ⟨fit.1, tail_tags ..⟩

end Refine.Nunatak.Engine.Exchange
