import Refine.Nunatak.Proof.Signer.OpenFirst
import Refine.Nunatak.Proof.Signer.Exchange
import Refine.Nunatak.Proof.Signer.OpenShape
/-! # open_second -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit bit Slot carryAt)

theorem ex_error {α β : Type} (e : Abort) (f : α → Except Abort β) : (Except.error e >>= f) = .error e := rfl
theorem ex_ok {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem plain_none {y st'} (h : plainStep S I P st y = .ok (none, st')) : st'.mine = st.mine := by
  unfold plainStep at h
  rcases e : (readBody S I P st).run' y with _ | b <;> rw [e] at h
  · cases h
  rcases e' : reply S I P { st with theirs := st.theirs ++ [b] } with _ | _ | out <;>
    simp only [e', ex_error, ex_ok] at h <;> cases h
  rfl
theorem four_lt (n : Slice U8) (l : n.val.length = 4) : number (bytes n.val) < 2 ^ 32 :=
  (number_lt _).trans_eq (by simp [bytes, l])
theorem four_bytes (n : Slice U8) (l : n.val.length = 4) {a b c d : U8} (ha : a = n.val[0]) (hb : b = n.val[1]) (hc : c = n.val[2])
    (hd : d = n.val[3]) {h} : (UScalar.cast .Usize (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d] h))).val =
      number (bytes n.val) := by
  have e : [a, b, c, d] = n.val := by
    subst ha hb hc hd
    exact List.ext_getElem (by simp [l]) fun i h₁ _ => by
      have : i < 4 := h₁
      interval_cases i <;> rfl
  rw [← e, U32.cast_Usize_val_eq, u32_from_le]; rfl
theorem frame_eq (y : Bytes) : (do let n ← cut 4; let part ← cut (number n); pure part : Reader Bytes) y =
    if y.length < 4 then .error .Malformed else if y.length < 4 + number (y.take 4) then .error .Malformed
    else .ok ((y.drop 4).take (number (y.take 4)), y.drop (4 + number (y.take 4))) := by
  split
  · exact bind_error (cut_short ‹_›)
  refine (bind_val (cut_long (by omega))).trans ?_
  split
  · exact cut_short (by simp; omega)
  · exact (cut_long (by simp; omega)).trans (by rw [List.drop_drop])
theorem digests_two (g : Replies) (z : PartTwo gfField etaMac) : List.ofFn (val g (I.digests (.inr z))) =
    g (.digest (I.seedD I.sid).salt I.sid (.dealt z.1)) ::
      List.ofFn fun i => g (.digest (I.seedD I.sid).salt I.sid (.level i (z.2.1 i))) := by
  simp only [Nunatak.Engine.Inputs.digests, val_bind, val_ask, val_pure, List.ofFn_succ, List.ofFn_zero]
  rfl
theorem level_vals {p : Plan} (y : Bytes) (k : Fin 5) (j : Fin 128) :
    (twoOf p y).2.1 k j = levelIn (dealerSlots p) y (dealtLen p) k j := by
  show levelOf _ _ _ j = fieldAt (List.take 32 (List.drop (32 * j.val) _)) 0
  by_cases hj : j.val < Check.count (dealerSlots p) k
  · rw [levelOf_pos hj]
    refine (Agree.field fun n hn => ?_).symm
    rw [bitIn_take (by omega), bitIn_drop, bitIn_take (by omega), bitIn_drop]
    congr 1; omega
  · rw [levelOf_neg hj, List.drop_eq_nil_of_le (by simp; omega)]
    exact (by simp [fieldAt, number, gfOf] : fieldAt (List.take 32 []) 0 = (0 : GF)).symm
theorem unwrap_length {i n T y z} (h : unwrap S I i n T y = .ok z) : z.length ≤ y.length := by
  unfold unwrap at h
  dsimp only at h
  split_ifs at h
  cases h; simp
/-- E₂ answers E₁'s first body from the state of a new signer. -/
theorem answer_second [nunatak.Ext] (W : Words64) (R : Serves S I) (M : Methods S I P) (me : I.me = 1) (hx : Fresh S I P x)
    {swap final last shown} (held : Core S I P (blank P) { x with swap := swap, last := last, peer_final := final, shown_tags := shown })
    (T tags : alloc.vec.Vec U8) (db : bytes T.val = (List.ofFn (val S.ans (I.digests P))).flatMap b64Bytes)
    (ht : HoldsTags I P (bytes tags.val)) (y : Slice U8) (hy : y.val.length < 2 ^ 40) :
    (do let (r, x') ← nunatak.engine.Signer.answer { x with
          swap := swap, last := last, peer_final := final, shown_tags := shown, tags := tags, transcript := T } y
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue o =>
          let r' ← core.option.Option.ok_or o Abort.Order
          let cf' ← core.result.Result.Insts.CoreOpsTry.branch r'
          match cf' with
          | core.ops.control_flow.ControlFlow.Continue z => ok (core.result.Result.Ok (x', z))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (nunatak.engine.Signer × alloc.vec.Vec U8) (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (nunatak.engine.Signer × alloc.vec.Vec U8) (core.convert.FromSame Abort) residual) ⦃ res =>
      match (plainStep S I P (blank P) (bytes y.val) >>= fun o => pure (P, o.1, o.2) : Except Abort (Got × Option Bytes × St)) with
      | .error e => res = .Err e
      | .ok (P, out, st) => ∃ x z, res = .Ok (x, z) ∧ out = some (bytes z.val) ∧ SignerAt S I P st x ∧
          HoldsTags I P (bytes x.tags.val) ⦄ := by
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hx.link
  have dl : T.val.length = 384 := by have := congrArg List.length db; rw [digests_length] at this; simpa [bytes] using this
  have c := held.relink T x.count_sent x.count_got x.swapped x.ended x.peer_ended tags false
  refine WP.spec_bind (answer_spec W R M (st := blank P) (x := { x with
      swap := swap, last := last, peer_final := final, shown_tags := shown, tags := tags, transcript := T }) ⟨c.fixed, c.adding, .inr ⟨rfl, rfl⟩, c.proving,
    ⟨fun z => absurd z (by simp [theirsN, halvesOf, Nunatak.Engine.Inputs.total]), rfl⟩,
    ⟨⟨by rw [told_blank, ← db], by show T.val.length ≤ _; rw [dl]; omega⟩, normal_blank,
      ⟨k₁, k₂, Nat.zero_le _, .inl (by rw [me]; rfl)⟩,
      by simpa using k₃, by simpa [Ended] using k₄, by simpa [Ended] using k₅, fun z => absurd rfl z⟩, rfl, rfl, rfl⟩
    (by simp) y hy) fun ⟨r, x'⟩ ⟨fl, a⟩ => ?_
  rcases e : plainStep S I P (blank P) (bytes y.val) with err | ⟨out, st'⟩ <;> rw [e] at a
  · rcases a with rfl | ⟨rfl, rfl, -⟩ <;> simp [ex_error, core.option.Option.ok_or]
  obtain ⟨tq, at', del, z, rfl, rfl⟩ := a
  rcases z with _ | z
  · exact absurd (del rfl).1 (by rw [plain_none e]; simp)
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair, core.option.Option.ok_or]
  refine (WP.spec_ok _).2 ⟨x', z, rfl, rfl, ?_, (show x'.tags = tags from tq) ▸ ht⟩
  rw [show x' = { x' with failed := false } by rw [← fl.trans k₆]]; exact at'

variable [nunatak.Ext] (W : Words64) (L : Check.GfLaws) (H : Check.Proves Check.gfReading gfInst) (R : Serves S I)
  (M : ∀ P, Methods S I P) {keys : nunatak.engine.Keys} {old : alloc.vec.Vec (alloc.vec.Vec U8)} (B : Starts S I keys old.val)
  (me : I.me = 1)
include W L H R M B me
variable {r sid k} (h : IsPlan r I.rq.plan) (K : Keyed k sid I.sid I.seedD)
include h K
section Rest
variable {v T body : alloc.vec.Vec U8} {sizes : alloc.vec.Vec Usize} {t₁ t₂} {sh : alloc.vec.Vec nunatak.field.Gf256} {p₄ : Usize}
  (hP : .inr (twoOf I.rq.plan (bytes v.val)) = P) (lv : v.val.length < 2 ^ 30)
  (fit : TagsFit I.rq.plan.attempts.length ((bytes v.val).drop (dealtLen I.rq.plan + levelsLen I.rq.plan + 224)))
  (hz : nats sizes.deref.val = (List.range 5).map (32 * Check.count (dealerSlots I.rq.plan) ·))
  (db : bytes T.val = (List.ofFn (val S.ans (I.digests P))).flatMap b64Bytes) (fin : (gf t₁, gf t₂) = (otherFromPart P).1)
  (hsh : sh.val.map gf = .ofFn (otherFromPart P).2) (e₅ : p₄.val = dealtLen I.rq.plan + levelsLen I.rq.plan + 224)
  (lb : body.val.length < 2 ^ 40)
include hP lv fit hz db fin hsh e₅ lb
theorem second_proof_spec {nn c} {nx : Usize} {V : nunatak.proof.Second nunatak.field.Gf256 U8} {vv ll : alloc.vec.Vec U8}
    (both : HoldsBoth I.rq (I.loc P (blank P)) nn c) (nxv : nx.val = dealtLen I.rq.plan)
    (tu : bitsSeq vv.val = (batchTables I.rq fun s k c => Adder.dealerRel₂ s.shape (I.loc P (blank P) s k c)).2.1)
    (tl : bitsSeq ll.val = (batchTables I.rq fun s k c => Adder.dealerRel₂ s.shape (I.loc P (blank P) s k c)).2.2)
    (new : ∀ C given, Check.SideAt (R := Check.gfReading) V.side false
      (batchTables I.rq fun s k c => Adder.dealerRel₂ s.shape (I.loc P (blank P) s k c)).1 vv.deref.val ll.deref.val C given 0) :
    secondProof keys r ⟨old⟩ sid k ⟨v⟩ sizes ⟨T⟩ t₁ t₂ ⟨sh⟩ p₄ ⟨body⟩ nn c nx V ⦃ res =>
      match (plainStep S I P (blank P) (bytes body.val) >>= fun o => pure (P, o.1, o.2) : Except Abort (Got × Option Bytes × St)) with
      | .error e => res = .Err e
      | .ok (P, out, st) => ∃ x z, res = .Ok (x, z) ∧ out = some (bytes z.val) ∧ SignerAt S I P st x ∧
          HoldsTags I P (bytes x.tags.val) ⦄ := by
  have ok := B.tr.2.2
  have ne : I.me ≠ 0 := by rw [me]; decide
  have hs := K.named
  have dv := vec_deref v
  have lv' : v.deref.val.length < 2 ^ 40 := by rw [dv]; omega
  have long : dealtLen I.rq.plan + levelsLen I.rq.plan + 224 ≤ v.val.length := by have := fit.1; simp [bytes] at this; omega
  have tb' : I.dealerTables P (blank P) = batchTables I.rq fun s k c => Adder.dealerRel₂ s.shape (I.loc P (blank P) s k c) := by
    simp only [Nunatak.Engine.Inputs.dealerTables, ne, if_false]
  have fst := batchTables_fst (rq := I.rq) (sized_dealer₂ (I.loc P (blank P)))
  obtain ⟨k₁, k₂⟩ := lane_le (proof := .Dealer) ok
  have ns := dealer_slots I.rq.plan
  rw [← fst] at k₁ k₂ ns
  unfold secondProof
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift, bind_tc_ok]
  refine WP.spec_bind (K.seed.proofDealer I.sid k sid _ 0#u32 rfl hs (by decide) rfl) fun sm ⟨g, hg, dg⟩ => ?_
  let C : Check.Coins Check.gfReading := ⟨(val S.ans (I.dealerCoins (val S.ans (I.digests P)))).1,
    (val S.ans (I.dealerCoins (val S.ans (I.digests P)))).2, 0, Check.drawn Check.gfReading g 0 0⟩
  have cw := congrArg Prod.fst (val_dealerCoins (I := I) S.ans (val S.ans (I.digests P)))
  have cp := congrFun (congrArg Prod.snd (val_dealerCoins (I := I) S.ans (val S.ans (I.digests P))))
  have db' : bytes T.deref.val = _ := vec_deref T ▸ db
  refine WP.spec_bind (check_levels_spec L R.oracles hs db' (by simp) (C := C) cw cp H (M P) (by omega) k₁ rfl v.deref lv'
    sizes.deref (ns ▸ hz) ⟨V, sm, nx⟩ (by rw [ns, offset_five]; show nx.val + levelsLen _ ≤ _; rw [dv]; omega) hg (new C))
    fun _ ⟨c', ex, hV⟩ => ?_
  subst ex
  simp only [res_branch_ok, bind_tc_ok]
  refine WP.spec_bind (last_point_spec R.oracles hs db' (by simp)) fun _ ⟨ρ, ex, hρ⟩ => ?_
  subst ex
  simp only [res_branch_ok, bind_tc_ok]
  obtain ⟨z, e₆, post⟩ := WP.spec_imp_exists (H.second_finish c'.v2 _ _ _ C _ 5 ρ hV trivial (hρ.trans (cp 4).symm))
  simp only [e₆, bind_tc_ok]
  rcases z with q | _
  swap
  · exact post.elim (fun x => absurd rfl x.1) fun x => (point_not_node _ (by
      have w : Check.IsNode gfOf (gf ρ) := x.2.2
      rw [hρ] at w; exact w)).elim
  simp only [res_branch_ok, bind_tc_ok]
  step with to_vec_same (core.clone.CloneallocvecVec core.clone.CloneU8) clone_bytes old.deref as ⟨old', ho'⟩
  step with new_spec (P := P) H R (old := old') (by rw [ho', vec_deref]; exact B) h hs (first := false) (by simp [me]) both as ⟨x, hx⟩
  step with to_vec_same core.clone.CloneU8 (fun _ => rfl) T.deref as ⟨T', hT'⟩
  refine WP.spec_bind (point_bytes L ρ) fun _ ⟨la, ex, hla⟩ => ?_
  subst ex
  simp only [res_branch_ok, bind_tc_ok]
  step with to_vec_same nunatak.field.Gf256.Insts.CoreCloneClone (fun _ => rfl) sh.deref as ⟨sh', hsh'⟩
  step as ⟨tg', htg₂, htg₃⟩
  step as ⟨tags, htags⟩
  have own : val S.ans (I.firstPart P ⟨none, [], [], false⟩) = (gf ρ, gf q.1, gf q.2) := by
    have pq : (gf q.1, gf q.2) = _ := post.2.2.2.2.trans (pair₂_gf k₁ _ _ _ (M := (twoOf I.rq.plan (bytes v.val)).2.1) _ _
      fun k j => by rw [level_vals, ns, dv, ← nxv])
    rw [(M P).first _ (blank P), pq, hρ.trans (cp 4).symm, vec_deref, vec_deref,
      show C.v0 = (I.seedD I.sid).proofDealer 0 from (drawn_gf g 0).trans (dg 0).symm]
    simp only [Nunatak.Engine.Inputs.firstPart, val_bind, val_pure, tb', ← tu, ← tl]
    subst hP; rfl
  have held := hx.core q (t₁, t₂) la sh' (by rw [own, hla]) (by rw [own]) fin
    (by rw [hsh', vec_deref, hsh])
  have tags' : HoldsTags I P (bytes tags.val) := by
    rw [htags, htg₂, e₅, show ∀ n, bytes (v.val.drop n) = (bytes v.val).drop n by simp [bytes, List.map_drop], ← hP]
    exact ⟨fit.1, tail_tags ..⟩
  rw [← vec_deref body]
  exact answer_second W R (M P) me hx held T' tags (by rw [hT', vec_deref]; exact db) tags' body.deref (by rw [vec_deref]; exact lb)
theorem second_body_spec {sp} (hsp : Check.products sp = laneProducts .Dealer I.rq.plan.fresh I.rq.plan.attempts.length) :
    secondBody keys r ⟨old⟩ sid k ⟨v⟩ sizes ⟨T⟩ t₁ t₂ ⟨sh⟩ p₄ ⟨body⟩ sp ⦃ res =>
      match (plainStep S I P (blank P) (bytes body.val) >>= fun o => pure (P, o.1, o.2) : Except Abort (Got × Option Bytes × St)) with
      | .error e => res = .Err e
      | .ok (P, out, st) => ∃ x z, res = .Ok (x, z) ∧ out = some (bytes z.val) ∧ SignerAt S I P st x ∧
          HoldsTags I P (bytes x.tags.val) ⦄ := by
  have ok := B.tr.2.2
  have room := wide_words W
  have ne : I.me ≠ 0 := by rw [me]; decide
  obtain ⟨f₁, -, f₂, f₃, -⟩ := id ok
  simp only [Engine.cap] at f₁ f₂
  have al : r.attempts.len.val = I.rq.plan.attempts.length := h.lengths.2
  have fr := h.fresh
  have hs := K.named
  have dv := vec_deref v
  have lv' : v.deref.val.length < 2 ^ 40 := by rw [dv]; omega
  have long : dealtLen I.rq.plan + levelsLen I.rq.plan + 224 ≤ v.val.length := by have := fit.1; simp [bytes] at this; omega
  unfold secondBody
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift, bind_tc_ok]
  refine WP.spec_bind (second_nonce_spec (P := P) (st := blank P) K h ok ne v.deref (by rw [dv]; omega) (by rw [dv, hP]))
    fun _ ⟨pl, u, nn, ex, hpl, hn', pn, hu, pu⟩ => ?_
  subst ex
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  have w₂ := words_spec .commit
  simp only [reduceCtorEq, decide_false, Bool.false_eq_true, if_false] at w₂
  step with w₂ as ⟨c₁, hc₁⟩
  replace hc₁ : c₁.val = 24 := hc₁
  step as ⟨c₂, hc₂⟩
  replace hc₂ : c₂.val = 24 * I.rq.plan.attempts.length := by rw [hc₂, hc₁, al, Nat.mul_comm]
  have cnt : 8 * dealtCount .Commit * c₂.val = sideLen .commit I.rq.plan.attempts.length := by
    rw [hc₂]; show 8 * 32 * _ = (18 + 14) * _ * 1536 / 8; omega
  have dl' : dealtLen I.rq.plan = pl.val + sideLen .commit I.rq.plan.attempts.length := by rw [hpl]; rfl
  step with dealt_decode_spec .Commit c₂ v.deref pl (by omega) (by omega) as ⟨o, ho⟩
  simp only [cnt] at ho
  rcases o with _ | ⟨d, nx⟩
  · exact absurd ho (by rw [dv]; omega)
  obtain ⟨hnx, -, hd, hdb⟩ := ho
  rw [hc₂] at hd
  rw [dv, hpl] at hdb
  simp only [core.option.Option.ok_or, res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  have pos : 0 < r.attempts.len.val := al ▸ List.length_pos_iff.2 f₃
  step with commit_indices_own K h ok B.keys.2.1 (pieceOf I.me) (by rw [me]; decide) as ⟨ib, hib⟩
  have mk := second_masks_spec K .commit r.attempts.len pos (by omega)
  simp only [rs, al] at mk
  step with mk as ⟨m, hm, em⟩
  step with second_part (side := .Commit) (words := 24 * I.rq.plan.attempts.length) (by omega) hib hd hm
    (decoded .commit f₂ hd hdb) (fun c hc i u v => em c hc (.mask i) (by simpa [planeB] using ⟨u, v⟩)) as ⟨c, hc, hp⟩
  step with hp as ⟨pt, hpt⟩
  simp only [core.slice.Slice.first, vec_deref, bind_tc_ok]
  have both : HoldsBoth I.rq (I.loc P (blank P)) nn c := ⟨hn', pn, by rw [loc_second ne, ← hP]; exact hc⟩
  have sz := sized_dealer₂ (I.loc P (blank P))
  step with tables_spec ok sz hu pu (by rw [loc_second ne, ← hP]; exact hpt) as ⟨vv, ll, tu, tl, lu, lw⟩
  obtain ⟨vv⟩ := vv
  obtain ⟨ll⟩ := ll
  have fst := batchTables_fst (rq := I.rq) sz
  obtain ⟨k₁, k₂⟩ := lane_le (proof := .Dealer) ok
  rw [← fst] at hsp k₁ k₂
  have new (C given) := H.second_new sp vv.deref ll.deref C given ⟨by rw [hsp]; omega, by rw [hsp]; omega⟩
    (fun _ _ => trivial) fun _ _ => trivial
  obtain ⟨x, e, -⟩ := WP.spec_imp_exists (new ⟨0, 0, 0, 0⟩ 0)
  simp only [e, WP.spec_ok, hsp] at new
  simp only [e, bind_tc_ok]
  rcases x with V | _
  swap
  · exact (new ⟨0, 0, 0, 0⟩ 0).2.elim (absurd (vec_deref vv ▸ lu)) (absurd (vec_deref ll ▸ lw))
  simp only [res_branch_ok, bind_tc_ok]
  exact second_proof_spec W L H R M B me h K hP lv fit hz db fin hsh e₅ lb both (by omega) tu tl fun C given => (new C given).2
end Rest
theorem second_part_spec (y part : Slice U8) (a₁ : Usize) (hy : y.val.length < 2 ^ 30) (ha : a₁.val ≤ y.val.length)
    (lp : part.val.length < 2 ^ 30) : secondPart keys r ⟨old⟩ sid k y a₁ part ⦃ res =>
      match (partIn S I (bytes part.val) >>= fun a => step S I a.1 ⟨some a.1, [], [], false⟩ ((bytes y.val).drop a₁.val) >>=
        fun o => pure (a.1, o.1, o.2) : Except Abort (Got × Option Bytes × St)) with
      | .error e => res = .Err e
      | .ok (P, out, st) => ∃ x z, res = .Ok (x, z) ∧ out = some (bytes z.val) ∧ SignerAt S I P st x ∧
          HoldsTags I P (bytes x.tags.val) ⦄ := by
  have ok := B.tr.2.2
  have room := wide_words W
  have ne : I.me ≠ 0 := by rw [me]; decide
  obtain ⟨f₁, -, f₂, f₃, -⟩ := id ok
  simp only [Engine.cap] at f₁ f₂
  have al : r.attempts.len.val = I.rq.plan.attempts.length := h.lengths.2
  have fr := h.fresh
  have hs := K.named
  unfold secondPart
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift, bind_tc_ok]
  refine WP.spec_bind (unseal_part part R ok K ((if_neg ne).mp R.dealt).1 _ (by decide)) fun u ⟨f, pad, hu⟩ => ?_
  rw [partIn_second me ok _ pad.2]
  dsimp only at hu ⊢
  by_cases s₁ : (bytes part.val).length < 32
  · rw [if_pos s₁] at hu ⊢; subst hu; simp only [ex_error, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
  rw [if_neg s₁] at hu ⊢
  split at hu
  · rw [if_pos ‹_›]; subst hu; simp only [ex_error, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
  rw [if_neg ‹_›]
  obtain ⟨⟨v⟩, rfl, hv⟩ := hu
  rw [← hv]
  have lv : v.val.length < 2 ^ 30 := by
    have := congrArg List.length hv
    rw [xorWith_length (by simp [Mldsa.read])] at this; simp [bytes] at this; omega
  clear hv pad
  generalize hE : dealtLen I.rq.plan + levelsLen I.rq.plan = E
  have bad (z : v.val.length < E + 224 ∨ ¬ TagsFit I.rq.plan.attempts.length ((bytes v.val).drop (E + 224))) :
      ¬ ((bytes v.val).length = twoLen I.rq.plan ∧ TagsFit I.rq.plan.attempts.length ((bytes v.val).drop (E + 224))) := fun t =>
    z.elim (fun z => by have := t.1; simp [bytes, twoLen] at this; omega) (· t.2)
  simp only [res_branch_ok, bind_tc_ok]
  step with lane_shape_plan h ok .Dealer as ⟨sp, hsp⟩
  have sum : (nats sp.products.val).sum = dealerSlots I.rq.plan := by rw [← dealer_slots, ← hsp]; rfl
  have cap := dealerSlots_le ok
  step with level_bytes_spec sp ((List.range 5).map (Check.count (dealerSlots I.rq.plan))) (by omega)
    (fun m hm => by have := H.sent m (by omega); rwa [hm, sum] at this)
    ⟨by simp, fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      have := count_le cap (List.mem_range.1 hk); omega⟩ as ⟨sizes, hz⟩
  replace hz : nats sizes.deref.val = (List.range 5).map (32 * Check.count (dealerSlots I.rq.plan) ·) := by
    rw [vec_deref, hz, List.map_map]; rfl
  have dv := vec_deref v
  have lv' : v.deref.val.length < 2 ^ 40 := by rw [dv]; omega
  refine WP.spec_bind (chain_of_spec K ((if_neg ne).mp R.dealt).2 h ok v.deref sizes.deref hz) fun r₂ g₂ => ?_
  simp only [dv, hE] at g₂
  split at g₂
  · rw [if_neg (bad (.inl (by omega)))]; subst g₂; simp only [ex_error, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
  obtain ⟨T, p₁, rfl, e₂, hT⟩ := g₂
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_bind (get_if W v.deref p₁ (by rw [dv]; omega) lv') fun ⟨r₃, p₂⟩ g₃ => ?_
  simp only [dv] at g₃
  split at g₃
  · rw [if_neg (bad (.inl (by omega)))]; subst g₃; simp only [ex_error, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
  obtain ⟨t₁, rfl, ht₁, e₃⟩ := g₃
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_bind (get_if W v.deref p₂ (by rw [dv]; omega) lv') fun ⟨r₄, p₃⟩ g₄ => ?_
  simp only [dv] at g₄
  split at g₄
  · rw [if_neg (bad (.inl (by omega)))]; subst g₄; simp only [ex_error, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
  obtain ⟨t₂, rfl, ht₂, e₄⟩ := g₄
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_bind (gets_if W v.deref p₃ (by rw [dv]; omega) lv') fun ⟨r₅, p₄⟩ g₅ => ?_
  simp only [dv] at g₅
  split at g₅
  · rw [if_neg (bad (.inl (by omega)))]; subst g₅; simp only [ex_error, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
  obtain ⟨⟨sh⟩, rfl, hsh, e₅⟩ := g₅
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  replace e₅ : p₄.val = E + 224 := by omega
  step as ⟨tg, htg, htg'⟩
  have tb : bytes tg.val = (bytes v.val).drop (E + 224) := by rw [htg, e₅]; simp [bytes, List.map_drop]
  step with check_tags_spec tg r.attempts.len (by omega) as ⟨ck, hck⟩
  rw [tb, al] at hck
  split at hck
  swap
  · rw [if_neg (bad (.inr ‹_›))]; subst hck; simp only [ex_error, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
  rename_i fit
  subst hck
  have len' : (bytes v.val).length = twoLen I.rq.plan := by have := fit.1; simp [bytes, twoLen] at this ⊢; omega
  rw [if_pos ⟨len', fit⟩]
  generalize hP : (Sum.inr (twoOf I.rq.plan (bytes v.val)) : Got) = P
  have db : bytes T.val = (List.ofFn (val S.ans (I.digests P))).flatMap b64Bytes := by
    rw [hT, ← hP, digests_two, dv]
  have dl : T.val.length = 384 := by have := congrArg List.length db; rw [digests_length] at this; simpa [bytes] using this
  simp only [res_branch_ok, bind_tc_ok, nunatak.Roles.c]
  step with pair_at keys r.roles.dealer _ h.roles.1 as ⟨kc, hkc⟩
  step as ⟨rest, hr, hr'⟩
  have rb : bytes rest.val = (bytes y.val).drop a₁.val := by rw [hr]; simp [bytes, List.map_drop]
  refine WP.spec_bind ((M P).unframe kc sid true I.other 0#u32 T.deref rest (by rw [hkc, B.keys.2.2.2]) hs
    (by simp [Nunatak.Engine.Inputs.other, me]) (by rw [vec_deref]; omega) (by rw [hr]; simp; omega)) fun r₆ g₆ => ?_
  show _ ⦃ res => match (step S I P (blank P) _ >>= _ : Except Abort (Got × Option Bytes × St)) with
    | .error e => _ | .ok (P, out, st) => _ ⦄
  rw [step_plain, if_neg (by simp), told_blank, ← db, ← rb]
  rw [vec_deref] at g₆
  change match unwrap S I I.other (blank P).theirs.length _ _ with | .error e => _ | .ok z => _ at g₆
  split at g₆ <;> rename_i un <;> rw [un]
  · subst g₆; simp only [ex_error, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
  obtain ⟨⟨body⟩, rfl, hb⟩ := g₆
  simp only [res_branch_ok, bind_tc_ok]
  rw [← hb]
  exact second_body_spec W L H R M B me h K hP lv (hE ▸ fit) hz db (by rw [ht₁, ht₂, e₃, e₂, ← hE, ← hP]; rfl)
    (by rw [hsh, e₄, e₃, e₂, ← hE, ← hP]; rfl) (hE ▸ e₅) (by
      have := unwrap_length un
      rw [← hb, rb] at this
      simp only [bytes, List.length_map, List.length_drop] at this; omega) hsp
omit h K in
theorem open_second_spec (r n₁ n₂) (y : Slice U8) (h : IsPlan r I.rq.plan) (h₁ : bytes n₁.val = b32Bytes I.rq.n₁)
    (h₂ : bytes n₂.val = b32Bytes I.rq.n₂) (hy : y.val.length < 2 ^ 30) : nunatak.engine.open_second keys r n₁ n₂ old y ⦃ res =>
      match (do let n ← cut 4; let part ← cut (number n); pure part : Reader Bytes) (bytes y.val) with
      | .error e => res = .Err e
      | .ok (part, rest) => match (do
          let (P, _) ← partIn S I part
          let (out, st) ← step S I P ⟨some P, [], [], false⟩ rest
          pure (P, out, st) : Except Abort (Got × Option Bytes × St)) with
        | .error e => res = .Err e
        | .ok (P, out, st) => ∃ x z, res = .Ok (x, z) ∧ out = some (bytes z.val) ∧ SignerAt S I P st x ∧
            HoldsTags I P (bytes x.tags.val) ⦄ := by
  have ok := B.tr.2.2
  have room := wide_words W
  have ne : I.me ≠ 0 := by rw [me]; decide
  obtain ⟨f₁, -, f₂, f₃, -⟩ := id ok
  simp only [Engine.cap] at f₁ f₂
  have al : r.attempts.len.val = I.rq.plan.attempts.length := h.lengths.2
  have fr := h.fresh
  have ly : (bytes y.val).length = y.val.length := by simp [bytes]
  rw [frame_eq]
  rw [open_second_eq]
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have party : r.roles.second = keys.party := UScalar.eq_of_val_eq (by rw [h.roles.2.2, B.keys.1, me]; rfl)
  rw [if_neg (by simp [party]), if_neg (by have := B.old.1; have := h.lengths.1; simp; scalar_tac)]
  step with forms.request keys.tr r n₁ n₂ I.rq h ok h₁ h₂ as ⟨rq, hq⟩
  step with R.oracles.sid rq.deref I.rq.n₁ I.rq.n₂ (by rw [vec_deref, hq, B.tr.1]) as ⟨sid, hs⟩
  replace hs : bytes sid.val = b64Bytes I.sid := by rw [hs, B.tr.2.1]
  have piece : nunatak.Roles.b r.roles ⦃ x => x.val = (I.rq.plan.roles (lacking (pieceOf I.me))).val ⦄ :=
    own_piece_spec h I.me false (by simp [me])
  step with piece as ⟨i, hi⟩
  step with pair_at keys i _ hi as ⟨k, hk⟩
  have K : Keyed k sid I.sid I.seedD := ⟨hs, by rw [hk, B.keys.2.2.1]; exact R.seeds.1⟩
  refine WP.spec_bind (take_if W y 0#usize (by simp) (by omega) 4#usize (by simp)) fun ⟨r₀, a₀⟩ g₀ => ?_
  split at g₀
  · rw [if_pos (by scalar_tac)]; subst g₀; simp
  obtain ⟨n, rfl, hn, e₀⟩ := g₀
  replace e₀ : a₀.val = 4 := by scalar_tac
  replace hn : bytes n.val = (bytes y.val).take 4 := hn
  have ln : n.val.length = 4 := by have := congrArg List.length hn; simp [bytes] at this; scalar_tac
  rw [if_neg (by scalar_tac), ← hn]
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨b₀, hb₀⟩
  step as ⟨b₁, hb₁⟩
  step as ⟨b₂, hb₂⟩
  step as ⟨b₃, hb₃⟩
  simp only [Std.lift, bind_tc_ok]
  generalize hl : UScalar.cast .Usize (core.num.U32.from_le_bytes _) = len
  replace hl : len.val = number (bytes n.val) ∧ len.val < 2 ^ 32 := by
    rw [← hl, four_bytes n ln hb₀ hb₁ hb₂ hb₃]; exact ⟨rfl, four_lt n ln⟩
  refine WP.spec_bind (take_if W y a₀ (by scalar_tac) (by omega) len (by omega)) fun ⟨r₁, a₁⟩ g₁ => ?_
  split at g₁
  · rw [if_pos (by omega)]; subst g₁; simp
  obtain ⟨part, rfl, hpart, e₁⟩ := g₁
  rw [if_neg (by omega), ← hl.1, ← e₀, ← hpart, ← e₁]
  simp only [res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  exact second_part_spec W L H R M B me h K y part a₁ hy (by omega) (by
    have := congrArg List.length hpart; simp [bytes] at this; omega)

end Refine.Nunatak.Engine.Exchange
