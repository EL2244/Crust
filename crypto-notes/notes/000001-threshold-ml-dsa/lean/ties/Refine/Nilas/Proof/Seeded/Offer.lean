import Refine.Nilas.Proof.Seeded.Plan
import Refine.Nilas.Proof.Game.All
import Refine.Nilas.Proof.Bodies
/-! # Draws on the streams: the relations do not see them, and Offer and Commit read them at their inputs -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
open Refine.Nilas.Code

section
variable (O : Oracles) (d : Spot → Fresh) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes)
theorem streams_g {l : Bytes} (h : l ≠ label "nilas/draw-share" ∧ l ≠ label "nilas/draw-nonce") :
    (streams O d).g l = O.g l := by
  funext x; simp only [streams, if_neg h.1, if_neg h.2]
theorem streams_share (x : Bytes) : (streams O d).g (label "nilas/draw-share") x = stream (d (false, x)) := by
  simp only [streams]; rfl
theorem streams_nonce (x : Bytes) : (streams O d).g (label "nilas/draw-nonce") x = stream (d (true, x)) := by
  simp only [streams, if_neg (by decide : label "nilas/draw-nonce" ≠ label "nilas/draw-share")]; rfl
theorem ans_streams (b : ℕ) : ans (streams O d) set b = ans O set b := by
  funext x
  cases x <;> rfl
theorem aOf_streams : aOf (streams O d) = aOf O := by
  simp only [aOf]; rw [streams_g O d (by decide)]; rfl
theorem groupIs_streams (grp) : GroupIs (streams O d) grp P L set ↔ GroupIs O grp P L set := by
  simp only [GroupIs, ans_streams, aOf_streams]
theorem holdsOffer_streams (x r) : HoldsOffer (streams O d) set P L x r ↔ HoldsOffer O set P L x r := by
  simp only [HoldsOffer, Base, ans_streams, aOf_streams]
theorem holdsShare_streams (x r o) : HoldsShare (streams O d) set P L x r o ↔ HoldsShare O set P L x r o := by
  simp only [HoldsShare, Base, ans_streams, aOf_streams]
theorem holdsOpened_streams (x r) : HoldsOpened (streams O d) set P L x r ↔ HoldsOpened O set P L x r := by
  simp only [HoldsOpened, holdsShare_streams]
theorem holdsSigner_streams (x r) : HoldsSigner (streams O d) set P L x r ↔ HoldsSigner O set P L x r := by
  simp only [HoldsSigner, holdsShare_streams, aOf_streams]; rfl
end

attribute [local irreducible] stream
variable {w : params.Row} {row : ShortLived.Row}
theorem shareDraw_streams (h : RowIs w row) (O : Oracles) (d : Spot → Fresh) (seed lasting : Bytes) (hl : Dig) (i : ℕ) :
    shareDraw (streams O d) w seed lasting hl i = Code.shareOf row (d (false, seed ++ lasting ++ List.ofFn hl ++ Nilas.le 1 i)) := by
  obtain ⟨-, h1, h2, -⟩ := h
  simp only [shareDraw, streams_share, (weights_of h1).1, (weights_of h2).1]
  rw [drawnVec_first h1 _ (by omega), drawnVec_first h2 _ le_rfl]
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · exact getD_first _ (by have := j.isLt; omega)
  · exact getD_first _ (by have := j.isLt; omega)
theorem nonceDraw_streams (h : RowIs w row) (O : Oracles) (d : Spot → Fresh) (seed hedge : Bytes) (kid : Dig) (made : ℕ) :
    nonceDraw (streams O d) w seed hedge kid made = Code.nonceOf row (d (true, seed ++ hedge ++ List.ofFn kid ++ Nilas.le 4 made)) := by
  obtain ⟨-, -, -, h1, h2, -⟩ := h
  simp only [nonceDraw, streams_nonce, (weights_of h1).1, (weights_of h2).1]
  rw [drawnVec_first h1 _ (by omega), drawnVec_first h2 _ le_rfl]
  exact Prod.ext rfl (funext fun j => getD_first _ (by have := j.isLt; omega))

/-! ## The hedge of fresh bytes -/
theorem stream_lt {N : ℕ} (D : Fin N → Fin 256) {j : ℕ} (h : j < N) : stream D j = D ⟨j, h⟩ := by
  unfold stream; rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
theorem stream_ge {N : ℕ} (D : Fin N → Fin 256) {j : ℕ} (h : N ≤ j) : stream D j = 0 := by
  unfold stream; rw [List.getD_eq_default _ _ (by simpa using h)]
theorem stream_patch (D : Fresh) (n : Dig) {j : ℕ} (h : j < 48 ∨ 112 ≤ j) : stream (patch D n) j = stream D j := by
  by_cases hj : j < 270448
  · rw [stream_lt _ hj, stream_lt _ hj, patch, dif_neg (by simp only; omega)]
  · rw [stream_ge _ (by omega), stream_ge _ (by omega)]
theorem stream_hedge (D : Fresh) (j : Fin 64) : stream D (48 + j.val) = hedgeOf D j := by
  rw [stream_lt _ (by omega)]; rfl
theorem hedgeOf_patch (D : Fresh) (n : Dig) : hedgeOf (patch D n) = n := by
  funext j
  simp only [hedgeOf, patch, dif_pos (show 48 ≤ 48 + j.val ∧ 48 + j.val < 112 by omega)]
  congr 1; ext; simp
theorem patch_hedgeOf (D : Fresh) : patch D (hedgeOf D) = D := by
  funext j
  unfold patch hedgeOf
  split_ifs with h
  · congr 1; ext; simp only; omega
  · rfl
theorem patch_patch (D : Fresh) (n n' : Dig) : patch (patch D n) n' = patch D n' := by
  funext j
  unfold patch
  split_ifs <;> rfl
variable {Y : Setting}
theorem shareOf_patch (ok : Y.Ok) (D : Fresh) (n : Dig) :
    ((Code.shareOf Y.row (patch D n)).1, (Code.shareOf Y.row (patch D n)).2.1) = ((Code.shareOf Y.row D).1, (Code.shareOf Y.row D).2.1) := by
  have hrow := List.mem_of_find?_eq_some ok
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun j => stream_patch D n (.inl j.isLt))
  all_goals
    simp only [Code.shareOf]
    refine congrArg _ (funext fun m => funext fun b => stream_patch D n (.inr ?_))
    unfold Code.place
    omega
theorem shareFrom_patch (ok : Y.Ok) (D : Fresh) (n : Dig) : Y.shareFrom (patch D n) = Y.shareFrom D := by
  rw [shareFrom_eq ok, shareFrom_eq ok, shareOf_patch ok]
theorem shareOf_hedge (D : Fresh) : (Code.shareOf row D).2.2 = hedgeOf D := funext (stream_hedge D)

/-! ## Inputs -/
theorem put_rest64 (a n b : Dig) (t : Bytes) : put 64 n (rest a b t) = List.ofFn a ++ List.ofFn n ++ List.ofFn b ++ t := by
  simp only [put, rest, List.append_assoc]
  rw [List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)]
theorem put_rest0 (a n b : Dig) (t : Bytes) : put 0 n (rest a b t) = List.ofFn n ++ List.ofFn a ++ List.ofFn b ++ t := by
  simp [put, rest]
theorem ofFn_fixed64 (x : Std.Array U8 64#usize) : List.ofFn (Rust.fixed 64 x.val) = bytes x.val :=
  ofFn_fix _ _ (by rw [bytes_length]; exact x.property)

/-! ## Offer and Commit on the streams -/
variable (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party)
theorem offer_step_streams (H : Claim) (ok : Y.Ok) (hS : Streams C.toOutside) {p : ℕ} {x : Slice U8} {i : U8}
    {id : certificate.Identity} (hl : Listed Y (bytes x.val) i.val (bytes id.public.val)) (hid : ∃ u ∈ ps[p]?, u.id = some id)
    (d : Spot → Fresh) (seed lasting : Dig) (D : Fresh)
    (hD : Y.shareFrom D = Y.shareFrom (d (false, List.ofFn seed ++ List.ofFn lasting ++
      List.ofFn (ans (C.O g a) Y.set Y.row.b (.list (listOf (bytes x.val)).1)) ++ Nilas.le 1 i.val))) :
    ∃ r v, @offer (C.X (streams (C.O g a) d)) (C.O g a).domain (seed, D) lasting p id x i =
      some (some (.Ok (List.ofFn v.2.1 ++ bodyBytes v.2.2)), some r) ∧
    eval g (Nilas.offer Y.P a p (listOf (bytes x.val)).1 i.val (Y.shareFrom D).1 (Y.shareFrom D).2) = some v ∧
    RowFor r.grp.row Y.T ∧ (∃ y, r.stage = .offer y ∧ fixed 64 y.secret.hedge.val = hedgeOf (d (false, List.ofFn seed ++
      List.ofFn lasting ++ List.ofFn (ans (C.O g a) Y.set Y.row.b (.list (listOf (bytes x.val)).1)) ++ Nilas.le 1 i.val))) ∧
    ∀ π : Equiv.Perm Fresh, π (invFun Y.shareFrom (Y.shareFrom D)) = D →
      RunRel (C.O g a) ps r ⟨p, 0, 0, fun _ => none, (seed, π), fun _ => none, []⟩ v.1 := by
  obtain ⟨wf, hset, hT, hkey⟩ := hl
  obtain ⟨-, -, -, -, -, -, H⟩ := H
  have runs := hS g a d
  obtain ⟨-, -, ⟨-, -, hg⟩, -, H⟩ := H (streams (C.O g a) d)
  obtain ⟨res, e1, h1⟩ := WP.spec_imp_exists (hg _ x (arr 32#usize (C.O g a).domain) runs (fixed_arr 32#usize _))
  rcases res with grp | k
  swap; · exact absurd wf h1.2
  obtain ⟨-, hrow, hgrp⟩ := h1
  rw [hT] at hrow hgrp
  have hr := rowIs_of ok hrow
  have hgrp := hgrp Y.row.share Y.row.nonce
  rw [paramsOf_eq hr, hset] at hgrp
  obtain ⟨res, e2, h2⟩ := WP.spec_imp_exists ((H Y.set Y.P _).1 _ grp i (arr 64#usize seed) (arr 64#usize lasting) p runs hgrp)
  rcases res with ⟨y, reply⟩ | k
  swap
  · refine absurd ?_ h2.2
    unfold Nilas.Committee.key at hkey
    split at hkey; · cases hkey
    have := (List.getElem?_eq_some_iff.1 hkey).1
    have := hgrp.1.2.2.2.2
    omega
  simp only [bytes_arr64, shareDraw_streams hr, ans_streams, aOf_streams, C.matrix g a] at h2
  have hD' : Y.shareFrom D = ((Code.shareOf Y.row _).1, (Code.shareOf Y.row _).2.1) := hD.trans (shareFrom_eq ok _)
  have hh := h2.1
  rw [shareOf_hedge] at hh
  rw [hD']
  generalize Code.shareOf Y.row _ = dd at h2 hD'
  obtain ⟨-, h2⟩ := h2
  split at h2
  swap; · exact h2.elim
  next r cm body e =>
  have e' := on_tables a C g (within_offer _ a ⟨hgrp.1, hgrp.2.2.2.2.1⟩ i.bv.isLt) e
  obtain ⟨er, e3, e4, e5, e6, e7⟩ := offer_fields e
  dsimp only at er e3 e4 e5 e6 e7
  refine ⟨⟨p, id, grp, .offer y, fun _ => none, [], (seed, D), fun _ => none⟩, (r, cm, body), ?_, e', hrow, ⟨y, rfl, hh⟩,
    fun π hπ => ⟨rfl, er.1, er.2.1 ▸ (groupIs_streams ..).1 hgrp, ⟨hrow, hid, by rw [er.2.1, e3]; exact hkey, ?_⟩,
      er.2.2.symm, ⟨rfl, er.2.1 ▸ (holdsOffer_streams ..).1 h2.1⟩, fun _ => rfl⟩⟩
  · simp only [offer, value_ok e1, value_ok e2, Option.bind_some, Option.map_some, h2.2]
  · refine ⟨by simp only [NoteE.drawn, LotE.drawn, e4, e5, hπ]; rfl, ⟨D, by rw [e4, e5]; exact hD'⟩, ?_, ?_⟩
    · rw [e6]; nofun
    · rw [e7]; nofun

theorem commit_step_streams (H : Claim) (ok : Y.Ok) (hS : Streams C.toOutside) {r : Run} {t : NoteE}
    {z : Nilas.Run Bytes Y.P.b} (h : RunRel (C.O g a) ps r t z) (d : Spot → Fresh) (seed : Dig) (D : Fresh) {sh : party.Share}
    (hsh : shareOf r.stage = some sh) (hD : Y.nonceFrom D = Y.nonceFrom (d (true, List.ofFn seed ++
      List.ofFn (fixed 64 sh.secret.hedge.val) ++ List.ofFn (fixed 64 sh.kid.val) ++ Nilas.le 4 sh.made.val))) :
    ∃ u v, @commit (C.X (streams (C.O g a) d)) (seed, D) r = some u ∧
    eval g (Nilas.commit Y.P a (Y.nonceFrom D).1 (Y.nonceFrom D).2 z) = some v ∧
    (∀ sh' ∈ shareOf u.2.stage, sh'.secret.hedge = sh.secret.hedge) ∧
    ∀ π : Equiv.Perm Fresh, π (invFun Y.nonceFrom (Y.nonceFrom D)) = D → Committed ps (C.O g a) t (seed, π) u v := by
  obtain ⟨h1, h2, hg, hrow, hm, hst, hh⟩ := h
  have hr := rowIs_of ok hrow.1
  have runs := hS g a d
  have H := ((H.2.2.2.2.2.2 (streams (C.O g a) d)).2.2.2.2 Y.set Y.P z.L).2.2.1
  have hi : ∀ {x o}, HoldsShare (C.O g a) Y.set Y.P z.L x z o → z.i < 256 := fun h => by
    have := h.1.2.2.1; have := h.1.2.2.2.2; have := hg.1.2.2.1; omega
  cases e : r.stage with
  | offer x => rw [e] at hsh; cases hsh
  | gone => rw [e] at hsh; cases hsh
  | opened x =>
    rw [e] at hst hsh
    obtain rfl : x.share = sh := Option.some.inj hsh
    obtain ⟨h0, hx⟩ := hst
    obtain ⟨⟨res, y⟩, e1, hy, o, ho, h3⟩ := WP.spec_imp_exists (H.1 _ r.grp x z (arr 64#usize seed) runs
      ((groupIs_streams ..).2 hg) ((holdsOpened_streams ..).2 hx))
    obtain ⟨o', ho', -, sh, -⟩ := hx
    obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
    have hmade : x.share.made.val = z.made := sh.2.2.2.2.2.2.2.2.2.2.2.1
    have hkid : fixed 64 x.share.kid.val = o'.kid := sh.2.2.2.2.2.2.2.1
    have hD' := hD.trans (nonceFrom_eq ok _)
    rw [hmade, hkid, ofFn_fixed64] at hD'
    simp only [bytes_arr64, nonceDraw_streams hr, ans_streams, aOf_streams, C.matrix g a, holdsOpened_streams] at h3
    rw [← hD'] at h3
    have hp : x.share.place.val = z.place o'.S := sh.2.2.2.2.2.1
    split at h3
    · next cm pad r' n reply ev =>
      obtain ⟨w, c, ew⟩ | ⟨_, ew⟩ := commit_cases a ev <;> cases ew
      obtain ⟨k1, ⟨c', k2, k3⟩, k4⟩ := h3
      obtain rfl := Option.some.inj ((update_self z.made _ z.nonces).symm.trans k2)
      refine ⟨keep { r with stage := .opened y } x.share.made.val (seed, D) (.Ok (n, reply)), _,
        by simp only [commit, e, value_ok e1, Option.map_some], on_tables a C g (within_commit _ a (hi sh)) ev,
        fun sh' e' => by cases e'; exact hy, fun π hπ => ⟨congrArg (fun b => some (core.result.Result.Ok b)) k4, h1, h2, hg,
          ⟨hrow.1, by simpa only [keep, hmade, hm] using hrow.2.commit ps hπ⟩, congrArg (· + 1) hm,
        ⟨h0, k1⟩, fun j => ?_⟩⟩
      simpa only [keep, hmade, hm] using held_commit hh ho (hp ▸ k3) j
    · next k r' k' ev =>
      obtain ⟨w, c, ew⟩ | ⟨_, ew⟩ := commit_cases a ev <;> cases ew
      exact ⟨(_, { r with stage := .opened y }), _, by simp only [commit, e, value_ok e1, Option.map_some]; rfl,
        on_tables a C g (within_commit _ a (hi sh)) ev, fun sh' e' => by cases e'; exact hy,
        fun _ _ => ⟨congrArg (fun b => some (core.result.Result.Err b)) (refusal_abortOf h3.1).symm, h1, h2, hg, hrow, hm,
        ⟨h0, h3.2⟩, hh⟩⟩
    · exact h3.elim
  | signer x =>
    rw [e] at hst hsh
    obtain rfl : x.share = sh := Option.some.inj hsh
    obtain ⟨h0, hx, hv⟩ := hst
    obtain ⟨⟨res, y⟩, e1, hy, o, ho, h3⟩ := WP.spec_imp_exists (H.2 _ r.grp x z (arr 64#usize seed) runs
      ((groupIs_streams ..).2 hg) ((holdsSigner_streams ..).2 hx))
    obtain ⟨o', _, ho', -, sh, -⟩ := hx
    obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
    have hmade : x.share.made.val = z.made := sh.2.2.2.2.2.2.2.2.2.2.2.1
    have hkid : fixed 64 x.share.kid.val = o'.kid := sh.2.2.2.2.2.2.2.1
    have hD' := hD.trans (nonceFrom_eq ok _)
    rw [hmade, hkid, ofFn_fixed64] at hD'
    simp only [bytes_arr64, nonceDraw_streams hr, ans_streams, aOf_streams, C.matrix g a, holdsSigner_streams] at h3
    rw [← hD'] at h3
    have hp : x.share.place.val = z.place o'.S := sh.2.2.2.2.2.1
    split at h3
    · next cm pad r' n reply ev =>
      obtain ⟨w, c, ew⟩ | ⟨_, ew⟩ := commit_cases a ev <;> cases ew
      obtain ⟨k1, ⟨c', k2, k3⟩, k4⟩ := h3
      obtain rfl := Option.some.inj ((update_self z.made _ z.nonces).symm.trans k2)
      refine ⟨keep { r with stage := .signer y } x.share.made.val (seed, D) (.Ok (n, reply)), _,
        by simp only [commit, e, value_ok e1, Option.map_some], on_tables a C g (within_commit _ a (hi sh)) ev,
        fun sh' e' => by cases e'; exact hy, fun π hπ => ⟨congrArg (fun b => some (core.result.Result.Ok b)) k4, h1, h2, hg,
          ⟨hrow.1, by simpa only [keep, hmade, hm] using hrow.2.commit ps hπ⟩, congrArg (· + 1) hm,
        ⟨h0, k1, hv⟩, fun j => ?_⟩⟩
      simpa only [keep, hmade, hm] using held_commit hh ho (hp ▸ k3) j
    · next k r' k' ev =>
      obtain ⟨w, c, ew⟩ | ⟨_, ew⟩ := commit_cases a ev <;> cases ew
      exact ⟨(_, { r with stage := .signer y }), _, by simp only [commit, e, value_ok e1, Option.map_some]; rfl,
        on_tables a C g (within_commit _ a (hi sh)) ev, fun sh' e' => by cases e'; exact hy,
        fun _ _ => ⟨congrArg (fun b => some (core.result.Result.Err b)) (refusal_abortOf h3.1).symm, h1, h2, hg, hrow, hm,
        ⟨h0, h3.2, hv⟩, hh⟩⟩
    · exact h3.elim
end Refine.Nilas.Seeded
