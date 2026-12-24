import Refine.Nilas.Proof.Game.Laws
import Refine.Nilas.Proof.Game.Plain
/-! # The moves that draw: Offer and Commit -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function

/-! ## The relations do not see the streams of draws -/
section
variable (O : Oracles) (seed : Dig) (D : Fresh) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes)
theorem groupIs_drawing (grp) : GroupIs (drawing O seed D) grp P L set ↔ GroupIs O grp P L set := by
  simp only [GroupIs, ans_drawing, aOf_drawing]
theorem holdsOffer_drawing (x r) : HoldsOffer (drawing O seed D) set P L x r ↔ HoldsOffer O set P L x r := by
  simp only [HoldsOffer, Base, ans_drawing, aOf_drawing]
theorem holdsShare_drawing (x r o) : HoldsShare (drawing O seed D) set P L x r o ↔ HoldsShare O set P L x r o := by
  simp only [HoldsShare, Base, ans_drawing, aOf_drawing]
theorem holdsOpened_drawing (x r) : HoldsOpened (drawing O seed D) set P L x r ↔ HoldsOpened O set P L x r := by
  simp only [HoldsOpened, holdsShare_drawing]
theorem holdsSigner_drawing (x r) : HoldsSigner (drawing O seed D) set P L x r ↔ HoldsSigner O set P L x r := by
  simp only [HoldsSigner, holdsShare_drawing, aOf_drawing]; rfl
end

variable {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (keys : List (Bytes × Kept)) (ps : List Party)
theorem rowIs_of (ok : Y.Ok) {w : params.Row} (h : RowFor w Y.T) : RowIs w Y.row := by
  obtain ⟨m, e, h, -⟩ := h
  exact Option.some.inj (e.symm.trans ok) ▸ h
theorem paramsOf_eq {w : params.Row} (h : RowIs w Y.row) : paramsOf w Y.T Y.row.share Y.row.nonce = Y.P := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4⟩ := h
  simp only [paramsOf, h1, h2, h3, h4]
/-- One move of the model's game inside the reduction. -/
theorem fixed_ask {α : Type} (z : Nilas.Move Y.P Y.I) (f : z.Reply → Below Y α) (m : Nilas.State Y.P Y.I) :
    Common.fixed g (((ask z >>= f).serve (Nilas.host Y.P Y.I a) m).via (Nilas.signing Y.P Y.I keys)) =
      (Common.fixed g ((Nilas.host Y.P Y.I a z m).via (Nilas.signing Y.P Y.I keys))).bind fun r =>
        Common.fixed g (((f r.1).serve (Nilas.host Y.P Y.I a) r.2).via (Nilas.signing Y.P Y.I keys)) := by
  show Common.fixed g (Prog.via _ (Prog.bind _ _)) = _
  rw [via_bind, fixed_bind]; rfl

theorem bytes_arr64 (v : Dig) : bytes (arr 64#usize v).val = List.ofFn v := bytes_arr 64#usize v

/-! ## Offer -/
theorem offer_fields {P : Nilas.Params} {f a p L i s op} {v : Nilas.Run Bytes P.b × Dig × Vec 6 Fq}
    (h : eval f (Nilas.offer P a p L i s op) = some v) :
    (v.1.p = p ∧ v.1.L = L ∧ v.1.made = 0) ∧ v.1.i = i ∧ v.1.s = s ∧ v.1.op = op ∧ v.1.nonces = (fun _ => none) ∧
      v.1.spent = [] :=
  Option.some.inj h ▸ ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem model_offer {m : Nilas.State Y.P Y.I} {p L i k} (hk : m.keys[p]? = some k)
    (c : p ∉ m.corrupt ∧ L.Ok ∧ L.t = Y.P.T ∧ L.key i = some k.1) :
    Common.fixed g ((Nilas.host Y.P Y.I a (.offer p L i) m).via (Nilas.signing Y.P Y.I keys)) =
      Y.row.share.bind fun s => (unif Seed).bind fun op => (Common.fixed g (Nilas.offer Y.P a p L i s op)).bind fun v =>
        PMF.pure (.ok v.2, { m with runs := update m.runs m.next (some v.1), next := m.next + 1 }) := by
  simp only [Nilas.host, hk, if_pos c]
  refine congrArg Y.row.share.bind (funext fun s => congrArg (unif Seed).bind (funext fun op => ?_))
  show Common.fixed g (Prog.via _ (Prog.bind (Nilas.lift Y.P Y.I (Nilas.offer Y.P a p L i s op)) _)) = _
  rw [via_bind, fixed_bind, fixed_lift]; rfl
/-- What the reduction makes of the model's reply to an Offer. -/
def noteOffer (t : NotesE) (p : ℕ) (c : LotE) : Except Nilas.Abort (Dig × Vec 6 Fq) → Said × NotesE
  | .ok v => (some (.Ok (List.ofFn v.1 ++ bodyBytes v.2)),
      { t with runs := update t.runs t.next (some ⟨p, 0, 0, fun _ => none, c, fun _ => none, []⟩), next := t.next + 1 })
  | .error _ => (none, t)
theorem relay_offer {p : ℕ} {x : Slice U8} {i : U8} (w : ListGood (bytes x.val) ∧ (listOf (bytes x.val)).2 = Y.set) (t m) :
    onModel g a keys (.offer p x i) (t, m) = (unif Dig).bind fun seed => (keeping Y.shareFrom).bind fun π =>
      (Common.fixed g ((Nilas.host Y.P Y.I a (.offer p (listOf (bytes x.val)).1 i.val) m).via
        (Nilas.signing Y.P Y.I keys))).bind fun r =>
          PMF.pure ((noteOffer t p (seed, π) r.1).1, (noteOffer t p (seed, π) r.1).2, r.2) := by
  have : early (Y := Y) (.offer p x i) t = .draw (unif Dig) fun seed => .draw (keeping Y.shareFrom) fun π =>
      ask (.offer p (listOf (bytes x.val)).1 i.val) >>= fun r => pure (noteOffer t p (seed, π) r) := by
    rw [early, if_pos w]
    exact congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.draw _) (funext fun _ =>
      congrArg (Prog.ask _) (funext fun r => by cases r <;> rfl)))
  rw [onModel, this, Prog.serve, Prog.via, Common.fixed, PMF.map_bind]
  refine congrArg _ (funext fun seed => ?_)
  rw [Prog.serve, Prog.via, Common.fixed, PMF.map_bind]
  refine congrArg _ (funext fun π => ?_)
  rw [fixed_ask, PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.pure_map _ _)
theorem offer_step (H : Claim) (ok : Y.Ok) {p : ℕ} {x : Slice U8} {i : U8} {id : certificate.Identity}
    (hl : Listed Y (bytes x.val) i.val (bytes id.public.val)) (hid : ∃ u ∈ ps[p]?, u.id = some id) (seed lasting : Dig)
    (D : Fresh) : ∃ r v, @offer (C.X (drawing (C.O g a) seed D)) (C.O g a).domain (seed, D) lasting p id x i =
      some (some (.Ok (List.ofFn v.2.1 ++ bodyBytes v.2.2)), some r) ∧
    eval g (Nilas.offer Y.P a p (listOf (bytes x.val)).1 i.val (Y.shareFrom D).1 (Y.shareFrom D).2) = some v ∧
    RowFor r.grp.row Y.T ∧ ∀ π : Equiv.Perm Fresh, π (invFun Y.shareFrom (Y.shareFrom D)) = D →
      RunRel (C.O g a) ps r ⟨p, 0, 0, fun _ => none, (seed, π), fun _ => none, []⟩ v.1 := by
  obtain ⟨wf, hset, hT, hkey⟩ := hl
  obtain ⟨-, -, -, -, -, -, H⟩ := H
  obtain ⟨-, -, ⟨-, -, hg⟩, -, H⟩ := H (drawing (C.O g a) seed D)
  obtain ⟨res, e1, h1⟩ := WP.spec_imp_exists (hg _ x (arr 32#usize (C.O g a).domain) ((C.runs g a).2 seed D) (fixed_arr 32#usize _))
  rcases res with grp | k
  swap; · exact absurd wf h1.2
  obtain ⟨-, hrow, hgrp⟩ := h1
  rw [hT] at hrow hgrp
  have hr := rowIs_of ok hrow
  have hgrp := hgrp Y.row.share Y.row.nonce
  rw [paramsOf_eq hr, hset] at hgrp
  obtain ⟨res, e2, h2⟩ := WP.spec_imp_exists ((H Y.set Y.P _).1 _ grp i (arr 64#usize seed) (arr 64#usize lasting) p ((C.runs g a).2 seed D) hgrp)
  rcases res with ⟨y, reply⟩ | k
  swap
  · refine absurd ?_ h2.2
    unfold Nilas.Committee.key at hkey
    split at hkey; · cases hkey
    have := (List.getElem?_eq_some_iff.1 hkey).1
    have := hgrp.1.2.2.2.2
    omega
  simp only [bytes_arr64, shareDraw_drawing hr, ans_drawing, aOf_drawing, C.matrix g a] at h2
  have ed := shareFrom_eq ok D
  have ed' := ed
  generalize Y.shareFrom D = d' at ed ⊢
  subst ed
  generalize shareOf Y.row D = d at h2 ed' ⊢
  obtain ⟨-, h2⟩ := h2
  split at h2
  swap; · exact h2.elim
  next r cm body e =>
  have e' := on_tables a C g (within_offer _ a ⟨hgrp.1, hgrp.2.2.2.2.1⟩ i.bv.isLt) e
  obtain ⟨er, e3, e4, e5, e6, e7⟩ := offer_fields e
  dsimp only at er e3 e4 e5 e6 e7
  refine ⟨⟨p, id, grp, .offer y, fun _ => none, [], (seed, D), fun _ => none⟩, (r, cm, body), ?_, e', hrow, fun π hπ =>
    ⟨rfl, er.1, er.2.1 ▸ (groupIs_drawing ..).1 hgrp, ⟨hrow, hid, by rw [er.2.1, e3]; exact hkey, ?_⟩,
      er.2.2.symm, ⟨rfl, er.2.1 ▸ (holdsOffer_drawing ..).1 h2.1⟩, fun _ => rfl⟩⟩
  · simp only [offer, value_ok e1, value_ok e2, Option.bind_some, Option.map_some, h2.2]
  · refine ⟨by simp only [NoteE.drawn, LotE.drawn, e4, e5, hπ]; rfl, ⟨D, by rw [e4, e5]; exact ed'⟩, ?_, ?_⟩
    · rw [e6]; nofun
    · rw [e7]; nofun

theorem listOf_ok {x : Bytes} (h : ListWf x) : (listOf x).1.Ok := by
  obtain ⟨h0, -, h1, h2, h3, -⟩ := h
  refine ⟨h1, h2, h3, (number_lt _).trans_le ?_, by simp [listOf]⟩
  exact (Nat.pow_le_pow_right (by norm_num) (List.length_take_le 8 _)).trans (by norm_num)

theorem follows_offer (H : Claim) (ok : Y.Ok) (p : ℕ) (x : Slice U8) (i : U8) : Follows C g a ps (.offer p x i) := by
  intro s t m r
  have idle : (∀ u ∈ ps[p]?, ¬ (p ∉ s.corrupt ∧ Listed Y (bytes x.val) i.val u.key)) →
      onModel g a (keysOf ps) (.offer p x i) (t, m) = PMF.pure (none, t, m) := fun c => by
    by_cases w : ListGood (bytes x.val) ∧ (listOf (bytes x.val)).2 = Y.set
    · have : Nilas.host Y.P Y.I a (.offer p (listOf (bytes x.val)).1 i.val) m = pure (.error .malformed, m) := by
        simp only [Nilas.host]
        split
        · next k hk =>
          rw [r.keys, keysOf_get] at hk
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hk
          exact if_neg fun h => c u hu ⟨r.corrupt ▸ h.1, w.1, w.2, h.2.2.1, h.2.2.2⟩
        · rfl
      rw [relay_offer g a _ w, this]
      have : Common.fixed g (Prog.via (Nilas.signing Y.P Y.I (keysOf ps)) (pure (.error .malformed, m) : Nilas.Full Y.P Y.I
        (Except Nilas.Abort (Dig × Vec 6 Fq) × Nilas.State Y.P Y.I))) = PMF.pure (.error .malformed, m) := rfl
      simp only [this, PMF.pure_bind, noteOffer, PMF.bind_const]
    · rw [onModel, early, if_neg w]; exact PMF.pure_map _ _
  simp only [onCode, host, r.parties]
  rcases hx : ps[p]? with _ | ⟨seed₀, lasting, _ | id⟩
  · rw [idle (by rw [hx]; nofun)]; exact Coupled.pure ⟨rfl, r⟩
  · rw [idle fun u hu c => ?_]
    · exact Coupled.pure ⟨rfl, r⟩
    cases hx.symm.trans hu
    obtain ⟨⟨wf, -⟩, -, -, hkey⟩ := c.2
    unfold Nilas.Committee.key at hkey
    split at hkey; · cases hkey
    obtain ⟨j, hj, e⟩ := List.mem_map.1 (List.mem_of_getElem? hkey)
    have l := congrArg List.length e
    have := wf.2.2.2.2.2
    have hj := List.mem_range.1 hj
    simp only [List.length_take, List.length_drop, Party.key, Option.map_none, Option.getD_none, List.length_nil] at l
    split at this <;> rename_i c' <;> simp only [c', if_true, if_false] at l <;> omega
  dsimp only
  by_cases c : p ∉ s.corrupt ∧ Listed Y (bytes x.val) i.val (bytes id.public.val)
  · obtain ⟨hc, hl⟩ := c
    have hid : ∃ u ∈ ps[p]?, u.id = some id := ⟨_, hx, rfl⟩
    have hk' : m.keys[p]? = some (bytes id.public.val, Party.kept ⟨seed₀, lasting, some id⟩) := by
      rw [r.keys, keysOf_get, hx]; rfl
    have cm : p ∉ m.corrupt ∧ (listOf (bytes x.val)).1.Ok ∧ (listOf (bytes x.val)).1.t = Y.P.T ∧
      (listOf (bytes x.val)).1.key i.val = some (bytes id.public.val) := ⟨r.corrupt ▸ hc, listOf_ok hl.1.1, hl.2.2.1, hl.2.2.2⟩
    let K : LotE → Common.Pair × Seed → PMF (Said × NotesE × Nilas.State Y.P Y.I) := fun c d =>
      (Common.fixed g (Nilas.offer Y.P a p (listOf (bytes x.val)).1 i.val d.1 d.2)).bind fun v =>
        PMF.pure (some (.Ok (List.ofFn v.2.1 ++ bodyBytes v.2.2)),
          { t with runs := update t.runs t.next (some ⟨p, 0, 0, fun _ => none, c, fun _ => none, []⟩), next := t.next + 1 },
          { m with runs := update m.runs m.next (some v.1), next := m.next + 1 })
    have e : onModel g a (keysOf ps) (.offer p x i) (t, m) = (unif Dig).bind fun seed => (keeping Y.shareFrom).bind fun π =>
        ((unif Fresh).map Y.shareFrom).bind (K (seed, π)) := by
      obtain ⟨r', v, -, -, h, -⟩ := offer_step C g a ps H ok hl hid (fun _ => 0) (fun _ => 0) fun _ => 0
      rw [shareFrom_law ok (rowIs_of ok h), relay_offer g a _ ⟨hl.1, hl.2.1⟩, model_offer g a _ hk' cm]
      simp only [PMF.bind_bind, PMF.bind_map, comp_def, PMF.pure_bind]
      rfl
    rw [e, if_pos ⟨hc, hl⟩]
    show Coupled _ 1 0 ((unif Dig).bind fun seed => (unif Fresh).bind fun D => PMF.pure _) _
    refine coupled_each _ fun seed => coupled_keeping _ fun π D hπ => ?_
    obtain ⟨r', v, e1, e2, -, h⟩ := offer_step C g a ps H ok hl hid seed lasting D
    simp only [K, e1, fixed_of_eval g _ _ e2, PMF.pure_bind]
    refine Coupled.pure ⟨rfl, r.sound, r.keys, r.corrupt, r.noted, congrArg (· + 1) r.next, congrArg (· + 1) r.counted,
      r.log, ?_, rfl, r.coins⟩
    have := (r.update m.next (h π hπ)).runs
    simpa only [r.next, r.counted] using this
  · obtain ⟨res, e1, -⟩ := WP.spec_imp_exists ((H.2.2.2.2.2.2 (C.O g a)).2.2.1.2.2 _ x (arr 32#usize (C.O g a).domain)
      (C.runs g a).1 (fixed_arr 32#usize _))
    rw [if_neg c, idle (fun u hu => by cases hx.symm.trans hu; exact c), value_ok e1]
    exact Coupled.pure ⟨rfl, (Bool.or_false _).trans r.sound, r.keys, r.corrupt, r.noted, r.next, r.counted, r.log, r.runs, rfl, r.coins⟩

/-! ## Commit -/
theorem commit_cases {f} {y op} {z : Nilas.Run Bytes Y.P.b} {v} (h : eval f (Nilas.commit Y.P a y op z) = some v) :
    (∃ w c, v = (.ok w, { z with nonces := update z.nonces z.made (some ⟨y, op, c, none⟩), made := z.made + 1 })) ∨
      ∃ e, v = (.error e, z) := by
  unfold Nilas.commit at h
  split at h
  · split at h
    · exact .inl ⟨_, _, (Option.some.inj h).symm⟩
    · exact .inr ⟨_, (Option.some.inj h).symm⟩
  · exact .inr ⟨_, (Option.some.inj h).symm⟩
theorem held_commit {O : Oracles} {r : Run} {t : NoteE} {z : Nilas.Run Bytes Y.P.b} (h : ∀ n, HeldRel O z n (r.held n) (t.held n))
    {o x c} (ho : z.opened = some o) (hx : HoldsNonce Y.P x o.kid (z.place o.S) c) (n : ℕ) :
    HeldRel O { z with nonces := update z.nonces z.made (some c), made := z.made + 1 } n
      (update r.held z.made (some (.nonce x)) n) (update t.held z.made (some false) n) := by
  by_cases e : n = z.made
  · subst e; simp only [update_self]; exact ⟨rfl, o, ho, c, update_self .., hx⟩
  · simp only [update_of_ne e]
    have := h n
    rcases e' : r.held n with _ | x | x <;> rw [e'] at this
    · exact this
    · obtain ⟨h0, o, ho, c, hc, h1⟩ := this; exact ⟨h0, o, ho, c, (update_of_ne e ..).trans hc, h1⟩
    · obtain ⟨h0, o, ho, c, hc, h1⟩ := this; exact ⟨h0, o, ho, c, (update_of_ne e ..).trans hc, h1⟩
theorem Tied.commit {x : Run} {t : NoteE} {z : Nilas.Run Bytes Y.P.b} (h : Tied ps x t z) {seed D π c u v v'}
    (hπ : π (invFun Y.nonceFrom (Y.nonceFrom D)) = D) :
    Tied ps { x with stage := u, held := v, nonces := update x.nonces z.made (some (seed, D)) }
      { t with made := z.made + 1, held := v', nonces := update t.nonces z.made (some (seed, π)) }
      { z with nonces := update z.nonces z.made (some ⟨(Y.nonceFrom D).1, (Y.nonceFrom D).2, c, none⟩), made := z.made + 1 } := by
  refine ⟨h.1, h.2.1, Prod.ext (congrArg Prod.fst h.2.2.1 :) (funext fun j => ?_), h.2.2.2.1, fun j d hd => ?_, h.2.2.2.2.2⟩
  swap
  · by_cases e : j = z.made
    · subst e; dsimp only at hd; rw [update_self] at hd
      have := Set.mem_range_self (f := Y.nonceFrom) D
      generalize Y.nonceFrom D = w at hd this
      cases hd; exact this
    · dsimp only at hd; rw [update_of_ne e] at hd; exact h.2.2.2.2.1 j d hd
  have := congrFun (congrArg Prod.snd h.2.2.1) j
  by_cases e : j = z.made
  · subst e; simp only [NoteE.drawn, update_self, Option.bind_some, Option.some_or, Option.map_some, LotE.drawn, hπ]
  · simpa only [NoteE.drawn, update_of_ne e] using this
/-- What Commit gives on the three sides. -/
def Committed (O : Oracles) (t : NoteE) (c : LotE) (u : Said × Run) : Nilas.Result Bytes Y.P.b (Dig × Pad Y.P.b) → Prop
  | (.ok w, z) => u.1 = some (.Ok (List.ofFn w.1 ++ padBytes w.2)) ∧ RunRel O ps u.2 { t with
      made := t.made + 1, held := update t.held t.made (some false), nonces := update t.nonces t.made (some c) } z
  | (.error e, z) => u.1 = some (.Err (refusal e)) ∧ RunRel O ps u.2 t z
theorem commit_step (H : Claim) (ok : Y.Ok) {r : Run} {t : NoteE} {z : Nilas.Run Bytes Y.P.b} (h : RunRel (C.O g a) ps r t z)
    (hs : t.stage = 1 ∨ t.stage = 2) (seed : Dig) (D : Fresh) : ∃ u v,
    @commit (C.X (drawing (C.O g a) seed D)) (seed, D) r = some u ∧
    eval g (Nilas.commit Y.P a (Y.nonceFrom D).1 (Y.nonceFrom D).2 z) = some v ∧
    ∀ π : Equiv.Perm Fresh, π (invFun Y.nonceFrom (Y.nonceFrom D)) = D → Committed ps (C.O g a) t (seed, π) u v := by
  obtain ⟨h1, h2, hg, hrow, hm, hst, hh⟩ := h
  have hr := rowIs_of ok hrow.1
  have H := ((H.2.2.2.2.2.2 (drawing (C.O g a) seed D)).2.2.2.2 Y.set Y.P z.L).2.2.1
  have hi : ∀ {x o}, HoldsShare (C.O g a) Y.set Y.P z.L x z o → z.i < 256 := fun h => by
    have := h.1.2.2.1; have := h.1.2.2.2.2; have := hg.1.2.2.1; omega
  cases e : r.stage with
  | offer x => rw [e] at hst; have := hst.1; omega
  | gone => rw [e] at hst; have : t.stage = 3 := hst; omega
  | opened x =>
    rw [e] at hst
    obtain ⟨h0, hx⟩ := hst
    obtain ⟨⟨res, y⟩, e1, -, o, ho, h3⟩ := WP.spec_imp_exists (H.1 _ r.grp x z (arr 64#usize seed) ((C.runs g a).2 seed D)
      ((groupIs_drawing ..).2 hg) ((holdsOpened_drawing ..).2 hx))
    obtain ⟨o', ho', -, sh, -⟩ := hx
    obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
    simp only [bytes_arr64, nonceDraw_drawing hr, ← nonceFrom_eq ok, ans_drawing, aOf_drawing, C.matrix g a, holdsOpened_drawing] at h3
    have hmade : x.share.made.val = z.made := sh.2.2.2.2.2.2.2.2.2.2.2.1
    have hp : x.share.place.val = z.place o'.S := sh.2.2.2.2.2.1
    split at h3
    · next cm pad r' n reply ev =>
      obtain ⟨w, c, ew⟩ | ⟨_, ew⟩ := commit_cases a ev <;> cases ew
      obtain ⟨k1, ⟨c', k2, k3⟩, k4⟩ := h3
      obtain rfl := Option.some.inj ((update_self z.made _ z.nonces).symm.trans k2)
      refine ⟨keep { r with stage := .opened y } x.share.made.val (seed, D) (.Ok (n, reply)), _,
        by simp only [commit, e, value_ok e1, Option.map_some], on_tables a C g (within_commit _ a (hi sh)) ev,
        fun π hπ => ⟨congrArg (fun b => some (core.result.Result.Ok b)) k4, h1, h2, hg,
          ⟨hrow.1, by simpa only [keep, hmade, hm] using hrow.2.commit ps hπ⟩, congrArg (· + 1) hm,
        ⟨h0, k1⟩, fun j => ?_⟩⟩
      simpa only [keep, hmade, hm] using held_commit hh ho (hp ▸ k3) j
    · next k r' k' ev =>
      obtain ⟨w, c, ew⟩ | ⟨_, ew⟩ := commit_cases a ev <;> cases ew
      exact ⟨(_, { r with stage := .opened y }), _, by simp only [commit, e, value_ok e1, Option.map_some]; rfl, on_tables a C g (within_commit _ a (hi sh)) ev,
        fun _ _ => ⟨congrArg (fun b => some (core.result.Result.Err b)) (refusal_abortOf h3.1).symm, h1, h2, hg, hrow, hm,
        ⟨h0, h3.2⟩, hh⟩⟩
    · exact h3.elim
  | signer x =>
    rw [e] at hst
    obtain ⟨h0, hx, hv⟩ := hst
    obtain ⟨⟨res, y⟩, e1, -, o, ho, h3⟩ := WP.spec_imp_exists (H.2 _ r.grp x z (arr 64#usize seed) ((C.runs g a).2 seed D)
      ((groupIs_drawing ..).2 hg) ((holdsSigner_drawing ..).2 hx))
    obtain ⟨o', _, ho', -, sh, -⟩ := hx
    obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
    simp only [bytes_arr64, nonceDraw_drawing hr, ← nonceFrom_eq ok, ans_drawing, aOf_drawing, C.matrix g a, holdsSigner_drawing] at h3
    have hmade : x.share.made.val = z.made := sh.2.2.2.2.2.2.2.2.2.2.2.1
    have hp : x.share.place.val = z.place o'.S := sh.2.2.2.2.2.1
    split at h3
    · next cm pad r' n reply ev =>
      obtain ⟨w, c, ew⟩ | ⟨_, ew⟩ := commit_cases a ev <;> cases ew
      obtain ⟨k1, ⟨c', k2, k3⟩, k4⟩ := h3
      obtain rfl := Option.some.inj ((update_self z.made _ z.nonces).symm.trans k2)
      refine ⟨keep { r with stage := .signer y } x.share.made.val (seed, D) (.Ok (n, reply)), _,
        by simp only [commit, e, value_ok e1, Option.map_some], on_tables a C g (within_commit _ a (hi sh)) ev,
        fun π hπ => ⟨congrArg (fun b => some (core.result.Result.Ok b)) k4, h1, h2, hg,
          ⟨hrow.1, by simpa only [keep, hmade, hm] using hrow.2.commit ps hπ⟩, congrArg (· + 1) hm,
        ⟨h0, k1, hv⟩, fun j => ?_⟩⟩
      simpa only [keep, hmade, hm] using held_commit hh ho (hp ▸ k3) j
    · next k r' k' ev =>
      obtain ⟨w, c, ew⟩ | ⟨_, ew⟩ := commit_cases a ev <;> cases ew
      exact ⟨(_, { r with stage := .signer y }), _, by simp only [commit, e, value_ok e1, Option.map_some]; rfl, on_tables a C g (within_commit _ a (hi sh)) ev,
        fun _ _ => ⟨congrArg (fun b => some (core.result.Result.Err b)) (refusal_abortOf h3.1).symm, h1, h2, hg, hrow, hm,
        ⟨h0, h3.2, hv⟩, hh⟩⟩
    · exact h3.elim

theorem follows_commit (H : Claim) (ok : Y.Ok) (ℓ : ℕ) : Follows C g a ps (.commit ℓ) := by
  intro s t m r
  have := on_run C g a (keysOf ps) (ℓ := ℓ) r (fun r => r.stage = 1 ∨ r.stage = 2) (fun r => do
      let seed ← sample (unif Dig); let π ← sample (keeping Y.nonceFrom)
      passE ℓ t (ask (.commit ℓ)) (fun v => List.ofFn v.1 ++ padBytes v.2) { r with
        made := r.made + 1, held := update r.held r.made (some false), nonces := update r.nonces r.made (some (seed, π)) }
        fun _ => r) (fun _ => PMF.pure) ((unif Dig).bind fun seed => (unif Fresh).map (seed, ·))
    (fun d => @commit (C.X (drawing (C.O g a) d.1 d.2)) d) (fun _ _ => rfl) (fun d x y z h c => ?_) fun x y z hx hz hc h c => ?_
  · simp only [PMF.bind_bind, PMF.bind_map, comp_def] at this
    exact this
  · have := h.2.2.2.2.2.1
    unfold commit
    split
    · next e => rw [e] at this; exact absurd (.inl this.1) c
    · next e => rw [e] at this; exact absurd (.inr this.1) c
    · rfl
  choose u v k1 k2 k3 using fun d : Drawn => commit_step C g a ps H ok h c d.1 d.2
  refine ⟨u, k1, ?_⟩
  have law : Common.fixed g ((Nilas.host Y.P Y.I a (.commit ℓ) m).via (Nilas.signing Y.P Y.I (keysOf ps))) =
      ((unif Fresh).map Y.nonceFrom).bind fun d => Common.fixed g ((Nilas.onRun Y.P Y.I ℓ m
        (Nilas.commit Y.P a d.1 d.2)).via (Nilas.signing Y.P Y.I (keysOf ps))) := by
    rw [show Y.nonceFrom = nonceOf Y.row from funext (nonceFrom_eq ok), nonceOf_law (rowIs_of ok h.2.2.2.1.1)]
    simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    rfl
  simp only [PMF.bind_bind, PMF.bind_map, comp_def]
  show Coupled _ 1 0 _ (PMF.map _ (PMF.bind _ fun seed => PMF.bind _ fun π => _))
  simp only [PMF.map_bind]
  refine coupled_each _ fun seed => ?_
  let K (π : Equiv.Perm Fresh) (p : Below Y (Except Nilas.Abort (Dig × Pad Y.P.b))) : Below Y (Said × NotesE) :=
    passE ℓ t p (fun v => List.ofFn v.1 ++ padBytes v.2) { y with
      made := y.made + 1, held := update y.held y.made (some false), nonces := update y.nonces y.made (some (seed, π)) } fun _ => y
  have e (π) : below g a (keysOf ps) (K π (ask (.commit ℓ))) m = ((unif Fresh).map Y.nonceFrom).bind fun d =>
      (Common.fixed g ((Nilas.onRun Y.P Y.I ℓ m (Nilas.commit Y.P a d.1 d.2)).via (Nilas.signing Y.P Y.I (keysOf ps)))).bind
        fun w => below g a (keysOf ps) (K π (pure w.1)) w.2 := by
    rw [← PMF.bind_bind, ← law]
    exact below_ask g a (keysOf ps) (.commit ℓ) (fun w => K π (pure w)) m
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) (congrArg (PMF.bind _) (funext e))) (coupled_keeping _ fun π D hπ => ?_)
  rw [fixed_onRun g _ hz hc (k2 (seed, D)), PMF.pure_bind]
  have k3 := k3 (seed, D) π hπ
  generalize v (seed, D) = v' at k3
  obtain ⟨w | w, z'⟩ := v'
  · exact (below_pure g a (keysOf ps) _ _).symm ▸ Coupled.pure ⟨k3.1, r.update ℓ k3.2⟩
  · exact (below_pure g a (keysOf ps) _ _).symm ▸ Coupled.pure ⟨k3.1, r.update ℓ k3.2⟩
end Refine.Nilas.Code
