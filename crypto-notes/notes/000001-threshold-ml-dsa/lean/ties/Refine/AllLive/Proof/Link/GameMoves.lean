import Refine.AllLive.Proof.Link.GameBase
import Refine.AllLive.Proof.Dealer
import Refine.AllLive.Proof.Party.Load
/-! # Each move, with heads and without them -/
noncomputable section
namespace AllLive.Tie.Heads
open Classical Function Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer Ora Room rows format)
variable {Y : Setup} [X : all_live.Ext] {O : Oracles} {R : (r : Row) → Links r} (M : Claims Y.φ O R) (P : PartyHeads Y.φ O R)
  (hr : Y.r ∈ rows) {g : Y.Tables} (hg : ∀ z, Encodable z → oracle O z = g z) (seeds : Y.r.Party → Dig) (coins : Dig) (u : Slice U8)

omit X in
theorem blank_val : blank.val = [] := Slice.from_val _ _
omit X in
theorem body_val (m : Slice U8) : (body m).val = m.val.drop 32 := Slice.from_val _ _
theorem same_result {α : Type} {x : Result α} {a b} (h : x = ok a) (h' : x = ok b) : a = b := Result.ok_injective (h.symm.trans h')
include M hr hg

theorem tracks_deal (keys) : Tracks O (R Y.r) g seeds coins (.deal keys, u) := tracks_of fun s nm t h => by
  by_cases c : s.asked = true
  · have e (f) : serve seeds coins f (.deal keys) s = ok (.away, s) := by simp only [serve, if_pos c]
    exact ⟨.away, _, t, (law_then e _).trans (PMF.bind_const _ _), fun f => by simp only [serveHeads, e, bind_tc_ok], h⟩
  obtain ⟨own, eo, -⟩ := enrolled_ok M seeds
  obtain ⟨x, ex, hx⟩ := find_ok M hr
  let all (i : Y.r.Party) := if i ∈ Y.C then keys i else own i
  have fit : (List.ofFn all).length ≤ Usize.max := by
    have := (castable hr).2.1; have := usize_big; rw [List.length_ofFn]; omega
  obtain ⟨res, er, k⟩ := WP.spec_imp_exists (M.deal _ hr x hx (.from (List.ofFn all) fit) (arr 64#usize coins))
  have list : listed (List.ofFn fun i => if i ∈ Y.C then keys i else own i) = ok (.from (List.ofFn all) fit) := dif_pos fit
  have empty : s.record = none := h.early (by simpa using c)
  have bare : t.dealt = none := by have := h.dealt; rw [show (s, nm).1.record = none from empty] at this; generalize t.dealt = d at this; cases this; rfl
  rcases res with ⟨record, parcels⟩ | err
  swap
  · have e (f) : serve seeds coins f (.deal keys) s = ok (.refused (why err), { s with asked := true }) := by
      simp only [serve, if_neg c, eo, ex, list, er, bind_tc_ok, Option.elim_some]
    exact ⟨.refused (why err), ({ s with asked := true }, nm), t, (law_then e _).trans (PMF.bind_const _ _), fun f => by simp only [serveHeads, e, bind_tc_ok],
      nofun, h.dealt, h.signers, h.loaded, h.length, h.states⟩
  have made : ∃ rec : Record Y.r, Fits rec.toHead ∧ bytes record.val = recordBytes Y.r rec := by
    split at k; · obtain ⟨_, e, -⟩ := k; cases e
    split at k; · obtain ⟨_, e, -⟩ := k; cases e
    dsimp only at k
    split at k; · obtain ⟨_, e, -⟩ := k; cases e
    next d e =>
    obtain ⟨_, e', k1, -⟩ := k
    cases e'
    exact ⟨d.record, ((tidy_deal _ _).law hg).2 d e, k1⟩
  have e (f) : serve seeds coins f (.deal keys) s =
      ok (.gave (bytes record.val :: owned parcels.val), { s with asked := true, record := record }) := by
    simp only [serve, if_neg c, eo, ex, list, er, bind_tc_ok, Option.elim_some]
  have no {i x a} : ¬ Holds O (R Y.r) t.dealt i x a := fun ⟨_, _, _, e, _⟩ => by rw [bare] at e; cases e
  refine ⟨.gave (bytes record.val :: owned parcels.val), ({ s with asked := true, record := record }, nm), { t with dealt := some (made.choose, gidOf Y.φ O made.choose) },
    (law_then e _).trans ((PMF.bind_const _ _).trans ?_), fun f => by simp only [serveHeads, e, bind_tc_ok], nofun,
    .some ⟨made.choose_spec.2, made.choose_spec.1, rfl⟩, fun i x e => (h.signers i x e).elim fun _ k => (no k).elim, h.loaded, h.length,
    fun n i x v e => let ⟨_, _, _, k, _⟩ := h.states n i x v e; (no k).elim⟩
  simp only [dif_pos made]
  rw [show gidOf Y.φ O made.choose = g (.inr (.group made.choose)) from hg (.inr (.group _)) made.choose_spec.1]
  exact PMF.pure_bind _ _

omit hg in
theorem tracks_load (i parcel) : Tracks O (R Y.r) g seeds coins (.load i parcel, u) := tracks_of fun s nm t h => by
  have idle (y) (hy : ∀ l, y ≠ .gave l) (e : ∀ f, serve seeds coins f (.load i parcel) s = ok (y, s)) :
      Fixes O (R Y.r) g seeds coins (.load i parcel, u) (s, nm) t :=
    ⟨y, _, t, (law_once e _).trans (by cases y <;> first | rfl | exact absurd rfl (hy _)), fun f => by simp only [serveHeads, e, bind_tc_ok], h⟩
  have hd := h.dealt
  rcases e1 : s.record with _ | b
  · exact idle .away nofun fun _ => by simp only [serve, e1]
  rw [show (s, nm).1.record = some b from e1] at hd
  obtain ⟨⟨rec, gid⟩, e2⟩ : ∃ d, t.dealt = some d := by generalize t.dealt = d at hd; cases hd; exact ⟨_, rfl⟩
  rw [e2] at hd
  obtain ⟨hb, fits, e3⟩ := Option.rel_some_some.1 hd
  dsimp only at hb fits e3
  subst e3
  by_cases c : i ∉ Y.C ∧ s.signers i = none
  swap
  · exact idle .away nofun fun _ => by simp only [serve, e1, if_neg c]
  have lt := i.isLt
  have iv : (u16 (i.val + 1)).val = i.val + 1 := u16_val (by have := (castable hr).2.1; omega)
  obtain ⟨res, er, -, k⟩ := WP.spec_imp_exists (M.load (arr 64#usize (seeds i)) (u16 (i.val + 1)) b.deref parcel)
  rcases res with x | err
  swap
  · exact idle (.refused (why err)) nofun fun _ => by simp only [serve, e1, if_pos c, er, bind_tc_ok]
  have k := k _ hr rec fits (by rw [deref_val, hb])
  rw [dif_neg (by omega)] at k
  split at k; · obtain ⟨_, e, -⟩ := k; cases e
  simp only [iv, Nat.add_sub_cancel, Fin.eta] at k
  split at k; · obtain ⟨_, e, -⟩ := k; cases e
  next a ea =>
  obtain ⟨_, e', k1, -⟩ := k
  cases e'
  have held : Holds O (R Y.r) t.dealt i x a := by
    rw [run_load] at ea
    split_ifs at ea
    cases ea
    exact ⟨k1, rfl, rec, e2, rfl⟩
  have e (f) : serve seeds coins f (.load i parcel) s = ok (.gave [], { s with signers := update s.signers i x }) := by
    simp only [serve, e1, if_pos c, er, bind_tc_ok]
  refine ⟨.gave [], ({ s with signers := update s.signers i x }, nm), { t with loaded := update t.loaded i true }, law_once e _,
    fun f => by simp only [serveHeads, e, bind_tc_ok], h.early, h.dealt, fun j y ej => ?_, fun j => ?_, h.length, h.states⟩
  · by_cases c : j = i
    · subst c; cases (update_self j (some x) s.signers).symm.trans ej; exact ⟨a, held⟩
    · exact h.signers j y ((update_of_ne c _ _).symm.trans ej)
  · by_cases c : j = i
    · subst c; simp
    · simpa [update_of_ne c] using h.loaded j

include P
omit hg in
theorem tracks_commit (i) : Tracks O (R Y.r) g seeds coins (.commit i, u) := by
  rintro ⟨s, nm⟩ t h
  have ld : t.loaded i = (s.signers i).isSome := h.loaded i
  have ln : t.states.length = s.states.length := h.length
  have away (e : ∀ f, serve seeds coins f (.commit i) s = ok (.away, s)) (n : ¬ (t.loaded i ∧ t.states.length < Y.qc)) :
      lawWith (hostAt g seeds coins) (strip (.inr (.commit i, u)) t) s = (unif Seed).map fun _ => ((Said.away, t), s) := by
    simp only [strip, if_neg n]
    split
    · exact (unread _).symm
    · exact law_move e _
  rcases e1 : s.signers i with _ | x
  · exact ⟨fun _ => (.away, (s, nm), t), away (fun _ => by simp only [serve, e1]) (by simp [ld, e1]),
      fun _ => ⟨by simp only [serveHeads, e1], h⟩⟩
  by_cases c : s.states.length < Y.qc
  swap
  · exact ⟨fun _ => (.away, (s, nm), t), away (fun _ => by simp only [serve, e1, if_neg c]) (by simp [ln, c]),
      fun _ => ⟨by simp only [serveHeads, e1, if_neg c], h⟩⟩
  obtain ⟨a, held⟩ := h.signers i x e1
  have outer (f : Seed) := WP.spec_imp_exists (P.commit _ hr ⟨x⟩ a held.1 u (arr 48#usize f))
  by_cases len : u.length ≠ 32
  · refine ⟨fun _ => (.refused .malformed, (s, nm), t), ?_, fun f => ⟨?_, h⟩⟩
    · simp only [strip, if_pos len, ld, e1, ln, c, Option.isSome_some, and_self, if_true]; exact (unread _).symm
    · obtain ⟨out, eo, k⟩ := outer f
      rw [if_pos len] at k
      simp only [serveHeads, e1, if_pos c, eo, k, bind_tc_ok]
  have next (v : Held) (d : Dig) (z : Noted (R Y.r) a (nm s.states.length) v d) :
      Inv O (R Y.r) ({ s with states := s.states ++ [(i, x, v)] }, nm) { t with states := t.states ++ [(i, d)] } :=
    ⟨h.early, h.dealt, h.signers, h.loaded, by simp [ln], fun n j y w e => by
      by_cases lt : n < s.states.length
      · obtain ⟨b, d', k1, k2⟩ := h.states n j y w ((List.getElem?_append_left lt).symm.trans e)
        exact ⟨b, d', (List.getElem?_append_left (ln ▸ lt)).trans k1, k2⟩
      · obtain rfl : n = s.states.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
        cases List.getElem?_concat_length.symm.trans e
        exact ⟨a, d, ln ▸ List.getElem?_concat_length, held, z⟩⟩
  obtain ⟨hx, rfl, rec, ed, eg⟩ := held
  have one (f : Seed) : ∃ w : Said × Play Y, ∃ z : Said × Seen Y.r, serve seeds coins f (.commit a.i) s = ok w ∧
      (∀ k : Said → Said × Seen Y.r, (∀ y, k (.refused y) = (.refused y, { t with states := t.states ++ [(a.i, 0)] })) →
        (∀ l, k (.gave l) = ((Said.gave l).under (replyHead (t.dealt.elim 0 (·.2)) (a.i.val + 1) 0 (bytes u.val)),
          { t with states := t.states ++ [(a.i, part l.flatten 0 64)] })) → k w.1 = z) ∧
      serveHeads seeds coins f (.commit a.i, u) (s, nm) = ok (z.1, w.2, nm) ∧ Inv O (R Y.r) (w.2, nm) z.2 := by
    obtain ⟨out, eo, k⟩ := outer f
    rw [if_neg len] at k
    obtain ⟨res, er, k⟩ := k
    obtain ⟨_, er', m⟩ := WP.spec_imp_exists (M.commit _ hr x a hx (arr 48#usize f))
    cases same_result er er'
    split at m
    · obtain ⟨err, rfl, w⟩ := m
      obtain rfl : err = .Nobody := by cases err <;> first | rfl | cases w
      subst k
      exact ⟨_, _, by simp only [serve, e1, if_pos c, er', bind_tc_ok]; rfl, fun k k1 _ => k1 _,
        by simp only [serveHeads, e1, if_pos c, eo, bind_tc_ok], next .spent 0 trivial⟩
    · next m' w _ =>
      obtain ⟨⟨y, v⟩, rfl, m1, m2⟩ := m
      obtain ⟨⟨y', v'⟩, rfl, rfl, k2⟩ := k
      refine ⟨_, _, by simp only [serve, e1, if_pos c, er', bind_tc_ok]; rfl, fun k _ k2 => k2 _, ?_, next (.committed y') _ ⟨m', m1, ?_⟩⟩
      · simp only [serveHeads, e1, if_pos c, eo, bind_tc_ok, Said.under, List.map_cons, List.map_nil, ed, Option.elim_some]
        rw [show bytes v'.val = _ from k2, eg]
      · rw [List.flatten_singleton, show bytes v.val = _ from m2]; exact part_bs _ _
  choose w z e1' e2 e3 e4 using one
  refine ⟨fun f => ((z f).1, ((w f).2, nm), (z f).2), ?_, fun f => ⟨e3 f, e4 f⟩⟩
  simp only [strip, if_neg len]
  generalize hk : (fun y : Said => (_ : Said × Seen Y.r)) = k
  exact (law_move e1' _).trans (congrArg (PMF.map · _) (funext fun f =>
    congrArg (·, (w f).2) (e2 f k (fun _ => hk ▸ rfl) fun _ => hk ▸ rfl)))

omit hg in
theorem tracks_respond (n request) : Tracks O (R Y.r) g seeds coins (.respond n request, u) := tracks_of fun s nm t h => by
  rcases e2 : t.states[n]? with _ | ⟨i, d⟩
  · exact ⟨.away, _, t, by simp only [strip, e2]; rfl, fun _ => by simp only [serveHeads, show s.states[n]? = none from h.none e2], h⟩
  obtain ⟨x, v, a, e1, held, note⟩ := h.some e2
  replace e1 : s.states[n]? = some (i, x, v) := e1
  have away (e : ∀ f r, serve seeds coins f (.respond n r) s = ok (.away, s)) :
      lawWith (hostAt g seeds coins) (strip (.inr (.respond n request, u)) t) s = PMF.pure ((Said.away, t), s) := by
    simp only [strip, e2]
    split <;> exact law_once (e · _) _
  rcases v with _ | _ | f | _ <;>
    first | (refine ⟨.away, _, t, away fun _ _ => ?_, fun _ => ?_, h⟩ <;> simp only [serve, serveHeads, e1] <;> done) | skip
  obtain ⟨⟨z, hz⟩, rfl⟩ := note
  have next := h.keep e1 e2 held (u := .spent) (nm' := nm) (fun _ _ => rfl) trivial
  obtain ⟨out, eo, k⟩ := WP.spec_imp_exists (P.respond _ hr ⟨x⟩ a ⟨f, nm n⟩ held.1 (.inl ⟨a, z, hz⟩) request)
  obtain ⟨hx, rfl, -⟩ := held
  split at k
  · next c =>
    subst k
    obtain ⟨res, er, m⟩ := WP.spec_imp_exists (M.respond _ hr x a f a z hx hz blank)
    rw [if_neg (own a)] at m
    obtain ⟨err, rfl, -⟩ := m.1 fun S w => by
      obtain ⟨j, hj⟩ := w.1
      have := w.2.2
      rw [blank_val, wantBytes, eq_comm, bytes_nil, List.flatMap_eq_nil_iff] at this
      simpa [le16] using congrArg List.length (this j (by simp [listOf, hj]))
    exact ⟨.refused .refused, _, t, by
        simp only [strip, e2, if_pos c]; exact law_once (said := .refused (why err)) (fun _ => by simp only [serve, e1, er, bind_tc_ok]) _,
      fun _ => by simp only [serveHeads, e1, eo, bind_tc_ok]; rfl, next⟩
  next c =>
  obtain ⟨res, er, k⟩ := k
  rcases res with y | err
  · obtain ⟨w, rfl, k⟩ := k
    exact ⟨.gave [bytes w.val], _, t, by
        simp only [strip, e2, if_neg c, k]; exact law_once (said := .gave [bytes y.val]) (fun _ => by simp only [serve, e1, er, bind_tc_ok]) _,
      fun _ => by simp only [serveHeads, e1, eo, bind_tc_ok], next⟩
  · subst k
    exact ⟨.refused (why err), _, t, by
        simp only [strip, e2, if_neg c]; exact law_once (said := .refused (why err)) (fun _ => by simp only [serve, e1, er, bind_tc_ok]) _,
      fun _ => by simp only [serveHeads, e1, eo, bind_tc_ok], next⟩

omit hg in
theorem tracks_flag (n request) : Tracks O (R Y.r) g seeds coins (.flag n request, u) := tracks_of fun s nm t h => by
  rcases e2 : t.states[n]? with _ | ⟨i, d⟩
  · exact ⟨.away, _, t, by simp only [strip, e2]; rfl, fun _ => by simp only [serveHeads, show s.states[n]? = none from h.none e2], h⟩
  obtain ⟨x, v, a, e1, held, note⟩ := h.some e2
  replace e1 : s.states[n]? = some (i, x, v) := e1
  have away (e : ∀ f r, serve seeds coins f (.flag n r) s = ok (.away, s)) :
      lawWith (hostAt g seeds coins) (strip (.inr (.flag n request, u)) t) s = PMF.pure ((Said.away, t), s) := by
    simp only [strip, e2]
    split <;> exact law_once (e · _) _
  rcases v with _ | v | _ | _ <;>
    first | (refine ⟨.away, _, t, away fun _ _ => ?_, fun _ => ?_, h⟩ <;> simp only [serve, serveHeads, e1] <;> done) | skip
  obtain ⟨⟨⟨m, z⟩, hz⟩, rfl⟩ := note
  have spent := h.keep e1 e2 held (u := .spent) (nm' := nm) (fun _ _ => rfl) trivial
  have next (f w) (k : (R Y.r).flagged f a w) := h.keep e1 e2 held (u := .flagged f) (nm' := update nm n v.session)
    (fun _ c => update_of_ne c _ _) ⟨⟨w, k⟩, by rw [update_self]⟩
  obtain ⟨out, eo, k⟩ := WP.spec_imp_exists (P.flag _ hr ⟨x⟩ a v held.1 (.inl ⟨a, _, hz⟩) request)
  obtain ⟨hx, rfl, -⟩ := held
  split at k
  · next c =>
    subst k
    obtain ⟨res, er, w⟩ := WP.spec_imp_exists (M.flag _ hr x a v a m z hx hz blank)
    rw [if_neg (own a), if_pos (by have := (tame hr).sizes; rw [Slice.length, blank_val, List.length_nil]; omega)] at w
    obtain ⟨err, rfl, -⟩ := w
    exact ⟨.refused .refused, _, t, by
        simp only [strip, e2, if_pos c]; exact law_once (said := .refused (why err)) (fun _ => by simp only [serve, e1, er, bind_tc_ok]) _,
      fun _ => by simp only [serveHeads, e1, eo, bind_tc_ok]; rfl, spent⟩
  next c =>
  obtain ⟨res, er, k⟩ := k
  rcases res with ⟨f, y⟩ | err
  · obtain ⟨⟨f', w⟩, rfl, rfl, k⟩ := k
    obtain ⟨_, er', j⟩ := WP.spec_imp_exists (M.flag _ hr x a v a m z hx hz (body request))
    cases same_result er er'
    have : ∃ w, (R Y.r).flagged f a w := by
      rw [if_neg (own a)] at j
      split at j; · obtain ⟨_, e, -⟩ := j; cases e
      split at j; · obtain ⟨_, e, -⟩ := j; cases e
      split at j; · obtain ⟨_, e, -⟩ := j; cases e
      obtain ⟨_, e, j, -⟩ := j
      cases e
      exact ⟨_, j⟩
    exact ⟨.gave [bytes w.val], _, t, by
        simp only [strip, e2, if_neg c, show bytes w.val = _ from k]
        exact law_once (said := .gave [bytes y.val]) (fun _ => by simp only [serve, e1, er, bind_tc_ok]) _,
      fun _ => by simp only [serveHeads, e1, eo, bind_tc_ok], next f _ this.choose_spec⟩
  · subst k
    exact ⟨.refused (why err), _, t, by
        simp only [strip, e2, if_neg c]; exact law_once (said := .refused (why err)) (fun _ => by simp only [serve, e1, er, bind_tc_ok]) _,
      fun _ => by simp only [serveHeads, e1, eo, bind_tc_ok], spent⟩

theorem fixes_reveal (n request ctx msg s nm t) (h : Inv O (R Y.r) (s, nm) t) : ∃ said s' t',
    lawWith (hostAt g seeds coins) (strip (.inr (.reveal n request ctx msg, u)) t) s = PMF.pure ((said, t'), s') ∧
    (∀ f, serveHeads seeds coins f (.reveal n request ctx msg, u) (s, nm) = ok (said, s', nm)) ∧ Inv O (R Y.r) (s', nm) t' ∧
    (s'.bound = s.bound ∨ ∃ i ssid, short ssid 1 <+: bytes request.val ∧ s'.bound = (i, ssid, bytes ctx.val, bytes msg.val) :: s.bound) := by
  rcases e2 : t.states[n]? with _ | ⟨i, d⟩
  · exact ⟨.away, s, t, by simp only [strip, e2]; split <;> first | rfl | contradiction,
      fun _ => by simp only [serveHeads, show s.states[n]? = none from h.none e2], h, .inl rfl⟩
  obtain ⟨x, v, a, e1, held, note⟩ := h.some e2
  replace e1 : s.states[n]? = some (i, x, v) := e1
  have spent := h.keep e1 e2 held (u := .spent) (nm' := nm) (fun _ _ => rfl) trivial
  have next {v d bound} := h.step e1 held (u := v) (d := d) (bound := bound) (nm' := nm) (fun _ _ => rfl)
  obtain ⟨hx, rfl, rec, ed, eg⟩ := held
  let q := revealOf Y.r (bytes (body request).val)
  let mu := take 64 (O.fips (take 64 (O.fips (pkOf O rec).encode) ++ format (bytes ctx.val) (bytes msg.val)))
  let ssid : Dig := oracle (κ := Y.φ) O (.inr (.session (gidOf Y.φ O rec) mu q.1 q.2))
  let pass := (body request).length = revealLen Y.r ∧ q.1 a.i = d ∧ ctx.length < 256
  have law : lawWith (hostAt g seeds coins) (strip (.inr (.reveal n request ctx msg, u)) t) s = lawWith (hostAt g seeds coins)
      (if pass ∧ ¬ short ssid 1 <+: bytes request.val then (·.shut, t) <$> move (.reveal n blank ctx msg) else
      (fun | .gave l => ((Said.gave l).under (replyHead ssid (a.i.val + 1) 1 []), { t with states := t.states.set n (a.i, ssid) })
           | y => (y, t)) <$> move (.reveal n (body request) ctx msg)) s := by
    simp only [strip, ed, e2]
    refine (PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans ?_))
    dsimp only
    rw [← hg (.inl _) trivial, ← hg (.inl _) trivial, ← hg (.inr (.session ..)) 
      (show (take 64 _).length = 64 by rw [take, List.length_take, List.length_ofFn]; rfl)]
    rfl
  rw [law]
  have away (e : ∀ f r, serve seeds coins f (.reveal n r ctx msg) s = ok (.away, s)) : lawWith (hostAt g seeds coins)
      (if pass ∧ ¬ short ssid 1 <+: bytes request.val then (·.shut, t) <$> move (.reveal n blank ctx msg) else
      (fun | .gave l => ((Said.gave l).under (replyHead ssid (a.i.val + 1) 1 []), { t with states := t.states.set n (a.i, ssid) })
           | y => (y, t)) <$> move (.reveal n (body request) ctx msg)) s = PMF.pure ((Said.away, t), s) := by
    split <;> exact law_once (e · _) _
  rcases v with c | _ | _ | _ <;> first
    | (refine ⟨.away, s, t, away fun _ _ => ?_, fun _ => ?_, h, .inl rfl⟩ <;> simp only [serve, serveHeads, e1] <;> done) | skip
  by_cases room : Room (G := Y.G) s.bound a.i
  swap
  · exact ⟨.away, s, t, away fun _ _ => by simp only [serve, e1, if_neg room], fun _ => by simp only [serveHeads, e1, if_neg room], h, .inl rfl⟩
  obtain ⟨m, hc, rfl⟩ := note
  obtain ⟨out, eo, k⟩ := WP.spec_imp_exists (P.reveal _ hr ⟨x⟩ a c hx (.inl ⟨a, m, hc⟩) request ctx msg)
  obtain ⟨res, er, j⟩ := WP.spec_imp_exists (M.reveal _ hr x a c a m hx hc (body request) ctx msg)
  rw [if_neg (own a)] at j
  have long : 64 ≤ revealLen Y.r := by have := (tame hr).sizes; unfold revealLen; omega
  have refused (err) (e : res = .Err err) (e' : out = .Err err) (no : ¬ pass) := And.intro
    ((congrArg (lawWith _ · s) (if_neg fun w : pass ∧ ¬ short ssid 1 <+: bytes request.val => no w.1)).trans
      (law_once (g := g) (said := .refused (why err)) (fun f => show serve seeds coins f (.reveal n (body request) ctx msg) s = _ by
        simp only [serve, e1, if_pos room, er, e, bind_tc_ok]; rfl)
        (fun | .gave l => ((Said.gave l).under (replyHead ssid (a.i.val + 1) 1 []), { t with states := t.states.set n (a.i, ssid) })
             | y => (y, t))) : lawWith _ (ite _ ((·.shut, t) <$> move (.reveal n blank ctx msg)) _) s = _)
    fun f => show serveHeads seeds coins f (.reveal n request ctx msg, u) (s, nm) = ok (.refused (why err), _, nm) by
      simp only [serveHeads, e1, if_pos room, eo, e', bind_tc_ok]; rfl
  by_cases good : pass
  swap
  · obtain ⟨err, rfl, w⟩ : ∃ err, res = .Err err ∧ (request.length < 32 → why err = .malformed) := by
      split at j
      · exact j.imp fun _ w => ⟨w.1, fun _ => w.2⟩
      next len =>
      have big : ¬ request.length < 32 := fun c => by
        rw [not_not, Slice.length, body_val, List.length_drop] at len; rw [Slice.length] at c; omega
      dsimp only at j
      split at j; · exact j.imp fun _ w => ⟨w.1, fun c => absurd c big⟩
      split at j; · exact j.imp fun _ w => ⟨w.1, fun c => absurd c big⟩
      exact absurd ⟨not_not.1 len, not_not.1 ‹_›, not_le.1 ‹_›⟩ good
    have : out = .Err err := by
      split at k
      · next c => rw [k]; cases err <;> first | rfl | cases w c
      · obtain ⟨_, er', k⟩ := k; cases same_result er er'; exact k
    exact ⟨_, _, t, (refused err rfl this good).1, (refused err rfl this good).2, spent, .inl rfl⟩
  rw [if_neg (not_not.2 good.1)] at j
  dsimp only at j
  rw [if_neg (not_not.2 good.2.1), if_neg (not_le.2 good.2.2)] at j
  obtain ⟨e, ee, ⟨v, y⟩, rfl, j1, j2, -⟩ := j
  have named : dig v.session = ssid := by
    unfold AllLive.reveal at ee
    rw [if_pos ⟨by rw [bytes_length]; exact good.2.2, good.2.1⟩, eg] at ee
    cases ee; exact j2
  rw [if_neg fun c : request.length < 32 => by
    have := good.1; rw [Slice.length, body_val, List.length_drop] at this; rw [Slice.length] at c; omega] at k
  obtain ⟨_, er', k⟩ := k
  cases same_result er er'
  dsimp only at k
  rw [named] at k
  split at k
  · next c =>
    subst k
    obtain ⟨res, eb, w⟩ := WP.spec_imp_exists (M.reveal _ hr x a _ a m hx hc blank ctx msg)
    rw [if_neg (own a), if_pos (by rw [Slice.length, blank_val, List.length_nil]; omega)] at w
    obtain ⟨err, rfl, -⟩ := w
    exact ⟨.refused .refused, _, t, by
        rw [if_pos ⟨good, c⟩]
        exact law_once (said := .refused (why err)) (fun _ => by simp only [serve, e1, if_pos room, eb, bind_tc_ok]) _,
      fun _ => by simp only [serveHeads, e1, if_pos room, eo, bind_tc_ok]; rfl, spent, .inl rfl⟩
  · next c =>
    obtain ⟨⟨v', w⟩, rfl, rfl, k⟩ := k
    exact ⟨.gave [bytes w.val], _, _, by
        rw [if_neg fun w => c w.2, show bytes w.val = _ from k]
        exact law_once (said := .gave [bytes y.val]) (fun _ => by simp only [serve, e1, if_pos room, er, bind_tc_ok]) _,
      fun _ => by simp only [serveHeads, e1, if_pos room, eo, bind_tc_ok], 
      next (v := .revealed v') (d := ssid) (bound := (a.i, dig v'.session, bytes ctx.val, bytes msg.val) :: s.bound) ⟨⟨_, j1⟩, named.symm⟩,
      .inr ⟨a.i, ssid, not_not.1 c, by rw [← named]⟩⟩
/-- All moves. -/
theorem tracks (y) : Tracks O (R Y.r) g seeds coins y := by
  obtain ⟨y, u⟩ := y
  cases y
  exacts [tracks_deal M hr hg _ _ _ _, tracks_load M hr _ _ _ _ _, tracks_commit M P hr _ _ _ _, tracks_of fun s nm t h =>
    let ⟨said, s', t', a, b, c, _⟩ := fixes_reveal M P hr hg seeds coins u _ _ _ _ s nm t h; ⟨said, (s', nm), t', a, b, c⟩,
    tracks_flag M P hr _ _ _ _ _, tracks_respond M P hr _ _ _ _ _]
end AllLive.Tie.Heads
