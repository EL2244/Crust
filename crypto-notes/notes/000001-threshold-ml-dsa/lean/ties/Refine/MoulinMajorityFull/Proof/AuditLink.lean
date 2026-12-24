import Refine.MoulinMajorityFull.Proof.AuditField
import Refine.MoulinMajorityFull.Proof.AuditLaws
import Refine.MoulinMajorityFull.Proof.LinkPad
import Refine.MoulinMajorityFull.Proof.LinkPads
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open Common _root_.Rust Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

variable {G : Setup} {x : link.Link} {H : Here G}

omit X in
theorem fields_spec {d : audit.Drawn} {t : MoulinMajority.Task G} {A rows} (hd : DrawnIs d t A rows) : d.fields ⦃ fs =>
    List.Forall₂ (FieldIs t 3 false) fs.val [.octets (t.rounders.sort (· ≤ ·)), .toCoordinator (holders t true) [(false, 40), (true, 40)]] ⦄ := by
  have l : d.audited.val.length = t.audits := by simpa [hd.card] using congrArg List.length hd.audited
  have := hd.most
  unfold audit.Drawn.fields link.RUN_KEY audit.ROWS
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨s, hs⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun y hy => ?_
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
  step as ⟨c', hc⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ c' (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun f1 e1 => ?_
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  step as ⟨s', hs'⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s' fun _ _ => rfl) fun y' hy' => ?_
  step as ⟨e, g1, g2, g3, g4, g5, g6, g7⟩
  have a : y.val = [v] := by show y.slice.val = _; rw [← hy, hs]; rfl
  have b : y'.val = [v2, v3] := by show y'.slice.val = _; rw [← hy', hs']; rfl
  have k : OctetsIs v (64 * t.audits) := by rwa [show i.val = 64 * t.audits by scalar_tac] at hv
  have first : FieldIs t 3 false c' (.octets (t.rounders.sort (· ≤ ·))) :=
    hc ▸ ⟨rfl, fun _ => ⟨by simp, by simp [h7, routeTo]⟩, h1, ⟨v, h4 ▸ a, k⟩, v, h5 ▸ a, k⟩
  have vecs : VecsAre e.entry [(false, 40), (true, 40)] := by rw [VecsAre, g4, b]; exact .cons hv2 (.cons hv3 .nil)
  have room : f1.val.length < Usize.max := by simp [e1, alloc.vec.Vec.with_capacity]; scalar_tac
  split
  · step as ⟨e', he⟩
    refine spec_mono (alloc.vec.Vec.push_spec _ e' room) fun f2 e2 => ?_
    rw [e2, e1, he]
    exact .cons first (.cons ⟨rfl, fun _ => ⟨by simp, by simp⟩, g1, vecs, g5.trans g4.symm⟩ .nil)
  · have z : t.slots = 0 := by simpa [hd.signers] using ‹¬ d.signers = true›
    refine spec_mono (alloc.vec.Vec.push_spec _ e room) fun f2 e2 => ?_
    rw [e2, e1]
    exact .cons first (.cons ⟨by rw [g6, Field.senders, holders, if_pos rfl, signers_of_zero z]; rfl,
      fun _ => ⟨by simp [g6, routeFrom], by simp [g7, routeTo]⟩, g1, vecs, g5.trans g4.symm⟩ .nil)

def padStream (X : Tables) (H : Here G) (w : String) (j a b : Party G) : MoulinMajority.Stream :=
  X.gOf w [H.runs j, MoulinMajority.le 2 (H.l.task.number a), MoulinMajority.le 2 (H.l.task.number b), MoulinMajority.le 2 0]
def padAt (X : Tables) (H : Here G) (j a b : Party G) (n : ℕ) : Twin :=
  (((padStream X H "round pad" j a b).draw Moulin.P n : Fp), ((padStream X H "field pad" j a b).draw q n : Fq))
def Seeded (H : Here G) : Prop := H.seeds.length = H.l.task.candidates ∧ ∀ y ∈ H.seeds, y.length = 64
structure Rounder (X : Tables) (H : Here G) : Prop where
  seeded : Seeded H
  keys : ∀ j ∈ H.l.task.rounders.erase H.l.party, (H.runs j).length = 64
  arcs : ∀ j ∈ H.l.task.rounders.erase H.l.party, ∀ n : Fin (2 ^ 21),
    (H.own.streams j).1 .rounding n = padAt X H j H.l.party j n ∧ (H.own.streams j).2 .rounding n = padAt X H j j H.l.party n
  unspent : ∀ j ∈ H.l.task.rounders.erase H.l.party,
    (padStream X H "round pad" j (min H.l.party j) (max H.l.party j)).Unspent' Moulin.P 0 (2816 * H.l.task.candidates) ∧
    (padStream X H "field pad" j (min H.l.party j) (max H.l.party j)).Unspent' q 0 (2816 * H.l.task.candidates)
  dither : ∀ c < H.l.task.candidates, H.dither c = dithersOf X H.l.task.roundingRow H.l.sid H.l.ditherSalt (H.seeds.getD c []) (H.l.task.number H.l.party) c

omit X in
theorem cands_le {t : MoulinMajority.Task G} (h : t.attempts ≤ 32) : t.candidates ≤ 64 := by unfold Task.candidates Task.audits; split <;> omega
omit X in
theorem seeds_of (hx : LinkIs x H .shows) (hK : H.l.task.candidates ≤ 64) (h : Seeded H) :
    Seeds x H.l.task.candidates (H.seeds.getD · []) := by
  intro c hc
  have e := hx.seeds rfl
  have piece : ∀ (l : List Bytes) (k : ℕ), (∀ y ∈ l, y.length = 64) → k < l.length → (l.flatten.drop (64 * k)).take 64 = l.getD k [] := by
    intro l
    induction l with
    | nil => intro k _ h; simp at h
    | cons a l ih =>
      intro k g h
      have : a.length = 64 := g a (by simp)
      cases k with
      | zero => simp [this]
      | succ k =>
        rw [List.flatten_cons, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          show 64 * (k + 1) - a.length = 64 * k by omega, ih k (fun y hy => g y (by simp [hy])) (by simpa using h)]; rfl
  have len : (show alloc.vec.Vec U8 from x.seeds).val.length = 64 * H.l.task.candidates := by
    rw [← bytes_length, e, List.length_flatten, List.map_congr_left h.2, ← h.1]; simp [Nat.mul_comm]
  unfold link.Link.seed link.RUN_KEY
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨s, hs, hl⟩
  have : 64 ≤ s.val.length := by rw [hs, List.length_drop, hi]; dsimp only at len; omega
  step as ⟨r, hr, hl'⟩
  refine ⟨?_, by scalar_tac⟩
  rw [← piece _ _ h.2 (by rw [h.1]; exact hc), ← e, hr, hs, hi, vb_slice, bytes_drop]; simp [List.slice]
omit X in
theorem place_rounds (hx : LinkIs x H .shows) (hG : G.Ok) (ht : H.l.task.Ok) :
    (x.place.val < #H.l.task.rounders ↔ H.l.party ∈ H.l.task.rounders) ∧
      (x.place.val < #H.l.task.rounders → H.l.task.partyList[x.place.val]? = some H.l.party) := by
  obtain ⟨hp, e⟩ := List.getElem?_eq_some_iff.1 (show (allParties H.l.task)[x.place.val]? = _ from hx.place)
  have f := f_bounds hG ht; have r := rounders_card hG ht
  have l : H.l.task.partyList.length = #H.l.task.parties := length_sort _
  refine ⟨?_, fun c => by rw [← hx.place, partyOfPlace, List.getElem?_append_left (by omega)]⟩
  have := inSide_iff ht .Rounders (p := x.place.val) hp
  rw [e, sideParties, mem_sort] at this
  rw [← this, inSide, placesOf]; omega
theorem rounds_of (hx : LinkIs x H .shows) (hG : G.Ok) (ht : H.l.task.Ok) (hb : H.l.task.receivers = ∅) (hK : H.l.task.candidates ≤ 64)
    (hi : H.l.party ∈ H.l.task.rounders) (h : Rounder X.toTables H) : Rounds x (2816 * H.l.task.candidates) (weightIn H.l.task.rounders H.l.party)
      (padOver H.l.party H.l.task.rounders H.own.streams .rounding) := by
  obtain ⟨hp, e⟩ := List.getElem?_eq_some_iff.1 (show (allParties H.l.task)[x.place.val]? = _ from hx.place)
  have nw : H.l.task.receiverList = [] := by simp [Task.receiverList, hb]
  have np : NewPoints H.l.task := fun k h => by simp [nw] at h
  have f := f_bounds hG ht; have r := rounders_card hG ht; have m := olds_le hG ht
  have l : H.l.task.partyList.length = #H.l.task.parties := length_sort _
  have sm : MoulinMajorityFull.Small H.l.task := by
    have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    simp only [MoulinMajorityFull.Small, nw, List.append_nil]; omega
  have w {m} [Fact m.Prime] := weightOf_game (m := m) ht .Rounders (p := x.place.val) hp
  simp only [e, sideParties, mem_sort, hi, if_true, sort_toFinset] at w
  have pl : sidePlaces H.l.task .Rounders = Ico 0 #H.l.task.rounders := by rw [sidePlaces, placesOf]; congr 1; dsimp only; omega
  have here : x.place.val < #H.l.task.rounders := (place_rounds hx hG ht).1.2 hi
  set seat := fun p => placeParty H.l.task p H.l.party
  have at' (p) (hp : p < #H.l.task.rounders) : seat p = H.l.task.partyList[p] := by
    simp [seat, placeParty, allParties, nw, List.getElem?_eq_getElem (show p < H.l.task.partyList.length by omega)]
  have me : seat x.place.val = H.l.party := by simp only [seat, placeParty]; rw [List.getD_eq_getElem _ _ hp, e]
  have mono : ∀ p ∈ Ico 0 #H.l.task.rounders, ∀ q ∈ Ico 0 #H.l.task.rounders, p < q ↔ seat p < seat q := fun p hp q hq => by
    rw [at' p (mem_Ico.1 hp).2, at' q (mem_Ico.1 hq).2]
    exact ((sortedLT_sort _).getElem_lt_getElem_iff).symm
  have img : (Ico 0 #H.l.task.rounders).image seat = H.l.task.rounders := by
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
      rw [at' p (mem_Ico.1 hp).2, ← mem_sort (· ≤ ·), rounders_sort]
      exact List.mem_take_iff_getElem.2 ⟨p, by have := (mem_Ico.1 hp).2; omega, rfl⟩
    · rw [card_image_of_injOn (LinkPad.injOn_of_order seat _ mono)]; simp
  have other (p) (hp : p ∈ Ico 0 #H.l.task.rounders) (ne : p ≠ x.place.val) : seat p ∈ H.l.task.rounders.erase H.l.party := by
    rw [← img, ← me, LinkPad.image_erase seat _ mono _ (by simpa using here)]
    exact mem_image_of_mem _ (mem_erase.2 ⟨ne, hp⟩)
  have stream (word p) (hp : p ∈ Ico 0 #H.l.task.rounders) (ne : p ≠ x.place.val) :
      runStream H.l.task H.runs H.l.party word (seat (min x.place.val p)) (seat (max x.place.val p)) [MoulinMajority.le 2 ((0#usize : Usize).val % 65536)] =
        padStream X.toTables H word (seat p) (min H.l.party (seat p)) (max H.l.party (seat p)) := by
    have hh : x.place.val ∈ Ico 0 #H.l.task.rounders := by simpa using here
    rcases lt_or_gt_of_ne ne with c | c
    · have := (mono p hp _ hh).1 c
      rw [me] at this
      rw [min_eq_right c.le, max_eq_left c.le, min_eq_right this.le, max_eq_left this.le, me, runStream, if_neg this.ne]; rfl
    · have := (mono _ hh p hp).1 c
      rw [me] at this
      rw [min_eq_left c.le, max_eq_right c.le, min_eq_left this.le, max_eq_right this.le, me, runStream, if_pos rfl]; rfl
  have pad {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6) (word : String)
      (half : Twin →+ ZMod m) (hh : ∀ j a b n, half (padAt X.toTables H j a b n) = ((padStream X.toTables H word j a b).draw m n : ZMod m))
      (hu : ∀ j ∈ H.l.task.rounders.erase H.l.party,
        (padStream X.toTables H word j (min H.l.party j) (max H.l.party j)).Unspent' m 0 (2816 * H.l.task.candidates))
      (label) (sp : Spells label word) (s : Slice F) (v) (hs : Tab (Is L) s.val (2816 * H.l.task.candidates) v) :
      x.pad_run I label 0#usize .Rounders s ⦃ r => Tab (Is L) r.val (2816 * H.l.task.candidates) fun j =>
        v j + half (padOver H.l.party H.l.task.rounders H.own.streams .rounding j) ⦄ := by
    refine spec_mono (Link.pad_run_spec L hw hG hx (by decide) (hx.showing rfl).2.1 ht np sm label word sp 0#usize .Rounders s
      (by simpa [pl] using here) (fun p hp ne => ?_) (fun p hp ne => h.keys _ (other p (pl ▸ hp) ne)) (by rw [hs.1]; omega)
      (residues_tab hs).1 fun p hp ne => ?_) fun r ⟨r1, r2, r3⟩ => ⟨r1.trans hs.1, fun k hk => ⟨r2 _ (List.getElem_mem _), ?_⟩⟩
    · have := other p (pl ▸ hp) ne
      rw [Task.partners, if_pos (.inl (List.mem_toFinset.1 (rounders_subset hG ht hi))), List.mem_erase_of_ne (mem_erase.1 this).1,
        List.mem_append, at' p (mem_Ico.1 (pl ▸ hp)).2]
      exact .inl (List.getElem_mem _)
    · rw [hs.1, stream word p (pl ▸ hp) ne]; exact hu _ (other p (pl ▸ hp) ne)
    · have hk' : k < s.val.length := r1 ▸ hk
      have := r3 k hk'
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
        List.getElem_map, (hs.2 k hk').2] at this
      have k21 : k < 2 ^ 21 := by rw [hs.1] at hk'; omega
      have er := LinkPad.image_erase seat _ mono _ (show x.place.val ∈ _ by simpa using here)
      rw [img, me] at er
      beta_reduce
      rw [this, padOver, if_pos hi, Finset.sum_apply, map_sum, pl, LinkMath.padOn, if_pos (by simpa using here), er]
      refine congrArg _ ?_
      rw [sum_image fun a ha b hb e => LinkPad.injOn_of_order seat _ mono (mem_of_mem_erase ha) (mem_of_mem_erase hb) e]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨ne, hp⟩ := mem_erase.1 hp
      have a := h.arcs _ (other p hp ne) ⟨k, k21⟩
      have o := mono _ (by simpa using here) p hp
      rw [me] at o
      rw [stream word p hp ne]
      by_cases c : x.place.val < p
      · rw [if_pos c, if_pos (o.1 c), min_eq_left (o.1 c).le, max_eq_right (o.1 c).le, ← hh, ← a.1, nth, dif_pos k21]
      · have := not_lt.1 (o.not.1 c)
        rw [if_neg c, if_neg (o.not.1 c), min_eq_right this, max_eq_left this, ← hh, ← a.2, Pi.neg_apply, map_neg, nth, dif_pos k21]
  refine ⟨spec_mono (quorum_weight_spec fpLaws hG np hx.group sm .Rounders x.place hp) fun r e => ⟨e.1, ?_⟩,
    spec_mono (quorum_weight_spec fqLaws hG np hx.group sm .Rounders x.place hp) fun r e => ⟨e.1, ?_⟩,
    pad fpLaws (by decide) "round pad" (AddMonoidHom.fst ..) (fun _ _ _ _ => rfl) fun j hj => (h.unspent j hj).1,
    pad fqLaws (by decide) "field pad" (AddMonoidHom.snd ..) (fun _ _ _ _ => rfl) fun j hj => (h.unspent j hj).2⟩
  · rw [e.2, w, weightIn, if_pos hi, MoulinMajority.weight, Prod.fst_prod]; exact prod_congr (by ext; simp) fun _ _ => by simp
  · rw [e.2, w, weightIn, if_pos hi, MoulinMajority.weight, Prod.snd_prod]; exact prod_congr (by ext; simp) fun _ _ => by simp

theorem field_meets (hx : LinkIs x H .shows) (hG : G.Ok) (ht : H.l.task.Ok) (hb : H.l.task.receivers = ∅) (hK : H.l.task.attempts ≤ 32)
    (h : H.l.party ∈ H.l.task.rounders → Rounder X.toTables H) (on : audit.Rounding) (ho : RoundingIs on H.l.task H.l.sid H.l.ditherSalt)
    (P : Plan) (cx : Slice field.Fp) (mq : Slice field.Fq)
    (hp : Tab IsP cx.val (2816 * H.l.task.candidates) fun j => (P.nonceMask H.l.task H.l.party H.own j).1)
    (hq : Tab IsQ mq.val (2816 * H.l.task.candidates) fun j => (P.nonceMask H.l.task H.l.party H.own j).2) :
    on.field x cx mq ⦃ v => bytes v.val =
      if H.l.party ∈ H.l.task.rounders then MoulinMajority.pack [(true, 2816 * H.l.task.candidates)] (P.roundingMessage H.l.task H.l.party H.own) else [] ⦄ := by
  obtain ⟨p1, p2⟩ := place_rounds hx hG ht
  replace hK := cands_le hK
  refine spec_mono (field_spec on ho.class (ho.thins hG ht) writes x (rounders_of hx.group hG ht) hK (fun c => ⟨seeds_of hx hK (h (p1.1 c)).seeded,
    rounds_of hx hG ht hb hK (p1.1 c) (h (p1.1 c))⟩) cx mq hp hq) fun v e => ?_
  rw [e]
  by_cases c : H.l.party ∈ H.l.task.rounders
  · rw [if_pos c, if_pos (p1.2 c), ← fieldAt_field P _ _ _ c, p2 (p1.2 c), ho.sid, ho.nu, Draw.thin_narrow hG ht]
    refine Byte.pack_congr _ _ _ (fun n hn => absurd hn (by simp [Form.span, span])) fun n hn => ?_
    have : n < 2816 * H.l.task.candidates := by simpa [Form.span, span] using hn
    simp only [ofQ, fieldAt, Here.own, (h c).dither (n / 2816) (by omega), Option.elim_some, Task.row]
  · rw [if_neg c, if_neg (p1.not.2 c)]
omit X in
theorem entries_meets (hx : LinkIs x H .shows) (hG : G.Ok) (ht : H.l.task.Ok) (h : H.l.party ∈ H.l.task.rounders → Seeded H)
    {r : Broadcast G} {d : audit.Drawn} (hd : DrawnIs d H.l.task r.audited r.rows) {c} (hc : ClassReads c (G.params H.l.task.committee)) (P : Plan)
    (p : dealt.Points) {n n'} (hp : Tab IsP (show alloc.vec.Vec field.Fp from p.kept).val n fun j => (P.nonceMask H.l.task H.l.party H.own j).1)
    (hq : Tab IsQ (show alloc.vec.Vec field.Fq from p.kept_q).val n' fun j => (P.nonceMask H.l.task H.l.party H.own j).2)
    (h1 : 2816 * H.l.task.candidates ≤ n) (h2 : 2816 * H.l.task.candidates ≤ n') : d.entries x c p ⦃ v => owned v.val =
      [if H.l.party ∈ H.l.task.rounders then (r.audited.sort (· ≤ ·)).flatMap (H.seeds.getD · []) else [],
        MoulinMajority.pack [(false, 40), (true, 40)] (P.audit H.l.task H.l.party H.own r).toCoordinator] ⦄ := by
  obtain ⟨p1, -⟩ := place_rounds hx hG ht
  refine spec_mono (entries_spec hd.toDrawnOf x (rounders_of hx.group hG ht) (fun c => seeds_of hx (cands_le hd.attempts) (h (p1.1 c))) (ClassReads.is hc) writes p
    hp hq h1 h2) fun v e => ?_
  rw [e, ← toldOf_audit]
  simp only [p1, Task.row]
end Refine.MoulinMajorityFull.Audit
