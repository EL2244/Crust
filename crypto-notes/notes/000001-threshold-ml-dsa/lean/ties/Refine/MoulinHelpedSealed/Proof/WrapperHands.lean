import Refine.MoulinHelpedSealed.Proof.WrapperOuter
import Refine.MoulinHelpedSealed.Proof.WrapperSeat
import Refine.MoulinHelpedSealed.Proof.Deposit
import Refine.MoulinHelpedSealed.Inner.Take
/-! # The wrapper: a reply of the batch -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
open Aeneas.Std.WP
open Refine.HelpedLayer (Among Seated Waits Tested Wrapped Cuts onChannel digest closedBytes Leaves Octets)
variable {G : Setup} {V α : Type}

namespace Fixed
variable {F : Fixed G V} {key : KeyInfo} {v : Vals} {a b : Proc G} {H : Here G} {pl : Place G} {s : sealed.party.Prepare prepare.Either}
  {ReadyAt : moulin_helped.deposit.Ready → (ℕ → Option (Option Going)) → Proc G → Prop} {d : Bench G V} {p : ℕ} {e : Seat G} {y inner : Bytes} {keys : Party G → Dig}
theorem digest_of {x : Array U8 64#usize} {z : Dig} (h : bytes x.val = List.ofFn z) : digest x = z :=
  List.ofFn_injective ((HelpedLayer.digest_bytes x).trans h)
theorem hashes_of {x : prepare.Prepare prepare.Either} (sh : Shown F.X key x H pl) (h : F.Beside key v a H pl) (z : a.depth ≠ 0) :
    digest x.early.ch.view = a.th ∧ digest x.early.ch.session = a.rid := by
  obtain ⟨_, _, ch⟩ := sh.ch
  have bg := (h.stands.2.2.2.2.1 z).2
  have c := sh.count; have dp := h.stands.1
  have n : H.l.n ≠ 0 := by cases pl <;> simp only [depthAt] at c dp <;> omega
  exact ⟨digest_of ((ch.view n).trans bg.th), digest_of ((ch.session n).trans bg.rid)⟩
/-- The round of the crate passes on what the sealed round gives, but for a ready batch. -/
theorem round_err {y : Slice U8} {u x} (q : sealed.party.Prepare.round (X := F.X.ext) (Helped.either F.X) s y = .ok (.Err u, x)) :
    moulin_helped.sealed.Prepare.round (X := F.X.ext) s y = .ok (.Err u, x) := by
  unfold moulin_helped.sealed.Prepare.round; rw [q]; simp only [bind_tc_ok, Aeneas.Std.uncurry_apply_pair, HelpedLayer.go_off, HelpedLayer.go_back]
theorem round_send {y : Slice U8} {m x} (q : sealed.party.Prepare.round (X := F.X.ext) (Helped.either F.X) s y = .ok (.Ok (.Send m), x)) :
    moulin_helped.sealed.Prepare.round (X := F.X.ext) s y = .ok (.Ok (.Send m), x) := by
  unfold moulin_helped.sealed.Prepare.round; rw [q]; simp only [bind_tc_ok, Aeneas.Std.uncurry_apply_pair, HelpedLayer.go_on]
theorem round_last {y : Slice U8} {m x} (q : sealed.party.Prepare.round (X := F.X.ext) (Helped.either F.X) s y = .ok (.Ok (.Done none m), x)) :
    moulin_helped.sealed.Prepare.round (X := F.X.ext) s y = .ok (.Ok (.Done none m), x) := by
  unfold moulin_helped.sealed.Prepare.round; rw [q]; simp only [bind_tc_ok, Aeneas.Std.uncurry_apply_pair, HelpedLayer.go_on]
theorem round_ready {y : Slice U8} {z m x c ready term last x' nm}
    (q : sealed.party.Prepare.round (X := F.X.ext) (Helped.either F.X) s y = .ok (.Ok (.Done (some z) m), x))
    (e₁ : moulin_helped.committee.signers x.inner.early.task = .ok c) (e₂ : moulin_helped.deposit.Ready.deposit (X := F.X.ext) z c.deref = .ok (ready, term))
    (e₃ : sealed.party.Prepare.last (X := F.X.ext) (Helped.either F.X) x ready.batch.ch term = .ok (last, x'))
    (e₄ : moulin_helped.committee.named x.inner.early.task = .ok nm) :
    moulin_helped.sealed.Prepare.round (X := F.X.ext) s y = .ok (.Ok (.Done (some { ready with named := nm }) last), x') := by
  unfold moulin_helped.sealed.Prepare.round; rw [q]
  simp only [bind_tc_ok, Aeneas.Std.uncurry_apply_pair, HelpedLayer.go_on, sealed.party.Prepare.early, prepare.Prepare.impl.early, e₁, e₂, e₃, e₄]
/-- The channel of a ready batch is seated among the parties of its task. -/
theorem seated_of {R : HelpedLayer.Reading G} (hR : R.number = G.point) {c : channel.Channel} {early skew} (h : Helped.ChannelIs .live early skew c H)
    (hr : H.l.task.receivers = ∅) (hp : H.l.party = F.i) (hk : ∀ j ∈ H.l.task.parties, j ≠ F.i → H.keys j = List.ofFn (keys j)) (mine : H.keys F.i = [])
    (z : keys F.i = 0) : HelpedLayer.Seated R c H.l.task.partyList [] F.i keys := by
  have rl : H.l.task.receiverList = [] := list_plain hr
  have pl : Helped.partyList H.l.task = H.l.task.partyList := by rw [Helped.partyList, rl, List.append_nil]
  have nd : H.l.task.partyList.Nodup := Finset.sort_nodup ..
  have ks := h.keys; rw [if_pos rfl, pl] at ks
  have me := h.me; rw [if_neg nofun, hp] at me
  have mem := h.member; rw [hp] at mem
  refine ⟨by rw [List.append_nil]; exact (Finset.sortedLT_sort H.l.task.parties).pairwise, by have := h.group.sound.size_le; rw [pl] at this; simpa using this, h.group.old,
    ⟨by rw [h.group.new, hr]; rfl, by rw [h.group.joining, rl]⟩, ⟨fun _ _ => by rw [hR], nofun⟩, ?_, ?_⟩
  · have := Helped.party_at mem; rw [pl] at this; rw [List.append_nil, me]; exact this
  · rw [List.append_nil]
    refine HelpedLayer.flat_of_blocks keys _ _ (by rw [bytes_length]; exact ks.1) fun p hp' => ?_
    have at' : Helped.placeOf H.l.task H.l.task.partyList[p] = p := by rw [Helped.placeOf, pl]; exact nd.idxOf_getElem p hp'
    by_cases e : H.l.task.partyList[p] = F.i
    · have := h.own rfl (hp ▸ mine); rw [hp, ← e, at'] at this; rw [this, e, z]; rfl
    · have k := hk _ ((mem_sort _).1 (List.getElem_mem hp')) e
      have := ks.2 _ (List.getElem_mem hp') (hp ▸ e) (by rw [k]; simp); rw [at'] at this; exact this.trans k
/-- The reply y has passed the outer tests, and the inner round on it has the value q. -/
structure Hands (F : Fixed G V) (a : Proc G) (s : sealed.party.Prepare prepare.Either) (keys : Party G → Dig) (y inner : Bytes) (cut : Slice U8) (tail : Octets)
    (q : Helped.Shut.Turned) : Prop where
  agree : ∀ j ∈ a.t.parties, j ≠ F.i → keys j = F.store.2.1 j
  among : Among (F.readingFor a inner) F.i keys s.inner (row a) (a.t.holders.sort (· ≤ ·))
  tested : Tested (F.readingFor a inner) F.i keys F.store.2.2 (F.dueAt a) (bytes (slice y).val) (.inr (inner, bytes tail.val))
  (cuts : Cuts (slice y) cut inner) (ne : tail.val ≠ [])
  round : prepare.Prepare.round (X := F.X.ext) (Helped.either F.X) (onChannel s.inner { s.inner.early.ch with tail := tail }) cut = .ok q
variable {cut : Slice U8} {tail : Octets} {p' : prepare.Prepare prepare.Either} (g : F.Good) (st : e.stands = .batch s) (o : F.Outer a s)
include g st o
theorem Hands.aborts {u} (t : F.Hands a s keys y inner cut tail (.Err u, p')) :
    feeds F.N F.X F.i F.store d p e (.reply y) = seatAfter d p e (heard F.N u) e.rid .dropped := by
  obtain ⟨⟨r, z⟩, q, -, rfl, -⟩ := spec_imp_exists (((claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Helped.either F.X)).1.passes s _ [] _ (slice y) cut inner tail _
    [] [] o.sound t.among.seated (List.append_nil _).symm o.due t.tested t.cuts t.round (by simp))
  simp only [feeds, st]; exact after_ok (round_err q) _
theorem Hands.moves {z} (t : F.Hands a s keys y inner cut tail (.Ok z, p')) (n : a.depth ≠ 0) :
    digest p'.early.ch.view = F.X.hashOf "view" [List.ofFn a.th, (unframe (bytes cut.val)).1, bytes tail.val] ∧
      p'.early.ch.round.val = a.depth + 2 ∧ digest p'.early.ch.session = a.rid := by
  have r := o.round
  obtain ⟨h1, h2, h3, -⟩ := ((claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Helped.either F.X)).2.moves (onChannel s.inner { s.inner.early.ch with tail := tail }) cut z p'
    (by show s.inner.early.ch.round.val ≠ 1; omega) t.ne t.round
  exact ⟨by rw [h1, ← (o.hashes n).1, HelpedLayer.digest_bytes]; rfl, h2.trans (congrArg (· + 1) r), by rw [h3]; exact (o.hashes n).2⟩
/-- The last reply: the code forms the deposit and seals it on the channel of the ready batch. -/
theorem Hands.ready {z m H' keep pool w} (I : Helped.Shut.InnerClaim G F.X) (S : Seated F.BatchAt ReadyAt e a) (h : F.Beside key v a H pl)
    (t : F.Hands a s keys y inner cut tail (.Ok (.Done (some z) m), p')) (n : 17 ≤ a.depth) (bz : Helped.Short.Batched F.X z H' keep pool)
    (D : F.Deposits a H' keep pool w) (tk : H'.l.task = a.t.afterCommit)
    (rd : ∀ b a H c p, F.Loaded b a H c p → (∀ k, a.memory.phases (k + 1) = none) → ReadyAt b (fun _ => none) a) :
    F.Agrees F.BatchAt ReadyAt d p a (.reply y) (feeds F.N F.X F.i F.store d p e (.reply y)) w := by
  obtain ⟨b, u, rfl, ln, bt, bd, br, ph, ow, ld⟩ := D z bz
  obtain ⟨⟨r, x⟩, q, h1, rfl, hy, -⟩ := spec_imp_exists (((claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Helped.either F.X)).1.passes s _ [] _ (slice y) cut inner tail _
    [] [] o.sound t.among.seated (List.append_nil _).symm o.due t.tested t.cuts t.round (by simp))
  obtain rfl : x.inner = p' := h1
  have lists : Helped.Shut.Lists (owned x.inner.early.task.parts.val) H'.l.task := by rw [I.keeps.2 _ _ _ _ t.round, tk]; exact o.signers.after
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (Helped.Shut.signers_spec g.suits.laid.ok H' (c := x.inner.early.task) lists)
  obtain ⟨nm, en, -⟩ := spec_imp_exists (Helped.Short.named_spec (c := x.inner.early.task) (by simpa [owned] using (List.getElem?_eq_some_iff.1 lists).1))
  obtain ⟨⟨ready, term⟩, ed, em, pub, rin, rest⟩ := spec_imp_exists (Helped.Short.deposit_spec bz (signers := c.deref) (by
    rw [show c.deref.val = c.val from Slice.from_val ..]; exact hc))
  have L := ld { ready with named := nm } (OffPad.short (fun x hx => (ow x hx).symm) (Helped.Short.Ready.named ⟨pub, rin, rest⟩ nm))
  have ch := rin.batch.ch
  have af := Refine.Helped.Prep.after_facts h.task
  have pa : H'.l.task.parties = taggers b.t b.depth := by rw [tk, af.2.2.1, taggers, if_pos (by omega), bt]
  have sub : ∀ j ∈ taggers b.t b.depth, j ∈ a.t.parties := fun j m => bt ▸ taggers_sub _ _ m
  have rc : H'.l.task.receivers = ∅ := by obtain ⟨_, _, _, e⟩ := rin.batch.task; rw [e]; rfl
  let ks (j : Party G) : Dig := if j = F.i then 0 else F.store.2.1 j
  have se : HelpedLayer.Seated (F.readingFor a inner) ready.batch.ch H'.l.task.partyList [] F.i ks := seated_of (H := Helped.Sign.rested H') rfl ch rc L.party.2
    (fun j m c => (L.keys j (by rw [bt, ← af.2.2.1, ← tk]; exact m) c).trans (by simp only [ks, if_neg c])) L.mine (if_pos rfl)
  obtain ⟨⟨out, x'⟩, el, l, xi, -⟩ := spec_imp_exists (((claims g (F.readingFor a inner) F.i ks F.store.2.2).batch _ (Helped.either F.X)).1.last x ready.batch.ch _ [] none term
    ⟨se, by rw [← bytes_length, em]; exact ln⟩ (hy ▸ o.due.spent))
  have tg : HelpedLayer.tagging ready.batch.ch H'.l.task.partyList [] = taggers b.t b.depth := by
    have kd : ready.batch.ch.group.kind ≠ .Reshare := by
      obtain ⟨_, _, _, e⟩ := rin.batch.task
      rw [ch.group.kind, show (Helped.Sign.rested H').l.task = _ from e, Helped.kindOf]; split <;> nofun
    rw [HelpedLayer.tagging, if_neg fun u => kd u.1, List.append_nil, ← pa]; exact sort_toFinset ..
  have vw : digest ready.batch.ch.view = b.th := digest_of ((ch.view (by have := rin.batch.past; show H'.l.n ≠ 0; omega)).trans L.th)
  rw [HelpedLayer.Seals, tg, vw] at l
  dsimp only at l
  rw [read_view_close h.member (fun j m => h.members j (sub j m)) (fun j _ c => if_neg c), em] at l
  have ne : out.val ≠ [] := fun c => by
    have := congrArg List.length l.1
    rw [c, closedBytes, asks_close] at this
    simp only [Sealed.OnBytes.under, List.length_append, List.length_mapIdx, List.length_replicate, bytes_length, List.length_nil] at this
    omega
  have : feeds F.N F.X F.i F.store d p e (.reply y) = seatAfter d p e (lastly out) (some (digest x'.inner.early.ch.session)) (.ready { ready with named := nm } fun _ => none) := by
    simp only [feeds, st]; exact after_ok (round_ready q ec ed el en) _
  rw [this]
  exact agrees_step h.stands.2.2.1 ⟨S.1, S.2.2.1⟩ ((if_neg ne).trans (by rw [printed_sealed, l.1])) bt
    (by rw [if_neg (by omega), br, ← (t.moves g st o (by omega)).2.2, show x'.inner = x.inner from xi]) fun k => rd _ _ _ _ _ (L.aged k) ph
theorem Hands.sends {m : Octets} {last : Bool} {w} (I : Helped.Shut.InnerClaim G F.X) (S : Seated F.BatchAt ReadyAt e a) (h : F.Beside key v a H pl)
    (t : F.Hands a s keys y inner cut tail (.Ok (if last then .Done none m else .Send m), p')) (sn : F.Sends a b last (bytes m.val) w)
    (af : HelpedLayer.after s.inner (row a) (a.t.holders.sort (· ≤ ·)) = row b) (rd : p'.early.ch.round.val = a.depth + 2)
    (hs : digest p'.early.ch.view = b.th ∧ digest p'.early.ch.session = b.rid) (lz : last → a.depth ≠ 0)
    (nx : last = false → ∃ H' pl', InnerAt F.X key v p' H' pl' ∧ F.Beside key v b H' pl') :
    F.Agrees F.BatchAt ReadyAt d p a (.reply y) (feeds F.N F.X F.i F.store d p e (.reply y)) w := by
  obtain ⟨bt, bd, -, ln, u, rfl, pr⟩ := sn
  have C := (claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Helped.either F.X)
  have A : Among (F.readingFor a inner) F.i keys p' (row b) (a.t.holders.sort (· ≤ ·)) := af ▸ (C.2.seats _ cut _ p' _ _ (t.among.tail tail) t.round).1
  have sub : ∀ j ∈ taggers b.t b.depth, j ∈ a.t.parties := fun j m => bt ▸ taggers_sub _ _ m
  have tg : HelpedLayer.tagging p'.early.ch (row b) [] = taggers b.t b.depth := A.tagging.trans (sort_toFinset ..)
  obtain ⟨⟨r, x⟩, q, h1, h2⟩ := spec_imp_exists (C.1.passes s _ [] _ (slice y) cut inner tail _ (row b) [] o.sound t.among.seated (List.append_nil _).symm o.due
    t.tested t.cuts t.round fun m' c three => by
      obtain rfl : m' = m := by cases last <;> simp_all
      exact ⟨A.seated, by rw [← bytes_length]; exact ln (by dsimp only at three; omega)⟩)
  obtain rfl : x.inner = p' := h1
  have lv (out : Octets) (l : HelpedLayer.Leaves (F.readingFor a inner) F.i keys F.store.2.2 x.inner.early.ch (row b) [] last (bytes m.val) (bytes out.val)
      { s.layer with due := alloc.vec.Vec.new U8 } x.layer) :
      .octets (bytes out.val) = printed F.i F.D (faceOf b.memory 0) u ∧ Waits x.layer (F.dueAt b) ∧ (last → out.val ≠ []) := by
    by_cases z : a.depth = 0
    · rw [HelpedLayer.Leaves, if_neg (by omega)] at l
      exact ⟨by rw [pr, if_pos z, l.1], by rw [due_none.2 (by omega), l.2]; exact o.due.spent, fun c => (lz c z).elim⟩
    · rw [HelpedLayer.Leaves, if_pos (by omega), HelpedLayer.Seals, tg, hs.1] at l
      dsimp only at l
      rw [read_view_close h.member (fun j m => h.members j (sub j m)) (fun j m => t.agree j (sub j m)),
        read_due h.member (fun j m => h.members j (sub j m)) fun j m => t.agree j (sub j m)] at l
      refine ⟨by rw [pr, if_neg z, printed_sealed, l.1], by rw [dueAt, if_neg (by omega)]; exact l.2.1, fun _ c => ?_⟩
      have := congrArg List.length l.1
      rw [c, closedBytes, asks_close] at this
      simp only [Sealed.OnBytes.under, List.length_append, List.length_mapIdx, List.length_replicate, bytes_length, List.length_nil] at this
      omega
  cases last with
  | true =>
    obtain ⟨out, rfl, l, -⟩ := h2
    have : feeds F.N F.X F.i F.store d p e (.reply y) = seatAfter d p e (lastly out) (some (digest x.inner.early.ch.session)) .dropped := by
      simp only [feeds, st]; exact after_ok (round_last q) _
    rw [this]
    exact agrees_step h.stands.2.2.1 ⟨S.1, S.2.2.1⟩ ((if_neg ((lv out l).2.2 rfl)).trans (lv out l).1) bt
      (by rw [hs.2]; exact (if_neg (show ¬ b.depth = 0 by omega)).symm) fun _ => rfl
  | false =>
    obtain ⟨out, rfl, l, f⟩ := h2
    obtain ⟨H', pl', n', h'⟩ := nx rfl
    have : feeds F.N F.X F.i F.store d p e (.reply y) = seatAfter d p e (.octets (bytes out.val)) (some (digest x.inner.early.ch.session)) (.batch x) := by
      simp only [feeds, st]; exact after_ok (round_send q) _
    rw [this, show ({ b with live := !false } : Proc G) = b by rw [show (!false) = b.live from h'.live.symm]]
    refine agrees_step h.stands.2.2.1 ⟨S.1, S.2.2.1⟩ (lv out l).1 bt (by rw [hs.2, if_neg (by omega)]) fun k => ⟨⟨⟨keys, bt ▸ t.agree, ?_⟩, ?_, fun _ => hs, (lv out l).2.1, f, ?_⟩,
      key, v, H', pl', n', h'.aged k⟩
    · rw [← bt] at A; exact seats A rfl
    · show _ = b.depth + 1; omega
    · rw [I.keeps.2 _ _ _ _ t.round]; exact bt ▸ o.signers
end Fixed
end Refine.MoulinHelpedSealed
