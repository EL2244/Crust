import Refine.MoulinSealedBound.Proof.WrapperOuter
import Refine.MoulinSealedBound.Inner.Take
/-! # The wrapper: a reply of the batch -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Moulin.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Moulin.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinMajority.ByteBlame.Road.Sight (Alike Reads Outs)
open Aeneas.Std.WP
open Refine.MoulinSealed (Among Seated Waits Tested Wrapped Cuts onChannel digest closedBytes Leaves Octets)
variable {G : Setup} {V α : Type}

namespace Fixed
variable {F : Fixed G V} {key : KeyInfo} {v : Vals} {a b : Proc G} {H : Here G} {pl : Place G} {s : sealed.party.Prepare prepare.Either}
  {ReadyAt : sign.Batch → (ℕ → Option (Option sign.Signing)) → Proc G → Prop} {d : Bench G V} {p : ℕ} {e : Seat G} {y inner : Bytes} {keys : Party G → Dig}
theorem digest_of {x : Array U8 64#usize} {z : Dig} (h : bytes x.val = List.ofFn z) : digest x = z :=
  List.ofFn_injective ((MoulinSealed.digest_bytes x).trans h)
theorem hashes_of {x : prepare.Prepare prepare.Either} (sh : Shown F.X key x H pl) (h : F.Beside key v a H pl) (z : a.depth ≠ 0) :
    digest x.early.ch.view = a.th ∧ digest x.early.ch.session = a.rid := by
  obtain ⟨_, _, ch⟩ := sh.ch
  have bg := (h.stands.2.2.2.2.1 z).2
  have c := sh.count; have dp := h.stands.1
  have n : H.l.n ≠ 0 := by cases pl <;> simp only [depthAt] at c dp <;> omega
  exact ⟨digest_of ((ch.view n).trans bg.th), digest_of ((ch.session n).trans bg.rid)⟩
/-- The reply y has passed the outer tests, and the inner round on it has the value q. -/
structure Hands (F : Fixed G V) (a : Proc G) (s : sealed.party.Prepare prepare.Either) (keys : Party G → Dig) (y inner : Bytes) (cut : Slice U8) (tail : Octets)
    (q : Moulin.Shut.Turned) : Prop where
  agree : ∀ j ∈ a.t.parties, j ≠ F.i → keys j = F.store.2.1 j
  among : Among (F.readingFor a inner) F.i keys s.inner (row a) (a.t.signers.sort (· ≤ ·))
  tested : Tested (F.readingFor a inner) F.i keys F.store.2.2 (F.dueAt a) (bytes (slice y).val) (.inr (inner, bytes tail.val))
  (cuts : Cuts (slice y) cut inner) (ne : tail.val ≠ [])
  round : prepare.Prepare.round (X := F.X.ext) (Moulin.either F.X) (onChannel s.inner { s.inner.early.ch with tail := tail }) cut = .ok q
variable {cut : Slice U8} {tail : Octets} {p' : prepare.Prepare prepare.Either} (g : F.Good) (st : e.stands = .batch s) (o : F.Outer a s)
include g st o
theorem Hands.aborts {u} (t : F.Hands a s keys y inner cut tail (.Err u, p')) :
    feeds F.N F.X F.store d p e (.reply y) = seatAfter d p e (heard F.N u) e.rid .dropped := by
  obtain ⟨⟨r, z⟩, q, -, rfl, -⟩ := spec_imp_exists (((claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Moulin.either F.X)).1.passes s _ [] _ (slice y) cut inner tail _
    [] [] o.sound t.among.seated (List.append_nil _).symm o.due t.tested t.cuts t.round (by simp))
  simp only [feeds, st]; exact after_ok q _
theorem Hands.moves {z} (t : F.Hands a s keys y inner cut tail (.Ok z, p')) (n : a.depth ≠ 0) :
    digest p'.early.ch.view = F.X.hashOf "view" [List.ofFn a.th, (unframe (bytes cut.val)).1, bytes tail.val] ∧
      p'.early.ch.round.val = a.depth + 2 ∧ digest p'.early.ch.session = a.rid := by
  have r := o.round
  obtain ⟨h1, h2, h3, -⟩ := ((claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Moulin.either F.X)).2.moves (onChannel s.inner { s.inner.early.ch with tail := tail }) cut z p'
    (by show s.inner.early.ch.round.val ≠ 1; omega) t.ne t.round
  exact ⟨by rw [h1, ← (o.hashes n).1, MoulinSealed.digest_bytes]; rfl, h2.trans (congrArg (· + 1) r), by rw [h3]; exact (o.hashes n).2⟩
theorem Hands.ready {z m} (S : Seated F.BatchAt ReadyAt e a) (t : F.Hands a s keys y inner cut tail (.Ok (.Done (some z) m), p')) (n : a.depth ≠ 0) (hm : m.val = [])
    (bt : b.t = a.t) (bd : b.depth = a.depth + 1) (br : b.rid = a.rid) (rd : ∀ k, ReadyAt z (fun _ => none) { b with age := k }) :
    F.Agrees F.BatchAt ReadyAt d p a (.reply y) (feeds F.N F.X F.store d p e (.reply y)) (some (.nothing, b)) := by
  obtain ⟨⟨r, x⟩, q, h1, rfl, -⟩ := spec_imp_exists (((claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Moulin.either F.X)).1.passes s _ [] _ (slice y) cut inner tail _
    [] [] o.sound t.among.seated (List.append_nil _).symm o.due t.tested t.cuts t.round (by simp))
  have : feeds F.N F.X F.store d p e (.reply y) = seatAfter d p e (lastly m) (some (digest x.inner.early.ch.session)) (.ready z fun _ => none) := by
    simp only [feeds, st]; exact after_ok q _
  rw [this]
  exact agrees_step ⟨S.1, S.2.2.1⟩ (if_pos hm) bt (by rw [if_neg (by omega), br, ← (t.moves g st o n).2.2, show x.inner = p' from h1]) rd
theorem Hands.sends {m : Octets} {last : Bool} {w} (S : Seated F.BatchAt ReadyAt e a) (h : F.Beside key v a H pl)
    (t : F.Hands a s keys y inner cut tail (.Ok (if last then .Done none m else .Send m), p')) (sn : F.Sends a b last (bytes m.val) w)
    (af : MoulinSealed.after s.inner (row a) (a.t.signers.sort (· ≤ ·)) = row b) (rd : p'.early.ch.round.val = a.depth + 2)
    (hs : digest p'.early.ch.view = b.th ∧ digest p'.early.ch.session = b.rid) (lz : last → a.depth ≠ 0)
    (nx : last = false → ∃ H' pl', InnerAt F.X key v p' H' pl' ∧ F.Beside key v b H' pl') :
    F.Agrees F.BatchAt ReadyAt d p a (.reply y) (feeds F.N F.X F.store d p e (.reply y)) w := by
  obtain ⟨bt, bd, -, ln, u, rfl, pr⟩ := sn
  have C := (claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Moulin.either F.X)
  have A : Among (F.readingFor a inner) F.i keys p' (row b) (a.t.signers.sort (· ≤ ·)) := af ▸ (C.2.seats _ cut _ p' _ _ (t.among.tail tail) t.round).1
  have sub : ∀ j ∈ taggers b.t b.depth, j ∈ a.t.parties := fun j m => bt ▸ taggers_sub _ _ m
  have tg : MoulinSealed.tagging p'.early.ch (row b) [] = taggers b.t b.depth := A.tagging.trans (sort_toFinset ..)
  obtain ⟨⟨r, x⟩, q, h1, h2⟩ := spec_imp_exists (C.1.passes s _ [] _ (slice y) cut inner tail _ (row b) [] o.sound t.among.seated (List.append_nil _).symm o.due
    t.tested t.cuts t.round fun m' c three => by
      obtain rfl : m' = m := by cases last <;> simp_all
      exact ⟨A.seated, by rw [← bytes_length]; exact ln (by dsimp only at three; omega)⟩)
  obtain rfl : x.inner = p' := h1
  have lv (out : Octets) (l : MoulinSealed.Leaves (F.readingFor a inner) F.i keys F.store.2.2 x.inner.early.ch (row b) [] last (bytes m.val) (bytes out.val)
      { s.layer with due := alloc.vec.Vec.new U8 } x.layer) :
      .octets (bytes out.val) = printed F.i F.D (faceOf b.memory 0) u ∧ Waits x.layer (F.dueAt b) ∧ (last → out.val ≠ []) := by
    by_cases z : a.depth = 0
    · rw [MoulinSealed.Leaves, if_neg (by omega)] at l
      exact ⟨by rw [pr, if_pos z, l.1], by rw [due_none.2 (by omega), l.2]; exact o.due.spent, fun c => (lz c z).elim⟩
    · rw [MoulinSealed.Leaves, if_pos (by omega), MoulinSealed.Seals, tg, hs.1] at l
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
    have : feeds F.N F.X F.store d p e (.reply y) = seatAfter d p e (lastly out) (some (digest x.inner.early.ch.session)) .dropped := by
      simp only [feeds, st]; exact after_ok q _
    rw [this]
    exact agrees_step ⟨S.1, S.2.2.1⟩ ((if_neg ((lv out l).2.2 rfl)).trans (lv out l).1) bt
      (by rw [hs.2]; exact (if_neg (show ¬ b.depth = 0 by omega)).symm) fun _ => rfl
  | false =>
    obtain ⟨out, rfl, l, f⟩ := h2
    obtain ⟨H', pl', n', h'⟩ := nx rfl
    have : feeds F.N F.X F.store d p e (.reply y) = seatAfter d p e (.octets (bytes out.val)) (some (digest x.inner.early.ch.session)) (.batch x) := by
      simp only [feeds, st]; exact after_ok q _
    rw [this, show ({ b with live := !false } : Proc G) = b by rw [show (!false) = b.live from h'.live.symm]]
    refine agrees_step ⟨S.1, S.2.2.1⟩ (lv out l).1 bt (by rw [hs.2, if_neg (by omega)]) fun k => ⟨⟨⟨keys, bt ▸ t.agree, ?_⟩, ?_, fun _ => hs, (lv out l).2.1, f⟩,
      key, v, H', pl', n', h'.aged k⟩
    · rw [← bt] at A; exact seats A rfl
    · show _ = b.depth + 1; omega
end Fixed
end Refine.MoulinSealedBound
