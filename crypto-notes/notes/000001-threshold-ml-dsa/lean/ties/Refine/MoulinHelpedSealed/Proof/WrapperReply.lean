import Refine.MoulinHelpedSealed.Proof.WrapperHands
/-! # The wrapper: the code and the process on a reply -/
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
  {cut : Slice U8} {tail : Octets}
theorem heard_fault (u) : heard F.N (Helped.faultOf u) = .nothing := by cases u <;> rfl
theorem test_blame {X : Tables} {c q u w} (h : H.testAt X c q = .error (u, some w)) : u = .blame := by
  unfold Here.testAt at h
  repeat' split at h
  all_goals first | cases h; rfl | cases h
theorem row_same (bt : b.t = a.t) (bd : b.depth = a.depth + 1) (c : a.depth ≠ 17 ∨ a.t.slots = 0) : row a = row b := by
  unfold row taggers
  rw [bt, bd]
  rcases c with c | c
  · rw [if_congr (show 18 ≤ a.depth + 1 ↔ 18 ≤ a.depth by omega) rfl rfl]
  · simp only [holders_plain c, ite_self]
variable (g : F.Good) (I : Helped.Shut.InnerClaim G F.X) (S : Seated F.BatchAt ReadyAt e a) (st : e.stands = .batch s) (o : F.Outer a s) (h : F.Beside key v a H pl)
include g I S st o h
/-- A message after which a reply is due. -/
theorem goes_on {m p' w H' pl'} (t : F.Hands a s keys y inner cut tail (.Ok (.Send m), p')) (sn : F.Sends a b false (bytes m.val) w)
    (af : HelpedLayer.after s.inner (row a) (a.t.holders.sort (· ≤ ·)) = row b) (ea : a.depth = 0 → (s.inner.stage matches .Early _))
    (n' : InnerAt F.X key v p' H' pl') (h' : F.Beside key v b H' pl') :
    F.Agrees F.BatchAt ReadyAt d p a (.reply y) (feeds F.N F.X F.i F.store d p e (.reply y)) w := by
  refine Hands.sends (last := false) g st o I S h t sn af ?_ (hashes_of (I.shown _ _ _ _ _ n') h' (by rw [sn.2.1]; omega)) nofun fun _ => ⟨_, _, n', h'⟩
  by_cases z : a.depth = 0
  · obtain ⟨x, hx⟩ : ∃ x, s.inner.stage = .Early x := by have := ea z; split at this <;> simp_all
    have r := o.round
    rw [z]
    exact (((claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Helped.either F.X)).2.opens (onChannel s.inner { s.inner.early.ch with tail := tail }) x cut _ p' hx
      (by show s.inner.early.ch.round.val = 1; omega) t.ne t.round).2.1
  · exact (t.moves g st o z).2.1
/-- A round before the commit point. -/
theorem early_case {H' f q w} (t : F.Hands a s keys y inner cut tail q) (c : Helped.Shut.EarlyGoes F.X key v H' f q) (m : F.EarlyGoes key v a H' f w)
    (ea : s.inner.stage matches .Early _) (dp : a.depth < 17) (hn : H'.l.n = a.depth + 1) (hp : H'.l.party = F.i) (ht : H'.l.task = a.t)
    (vw : a.depth ≠ 0 → H'.l.digest = List.ofFn (F.X.hashOf "view" [List.ofFn a.th, (unframe (bytes cut.val)).1, bytes tail.val])) :
    F.Agrees F.BatchAt ReadyAt d p a (.reply y) (feeds F.N F.X F.i F.store d p e (.reply y)) w := by
  obtain ⟨r, p'⟩ := q
  have af {b : Proc G} (bt : b.t = a.t) (bd : b.depth = a.depth + 1) : HelpedLayer.after s.inner (row a) (a.t.holders.sort (· ≤ ·)) = row b := by
    rw [HelpedLayer.after, if_neg (by revert ea; cases s.inner.stage <;> simp), row_same bt bd (.inl (by omega))]
  cases f with
  | done => exact c.elim
  | ask x => exact x.elim
  | fail =>
    obtain rfl : r = _ := c.1
    rw [t.aborts g st o, heard_fault]; exact agrees_drop h.stands.2.2.1 S m (.inl rfl)
  | send x k =>
    obtain ⟨u, eu, c⟩ := c
    by_cases lk : (x.step matches .commit) = true
    · obtain ⟨-, ⟨-, -, nl, -⟩, c⟩ := (if_pos lk).mp c
      obtain ⟨b, bg, sn, nx⟩ := m ((if_pos lk).mpr nl)
      rw [← eu] at sn
      rw [hp, ht] at c
      by_cases sg : F.i ∈ a.t.holders
      · obtain ⟨er, κ, hκ, n'⟩ := (if_neg (not_not.2 sg)).mp c
        obtain rfl : r = _ := er
        rw [decide_eq_false fun u => u.2 sg] at sn
        exact goes_on g I S st o h t sn (af sn.1 sn.2.1) (fun _ => ea) n' ((if_pos lk).mp nx sg κ hκ)
      · obtain ⟨er, -⟩ := (if_pos sg).mp c
        obtain rfl : r = _ := er
        rw [decide_eq_true ⟨lk, sg⟩] at sn
        have z : a.depth ≠ 0 := by unfold lockAt at nl; split at nl <;> omega
        obtain ⟨h1, h2, h3⟩ := t.moves g st o z
        exact Hands.sends (last := true) g st o I S h t sn (af sn.1 sn.2.1) h2
          ⟨h1.trans (List.ofFn_injective ((vw z).symm.trans bg.th)), h3.trans (sn.2.2.1 z).symm⟩ (fun _ => z) nofun
    · obtain ⟨er, ⟨so, -⟩, -, -, n'⟩ := (if_neg lk).mp c
      obtain ⟨b, bg, sn, nx⟩ := m ((if_neg lk).mpr so)
      obtain rfl : r = _ := er
      rw [← eu, decide_eq_false fun u => lk u.1] at sn
      exact goes_on g I S st o h t sn (af sn.1 sn.2.1) (fun _ => ea) n' ((if_neg lk).mp nx)
theorem batch_reply (R : F.Replies) (n : InnerAt F.X key v s.inner H pl) (hy : y.length < 2 ^ 60)
    (rd : ∀ b a H c p, F.Loaded b a H c p → (∀ k, a.memory.phases (k + 1) = none) → ReadyAt b (fun _ => none) a) :
    F.Agrees F.BatchAt ReadyAt d p a (.reply y) (feeds F.N F.X F.i F.store d p e (.reply y)) (F.takes d.armed a (.reply y)) := by
  obtain ⟨keys, hk, am⟩ := o.seated
  have hb := slice_bytes hy g.suits.wide
  have me : F.i ∈ row a := List.mem_of_getElem? (by simpa using am.seated.me)
  rcases outer (keys := keys) h d.armed hy me with ⟨inner, r, ps, ne, T⟩ | ⟨tk, inner, u, T, hu⟩
  swap
  · have C := (claims g (F.readingFor a inner) F.i keys F.store.2.2).batch _ (Helped.either F.X)
    obtain ⟨⟨x, z⟩, q, rfl, -⟩ := spec_imp_exists (C.2.refused s _ _ _ (slice y) _ (seats am rfl) rfl o.due o.sound (hb.symm ▸ T) (.inl rfl))
    have : feeds F.N F.X F.i F.store d p e (.reply y) = seatAfter d p e (heard F.N u) e.rid .dropped := by simp only [feeds, st]; exact after_ok (round_err q) _
    rw [this, hu, tk]; exact agrees_drop h.stands.2.2.1 S (drops_self _) (.inl rfl)
  have ln := congrArg List.length ps.whole
  simp only [List.length_append] at ln
  have mx := HelpedLayer.wide_max g.suits.wide
  let tail : Octets := .from (unbytes (r.flatMap List.ofFn)) (by rw [unbytes_length]; omega)
  have et : bytes tail.val = r.flatMap List.ofFn := by rw [alloc.vec.Vec.from_val, bytes_unbytes]
  have ec : bytes (slice inner).val = inner := slice_bytes (by omega) g.suits.wide
  have nt : tail.val ≠ [] := fun u => by
    have := congrArg List.length et
    rw [u, HelpedLayer.flat_length fun x : Dig => x] at this
    exact ne (List.length_eq_zero_iff.1 (by simp at this; simpa using this))
  obtain ⟨q, eq, cq⟩ := spec_imp_exists (I.round key v _ H pl (slice inner) (I.listed _ _ _ _ _ tail n) nt)
  have t : F.Hands a s keys y inner (slice inner) tail q := ⟨hk, seats am rfl, by rw [hb, et]; exact T,
    bytes_injective (by rw [ec, bytes_take, hb, ps.whole, List.append_assoc, List.take_left]), nt, eq⟩
  have sh := I.shown _ _ _ _ _ n
  have mq := R key v a H pl s.inner d.armed y inner r h sh hy ps
  dsimp only at mq cq
  rw [ec, et, show Helped.unframe inner = unframe inner from rfl] at cq
  generalize ez : H.testAt F.X (unframe inner).1 (unframe inner).2 = z at mq cq
  generalize F.takes d.armed a (.reply y) = w at mq ⊢
  obtain ⟨r', p'⟩ := q
  obtain ⟨x, wd⟩ | x := z
  · obtain ⟨-, u, er, nm⟩ := cq
    obtain rfl : r' = _ := er
    obtain ⟨k, dr, hk'⟩ := mq
    rw [t.aborts g st o]
    have nm := nm ⟨Helped.Shut.idle, none, none⟩
    cases wd with
    | none =>
      obtain rfl : k = _ := hk'
      have : heard F.N u = .nothing := by
        rcases x with _ | _ | _ | _ | _ | x | _ | _ | _ <;> (try cases x) <;> first | (cases nm; rfl) | exact nm.elim | (obtain ⟨_, -, c⟩ := nm; cases c)
      rw [this]; exact agrees_drop h.stands.2.2.1 S dr (.inl rfl)
    | some wd =>
      obtain ⟨j, hj, rfl, rfl⟩ := hk'
      obtain rfl := test_blame ez
      obtain ⟨c, rfl, ec'⟩ := nm
      have pt := g.suits.laid.ok.1 j
      have : c.val = G.point j := by
        have := congrArg (fun l : Bytes => (l.getD 0 0).val) (Option.some.inj (Option.some.inj ec'))
        simp only [le, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero] at this
        simp at this
        omega
      rw [heard_complaint g (h.members j hj) this]; exact agrees_drop h.stands.2.2.1 S dr (.inr ⟨j, rfl⟩)
  have cnt := sh.count; have dp := h.stands.1
  have lk : lockAt H.l.task ≤ 17 := by unfold lockAt; split <;> omega
  have pc := h.placed
  cases pl with
  | first z =>
    obtain ⟨-, -, -, eh, -⟩ := pc
    exact early_case g I S st o h t cq mq cnt.2.2 (by rw [dp]; exact Nat.zero_lt_succ _) (by rw [dp, eh]; rfl) (by rw [eh]; rfl) (by rw [eh]; rfl) fun u => (u dp).elim
  | early k =>
    obtain ⟨b, er, -⟩ := pc
    have n0 : H.l.n ≠ 0 := cnt.1.ne'
    have sf := Helped.Shut.shut_facts (X := F.X) (secret := []) (x := x) (common := (unframe inner).1) (tail := r.flatMap List.ofFn) n0
    by_cases sp : H.SpentAt F.X x
    · obtain rfl : r' = _ := ((if_pos sp).mp cq).1
      rw [t.aborts g st o]; exact agrees_drop h.stands.2.2.1 S ((if_pos sp).mp mq) (.inl rfl)
    · exact early_case g I S st o h t ((if_neg sp).mp cq) ((if_neg sp).mp mq) cnt.2.2.2.2.2 (by have := cnt.2.1; rw [dp]; show H.l.n < 17; omega) (sf.2.2.1.trans (by rw [dp]; rfl))
        (sf.2.1.trans h.party) (sf.1.trans er.task) fun _ => sf.2.2.2.2.2.2.2.1.trans (by rw [er.begun.th, ec, et]; rfl)
  | locked κ =>
    obtain ⟨b₀, _, er, -⟩ := pc
    obtain ⟨m, er', em, n'⟩ := cq
    obtain ⟨b, sn, h'⟩ := mq
    obtain rfl : r' = _ := er'
    have nl : a.depth = lockAt a.t := by rw [dp, ← er.task]; exact cnt.1
    refine goes_on g I S st o h t (em ▸ sn) ?_ (fun u => by unfold lockAt at nl; split at nl <;> omega) n' h'
    rw [HelpedLayer.after, if_pos (by have := cnt.2.2.2.2; revert this; cases s.inner.stage <;> simp), row, taggers, sn.1, sn.2.1, nl, lockAt]
    split
    · next c => rw [holders_plain c, ite_self]
    · rfl
  | spread keep word told =>
    simp only [Helped.Shut.Goes'] at cq; simp only [Goes] at mq
    generalize fit G.point H.l.task.parties H.l.task.f (H.landingAt F.X x (unframe inner).1).lst = c at cq mq
    cases c with
    | none => obtain rfl : r' = _ := cq.1; rw [t.aborts g st o]; exact agrees_drop h.stands.2.2.1 S mq (.inl rfl)
    | some c =>
      obtain ⟨m, er', em, n'⟩ := cq
      obtain ⟨b, sn, h'⟩ := mq
      obtain rfl : r' = _ := er'
      simp only [depthAt] at dp
      refine goes_on g I S st o h t (em ▸ sn) ?_ (fun u => by omega) n' h'
      rw [HelpedLayer.after, if_neg (by have := cnt.2.2.2; revert this; cases s.inner.stage <;> simp),
        row_same sn.1 sn.2.1 (by split at dp; exacts [.inr ‹_›, .inl (by omega)])]
  | listed keep word told =>
    simp only [Helped.Shut.Goes'] at cq; simp only [Goes] at mq
    generalize fit G.point H.l.task.parties H.l.task.f (H.landingAt F.X x (unframe inner).1).lst = c at cq mq
    cases c with
    | none => obtain rfl : r' = _ := cq.2; rw [t.aborts g st o]; exact agrees_drop h.stands.2.2.1 S mq (.inl rfl)
    | some c =>
      obtain ⟨-, z, m, er', em, ry⟩ := cq
      obtain rfl : r' = _ := er'
      simp only [depthAt] at dp
      obtain ⟨c₀, L, -⟩ := pc
      exact t.ready g st o I S h (by omega) ry mq ((Helped.Shut.shut_facts (X := F.X) (secret := []) (x := x) (common := (unframe inner).1)
        (tail := r.flatMap List.ofFn) (by have := cnt.1; omega)).1.trans L.task.1) rd
end Fixed
end Refine.MoulinHelpedSealed
