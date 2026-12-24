import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajority.Join.SettleLateReply
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open Rust MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables)

theorem cut_keys_early (l : Link G) (H : Here G) (sf : Safe G) (hSec : Secrets sf l H) (hd : Disjoint l.task.parties l.task.receivers)
    (htr : l.attempts = 0) (common private' : Bytes) (x : Cut G) (hx : l.cut common private' = some x) :
    ∀ y ∈ x.ps, TagsIn y.1.1 → sf.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2 := by
  by_cases hn : 1 ≤ l.n
  · exact cut_keys l H sf hSec hd hn common private' x hx
  · intro y hy ht
    exfalso
    have hn0 : l.n = 0 := by omega
    have hz : ∃ z : List Bytes, x.ps = (l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)).zip z := by
      unfold Link.cut at hx
      dsimp only at hx
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
      obtain ⟨z1, -, z2, -, hx⟩ := hx
      exact ⟨z2, by rw [← hx]⟩
    obtain ⟨z, hz⟩ := hz
    rw [hz] at hy
    obtain ⟨fd, hfd, hy2⟩ := List.mem_flatMap.1 (List.of_mem_zip hy).1
    obtain ⟨j, hj, hyj⟩ := List.mem_map.1 hy2
    rw [← hyj] at ht
    rw [first_fields_keying l hn0 htr] at hfd
    exact Msg.tags_first l.task fd (List.mem_append_left _ hfd) ht

theorem hereL_keep (H : Here G) (x : Cut G) (common : Bytes) (h : Host) :
    (hereL X H x common h).echo = H.echo ∧ (hereL X H x common h).lists = H.lists ∧
      (hereL X H x common h).spread = H.spread ∧ (hereL X H x common h).bare = H.bare := by
  unfold hereL; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem hereL_keep' (H : Here G) (x : Cut G) (common : Bytes) (h : Host) :
    (hereL X H x common h).named = H.named ∧ (hereL X H x common h).handed = H.handed ∧
      (hereL X H x common h).dith = H.dith ∧ (hereL X H x common h).past = H.past := by
  unfold hereL; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- After a reply, the first reply names the session identifier of the link, which has 64 bytes. -/
theorem rid_after (H : Here G) (x : Cut G) (common : Bytes) (h : Host) (n : ℕ) (named : List (Party G × PairStreams × PairStreams))
    (d : List Pair) (wd : Vals) (hnn : n = H.l.n) (hn : H.past.length = H.l.n)
    (hr : 1 ≤ H.l.n → (H.reply 1).sid = fix 64 H.l.sid ∧ H.l.sid.length = 64) :
    ((midHere n x (commonL X H x common) (hereL X H x common h) named d wd).reply 1).sid =
      fix 64 (midHere n x (commonL X H x common) (hereL X H x common h) named d wd).l.sid ∧
    (midHere n x (commonL X H x common) (hereL X H x common h) named d wd).l.sid.length = 64 := by
  have hl : (midHere n x (commonL X H x common) (hereL X H x common h) named d wd).l.sid = ridOf X H.l x := by
    simp only [midHere, hereL] <;> (try split_ifs) <;> rfl
  have hp : (midHere n x (commonL X H x common) (hereL X H x common h) named d wd).past = commonL X H x common :: H.past := by
    simp only [midHere, (hereL_keep' X H x common h).2.2.2]
  rw [hl]
  by_cases h0 : H.l.n = 0
  · have he : H.past = [] := List.length_eq_zero_iff.1 (hn.trans h0)
    have hrid : ridOf X H.l x = List.ofFn (X.fn (.hash (encode (label "rid" :: (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map x.bytes))))) := by
      unfold ridOf; rw [if_pos h0]
    refine ⟨?_, by rw [hrid]; simp⟩
    show (((midHere n x (commonL X H x common) (hereL X H x common h) named d wd).past).reverse.getD (1 - 1) {}).sid = _
    rw [hp, he]; rfl
  · have hrid : ridOf X H.l x = H.l.sid := by unfold ridOf; rw [if_neg h0]
    obtain ⟨h1, h2⟩ := hr (Nat.pos_of_ne_zero h0)
    rw [hrid]
    refine ⟨?_, h2⟩
    show (((midHere n x (commonL X H x common) (hereL X H x common h) named d wd).past).reverse.getD (1 - 1) {}).sid = _
    rw [hp, List.reverse_cons, List.getD_append _ _ _ _ (by simp only [List.length_reverse, hn]; omega)]
    exact h1
end Refine.Moulin
