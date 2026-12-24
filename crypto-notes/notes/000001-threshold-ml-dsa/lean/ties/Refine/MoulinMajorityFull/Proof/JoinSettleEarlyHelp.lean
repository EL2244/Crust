import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.JoinSettleLateReply
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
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
    rw [first_fields_keygen l hn0 htr] at hfd
    exact Msg.tags_first l.task fd (List.mem_append_left _ hfd) ht

theorem hereL_keep (H : Here G) (x : Cut G) (common : Bytes) (h : Host) :
    (hereL X H x common h).echo = H.echo ∧ (hereL X H x common h).lists = H.lists ∧
      (hereL X H x common h).spread = H.spread ∧ (hereL X H x common h).bare = H.bare := by
  unfold hereL; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem hereL_keep' (H : Here G) (x : Cut G) (common : Bytes) (h : Host) :
    (hereL X H x common h).streams = H.streams ∧ (hereL X H x common h).received = H.received ∧
      (hereL X H x common h).dither = H.dither ∧ (hereL X H x common h).past = H.past := by
  unfold hereL; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Refine.MoulinMajorityFull
