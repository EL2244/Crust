import Refine.MoulinBlock.Statement.Honest
import Refine.MoulinBlock.Proof.Task
import Refine.MoulinUnaided.Proof.Rounds
/-! # The two starts begin an honest block -/
noncomputable section
namespace Refine.MoulinBlock.Honest
open Common _root_.Moulin Classical
open Refine.MoulinUnaided.Wire hiding signing outcome outcomes Finishes Possible Begin
variable [Grade]

omit [Grade] in
theorem bind_ok {α β : Type} {x : Except Abort α} {f : α → Except Abort β} {b} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
theorem starts : Starts := by
  intro ε ω O ready com g S id sh fresh p ys c y hc valid formed hp
  obtain ⟨_, ad, e⟩ := bind_ok hc
  replace ad : Admits O ⟨2, 238, g.committee, S, g.title, []⟩ com g := by
    unfold check at ad; split_ifs at ad with h; exact h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  have q : com.Quorum S := ad.2.2.2.2.1
  have few := quorum_few valid q
  have fj : Job.Formed ⟨2, 238, g.committee, S, g.title, []⟩ := ⟨by norm_num, formed.1, by show S.length < 256; omega, q.2.1,
    fun i hi => by have := (q.2.2 i hi).2; have := valid.2.2.2.1; omega, .inr ⟨formed.2.1, .inl ⟨rfl, rfl⟩⟩⟩
  have nd : S.Nodup := (List.isChain_iff_pairwise.1 q.2.1).imp ne_of_lt
  have each (j) (hj : j < S.length) : ∃ n : Bytes, n.length = 64 ∧ ys j = n ∧ p j =
      ⟨(Job.channel ⟨2, 238, g.committee, S, g.title, []⟩ 0 j ((sh j).keyFor S) true g.seed).sent,
        .new O ⟨2, 238, g.committee, S, g.title, []⟩ com g (sh j).sh (sh j).sq ⟨(id j).hk, fresh j, fun _ => none⟩,
        ⟨nonces .signers, [n]⟩⟩ := by
    obtain ⟨e₁, e₂, e₃, -, h⟩ := hp j hj
    obtain ⟨k, hk, h⟩ := bind_ok h
    obtain rfl : k = ⟨2, 238, g.committee, S, g.title, []⟩ := by
      by_cases long : 512 < (encode (parts ⟨2, 238, g.committee, S, g.title, []⟩)).length
      · rw [admit, if_pos long] at hk; cases hk
      · exact (Except.ok.inj ((admit_eq fj rfl rfl (not_lt.1 long)).symm.trans hk)).symm
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨i, hi, h⟩ := bind_ok h
    obtain rfl : i = j := by
      rw [e₃, List.getD_eq_getElem _ _ hj, Job.place, if_pos (List.getElem_mem _), nd.idxOf_getElem] at hi
      exact (Except.ok.inj hi).symm
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨n, hn, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨n, (Except.ok.inj hn) ▸ List.length_ofFn, ?_, by rw [← h₁, e₁, e₂]⟩
    rw [← h₂]
    simp [Chan.message, nonces, plain, Job.channel, Parties.places, hj]
  have mem {j} (h : j ∈ Parties.places ⟨decide (2 = 3), S, 0⟩ .all) : j < S.length := by simpa [Parties.places] using h
  refine ⟨rfl, rfl, fun j hj => ?_, ⟨⟨few, Nat.zero_le _, fun _ => rfl⟩, rfl, fun j hj => ?_, rfl, nofun, nofun, fun j hj => ?_⟩,
    rfl, fun j hj => ?_⟩
  · obtain ⟨n, -, e, e'⟩ := each j hj; rw [e, e']
  · obtain ⟨n, -, -, e⟩ := each j (mem hj)
    refine ⟨by simp only [e]; rfl, by simp only [e]; rfl, by simp only [e]; rfl, by simp only [e]; rfl, fun k hk => ?_⟩
    obtain ⟨_, -, -, e'⟩ := each k (mem hk)
    simp only [e, e']
    exact (hp j (mem hj)).2.2.2.1 k (mem hk)
  · obtain ⟨n, l, e, e'⟩ := each j (mem hj)
    simp only [e, e']
    exact ⟨rfl, rfl, nofun, l⟩
  · obtain ⟨n, -, -, e⟩ := each j (List.mem_range.1 hj)
    simp only [e]
    exact ⟨rfl, rfl, rfl⟩
end Refine.MoulinBlock.Honest
