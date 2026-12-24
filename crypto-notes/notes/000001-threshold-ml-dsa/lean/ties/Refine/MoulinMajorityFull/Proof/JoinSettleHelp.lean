import Refine.MoulinMajorityFull.Proof.JoinBase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem Secrets.of_eq {s : Safe G} {l l' : Link G} {H H' : Here G} (h : Secrets s l H) (h1 : l'.sent = l.sent)
    (h2 : l'.seeds = l.seeds) (h3 : l'.party = l.party) (h4 : l'.task = l.task) (h5 : l'.audited = l.audited) (h6 : l'.n = l.n)
    (h7 : l'.keys = l.keys) (h8 : l'.runs = l.runs) (g1 : H'.sent = H.sent) (g2 : H'.seeds = H.seeds) (g3 : H'.keys = H.keys)
    (g4 : H'.runs = H.runs) : Secrets s l' H' := by
  obtain ⟨hs, hse, hsi, hau, hk, hr⟩ := h
  exact ⟨by rw [h1, g1]; exact hs, by rw [h2, g2]; exact hse, by rw [h2]; exact hsi, by rw [h3, h4, h5, h2]; exact hau,
    by rw [h4, h3, h6, h7, g3]; exact hk, by rw [h6, h4, h3, h8, g4]; exact hr⟩

theorem received_same {l l' : Link G} (hS : Same l l') (x : Cut G) : l.received x = l'.received x := by
  funext b j; unfold Link.received; rw [hS.party, hS.last, hS.t]

theorem message_quiet (H : Here G) (B : Message G) (hs : ¬ H.Sends) : H.message B = pure [] := by
  have e : H.l.fields.filter (fun fd => decide (H.l.party ∈ fd.senders H.l.task)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro fd hfd hm
    exact hs ⟨fd, hfd, by simpa using hm⟩
  unfold Here.message
  rw [e]; rfl

theorem ok_disjoint (t : MoulinMajority.Task G) (h : t.Ok) : Disjoint t.parties t.receivers := by
  rcases t with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · simp [Task.receivers]
  · simp [Task.receivers]
  · obtain ⟨hsub, -, -, hne, -, -⟩ := h
    rw [Finset.disjoint_left]
    intro j hj hj'
    have h1 : G.committee j = key.committee := (Finset.mem_filter.1 (hsub hj)).2
    have h2 : G.committee j = ρ := (Finset.mem_filter.1 hj').2
    exact hne (h2.symm.trans h1)
end Refine.MoulinMajorityFull
