import Refine.ChainRelay.Proof.SourcedRun
/-! Where deliveries, replays and announcements come from. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf}

theorem sourced (_ : C.Fits) {events : List Event} (_ : ∀ e ∈ events, e.Small) : Sourced C events (run C events).2 :=
  ⟨fun _ _ h => Src.good _ h, fun _ _ h => Src.good _ h⟩
theorem announces (_ : C.Fits) {events : List Event} (_ : ∀ e ∈ events, e.Small) :
    Announces C events (run C events).2 := fun _ h => Src.good _ h
theorem given {events : List Event} {out : List Action} {runs : List (Conf × List Event × List Action)} (f : C.Fits)
    (h : Sourced C events out) (h' : ∀ x ∈ runs, Alike C x.1 ∧ Announces x.1 x.2.1 x.2.2) (p : ℕ) :
    Given C events out p runs := by
  intro link m hm
  rcases h.1 p m hm with h0 | h0 | ⟨i, o, parts, hr⟩
  · exact .inl h0
  · exact .inr (.inl h0)
  refine .inr (.inr ?_)
  obtain ⟨-, -, ⟨e, he, hb0⟩, hs, hd, ha⟩ := id hr
  obtain ⟨t, b, rfl, hb⟩ : ∃ t b, e = .receive t p b ∧
      Message.decode b C.size C.payload = some (.announce o.subject o.frame o.digest) := by
    cases e <;> simp only [Event.brings, reduceCtorEq] at hb0
    split at hb0
    · subst p; exact ⟨_, _, rfl, hb0⟩
    · cases hb0
  obtain ⟨⟨D, events', out'⟩, hz, hb'⟩ := link t b (List.mem_of_mem_take he) (decode_fields hb).2.2.1
  obtain ⟨a, h'⟩ := h' _ hz
  obtain ⟨t', m', k, hk, rfl⟩ := h' b hb'
  dsimp only at a hk hb
  obtain ⟨hm', x, hx, hc⟩ := id hk
  obtain ⟨frame, sh, h1, h2, h3, h4⟩ := Src.cut_rebuilds hc
  obtain ⟨a1, a2, a3, a4⟩ := a
  have hl : k.digest.length = C.size := by rw [h3, ← a2]; exact f.hash _
  have hpd : D.partDigest = C.partDigest := by funext y; simp only [Conf.partDigest, a2]
  have e := decode_announce (frame := frame) (a4 ▸ hx : readSubject m' C.payload = some x) hl
  rw [← h2, hb] at e
  simp only [Option.some.injEq, Message.announce.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  rw [← e1, ← e2] at h3 h4
  rw [← e2, ← a1, hs] at h1
  cases h1
  by_cases hp : parts = pieces k.parts k.digests.length k.part
  · refine .inl ⟨_, hz, t', ?_⟩
    have : assemble D o.subject o.frame o.shape parts = some m := by simpa only [assemble, a1] using ha
    rw [hp, h4] at this
    cases this
    exact hm'
  · obtain ⟨u, hu, v, hv, r⟩ := Src.collide f hp (hd.trans (by rw [e3, h3, ← a2, hpd]))
    exact .inr ⟨i, o, parts, _, hz, t', m', k, hr, hk, u, hu, v, hv, (encode_decode hb).symm, r⟩

end Refine.ChainRelay.Spec
