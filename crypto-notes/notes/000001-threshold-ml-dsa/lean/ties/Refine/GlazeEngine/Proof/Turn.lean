import Refine.MoulinUnaided.Proof.HonestNet
/-! # A turn of an honest network, with what the coordinator hands out

These are turn and Runs.either of Refine.MoulinUnaided, which also name the reply. -/
noncomputable section
namespace Refine.GlazeEngine.Truly
open Common _root_.Moulin Classical Refine.MoulinUnaided.Wire Refine.MoulinUnaided.Wire.Run

/-- The reply L and the private bytes come from a round with these fields, whose products the coordinator decodes by out. -/
def Handed (ps : Parties) (fs : List Field) (out : List ℕ → List (List Fp)) (L : Landed) (own : ℕ → List Bytes) : Prop :=
  ∃ g : Gather, g.fields = fs ∧ g.parties = ps ∧ L = g.landed (out g.products) ∧
    own = fun j => g.fields.zipIdx.map fun (f, i) => g.own (out g.products) j i f
variable {O : Calls} {ps : Parties} {σ A B : Type} {S : ℕ → Session σ A B} {T : Session σ A B} {G : Except Abort (B × (ℕ → Except Abort (Step A))) → Prop}
  (fine : ps.Fine) (old : ps.new = 0) {fs data ch} {st : ℕ → σ} {c : Chan} {sc : σ} {nx : ℕ}
include fine old
theorem turn_handed (h : Core O ps fs data ch c nx) (hands : ∀ g : Gather, g.fields = fs → g.parties = ps → Hands g (T.handOut c sc g.products))
    {p : ℕ → Option (Party σ)} {ys} (hp : ∀ j ∈ ps.places .all, p j = some ⟨ch j, st j, ⟨fs, data j⟩⟩ ∧ ys j = (ch j).message O ⟨fs, data j⟩) :
    ∃ (L : Landed) (own : ℕ → List Bytes) (reply : ℕ → Bytes), Handed ps fs (T.handOut c sc) L own ∧ Read O ps fs data L own (fun j => (ch j).absorb O { L with own := own j }) (c.absorb O L) nx ∧
      (∀ j ∈ ps.places .all, (ch j).receive O ⟨fs, data j⟩ (reply j) = .ok ({ L with own := own j }, (ch j).absorb O { L with own := own j })) ∧
      (∀ k a, T.step (c.absorb O L) sc L = .error a → relayAll O S T (k + 1) p ys ⟨c, sc, some ⟨fs, ps, fun _ => none⟩, false⟩ = .error a) ∧
      ∀ k r c' s', T.step (c.absorb O L) sc L = .ok (r, c', s') →
        let on (r' : Round) (last : Bool) := match (ps.places .all).findSome? fun j => refusal (Party.round O (S j) (p j) (reply j)).1 with
          | some a => .error a
          | none => relayAll O S T k (fun j => (Party.round O (S j) (p j) (reply j)).2)
              (fun j => spoken (Party.round O (S j) (p j) (reply j)).1) ⟨c', s', some ⟨r'.fields, c'.parties, fun _ => none⟩, last⟩
        relayAll O S T (k + 1) p ys ⟨c, sc, some ⟨fs, ps, fun _ => none⟩, false⟩ = match r with
          | .round r' | .store _ r' => on r' false | .last r' => on r' true
          | .done => (fun b => (b, fun j => (Party.round O (S j) (p j) (reply j)).1)) <$> T.atCoordinator s' := by
  let F := ps.places (senders fs)
  let g : Gather := ⟨fs, ps, fun j => if j ∈ F then some (ys j) else none⟩
  have msg j (hj : j ∈ ps.places .all) := formed_message (O := O) (ch := ch j) (fs := fs) (data := data j)
    (by rw [(h.alike j hj).1, (h.alike j hj).2.1]; exact h.formed j hj)
  have sent : g.Sent O ch data := ⟨by simp [Gather.owing, g, F], fun i y e => by
    dsimp only [g] at e ⊢
    split_ifs at e with hi
    cases e
    have := msg i (in_all hi)
    rw [(h.alike i (in_all hi)).1, (h.alike i (in_all hi)).2.1] at this
    exact ⟨(hp i (in_all hi)).2, (hp i (in_all hi)).2 ▸ this.1, this.2⟩⟩
  let handed := T.handOut c sc g.products
  let own j := g.fields.zipIdx.map fun (f, i) => g.own handed j i f
  have notNew {j} (hj : j ∈ ps.places .all) : ¬ ps.IsNew j := by simpa [Parties.places, Parties.IsNew, old] using hj
  have heard j (hj : j ∈ ps.places .all) : (ch j).receive O ⟨fs, data j⟩ (g.reply handed O j) =
      .ok ({ g.landed handed with own := own j }, (ch j).absorb O { g.landed handed with own := own j }) := by
    obtain ⟨l, h1, -, h2, h3⟩ := takes O ch data g handed c.dg h.alike fine h.fine (hands g rfl rfl) sent j hj
    obtain ⟨a, b, n, r⟩ := landed_of h1 (by rw [(h.alike j hj).1, (h.alike j hj).2.1]; exact notNew hj)
    obtain rfl : l = { g.landed handed with own := own j } := by
      obtain ⟨f, q, com, o, rest⟩ := l
      dsimp only at a b n r h2 h3
      subst a r h2
      rw [b, (h.alike j hj).1]
      congr 1
      refine List.ext_getElem (by simp [n, Gather.landed, g]) fun i h1 h2 => ?_
      have := h3 i _ (List.getElem?_eq_getElem (n ▸ h1)) (.inl (notNew hj))
      rw [List.getD_eq_getElem _ _ h1] at this
      simp [this, Gather.landed]
    exact h1
  refine ⟨g.landed handed, own, g.reply handed O, ⟨g, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, fun j hj => ?_, ?_, ?_, ?_, fun j hj => ?_,
    fun i f hf c => common_of h.alike sent hf c, fun i f hf c k hk => entry_of h.alike sent hf c hk, fun i f n u hf r e src hu => sum_of h.alike sent hf r e src hu,
    fun j _ => by simp [own, g], fun i f x hf r size wrote j _ hj => ?_⟩, heard, ?_⟩
  · obtain ⟨a, b, d, e, k⟩ := h.alike j hj
    have keys (x : Chan) (l) : (x.absorb O l).key = x.key ∧ (x.absorb O l).parties = x.parties ∧ (x.absorb O l).place = x.place ∧
        (x.absorb O l).party = x.party := by unfold Chan.absorb; split <;> simp
    refine ⟨(keys ..).2.1.trans a, (keys ..).2.2.1.trans b, (keys ..).2.2.2.trans d, ?_, fun i hi => by simp only [(keys ..).1]; exact k i hi⟩
    unfold Chan.absorb
    rw [(h.same j hj).1]
    split <;> simp only [e] <;> rfl
  · rw [← h.par]; unfold Chan.absorb; split <;> rfl
  · have := h.np; unfold Chan.absorb; split <;> exact this
  · unfold Chan.absorb; split <;> simp [*]
  · obtain ⟨a, b, d⟩ := h.same j hj
    unfold Chan.absorb
    rw [a]
    split
    · exact ⟨rfl, rfl, d⟩
    · rename_i e; exact ⟨a.trans e, b e, d⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    rw [List.getD_eq_getElem _ _ (by simpa [own, g] using hi)]
    simp only [own, List.getElem_map, List.getElem_zipIdx, zero_add]
    exact routed O ch data g handed c.dg i _ x h.alike sent hf r size wrote j hj
  · have fold := take_all (σ := σ) (ps := ps) (ch := c) (st := sc) (last := false) (fs := fs) (ys := ys) F (fun _ => none)
      (by simp only [F]; cases senders fs <;> simp [Parties.places, List.nodup_range, List.nodup_range']) fun j hj => ⟨hj, rfl, (sent.2 j _ (if_pos hj)).2.1⟩
    refine ⟨fun k a e => ?_, fun k r c' s' e => ?_⟩ <;>
      rw [relayAll, show (⟨c, sc, some ⟨fs, ps, fun _ => none⟩, false⟩ : Coordinator σ).owing = F by simp [Coordinator.owing, Gather.owing, F], fold] <;>
      simp only [bind, Except.bind, Coordinator.close,
        show (⟨fs, ps, fun j => if j ∈ F then some (ys j) else none⟩ : Gather).owing = [] from sent.1, ne_eq, not_true, if_false, h.par] <;>
      rw [show T.step (c.absorb O (Gather.landed _ _)) sc (Gather.landed _ _) = _ from e]
    cases r <;> dsimp only
    exacts [rfl, rfl, rfl, by cases T.atCoordinator s' <;> rfl]
theorem step_handed (hands : ∀ g : Gather, g.fields = fs → g.parties = ps → Hands g (T.handOut c sc g.products))
    (go : ∀ L own ch₁ c₁, Handed ps fs (T.handOut c sc) L own → Read O ps fs data L own ch₁ c₁ nx → (c.task = none → c₁.sid = c.sid) →
      Fork O ps S T G (fun j => (S j).step (ch₁ j) (st j) { L with own := own j }) (T.step c₁ sc L)) :
    Runs O ps S T G fs data ch st c sc nx := fun h p ys hp => by
  obtain ⟨L, own, reply, given, read, heard, halt, step⟩ := turn_handed (S := S) fine old h hands hp
  rcases go L own _ _ given read fun e => by simp only [Chan.absorb, e] with
    ⟨fs', data', ch', st', c', sc', dc, nx', hs, hc, core, on⟩ | ⟨a, e, ok⟩ | ⟨⟨r, c', s', hc⟩, ⟨j, hj, a, e⟩, each⟩
  · have said j (hj : j ∈ ps.places .all) : refusal (Party.round O (S j) (p j) (reply j)).1 = none ∧
        (Party.round O (S j) (p j) (reply j)).2 = some ⟨(ch' j).sent, st' j, ⟨fs', data' j⟩⟩ ∧
        spoken (Party.round O (S j) (p j) (reply j)).1 = (ch' j).sent.message O ⟨fs', data' j⟩ := by
      have here : (ch' j).place ∈ (ch' j).parties.places (senders fs') := by
        obtain ⟨a, b, -⟩ := core.alike j hj
        rw [show (ch' j).parties = ps from a, show (ch' j).place = j from b]
        cases e : senders fs'
        · simpa [Parties.places, old] using hj
        · exact absurd e core.sends
        · exact hj
      rcases hs j hj with e | ⟨y, e⟩ <;> simp only [(hp j hj).1, Party.round, heard j hj, bind, Except.bind, e, if_pos here] <;>
        exact ⟨rfl, trivial, rfl⟩
    obtain ⟨n, hn⟩ := on core _ _ fun j hj => (said j hj).2
    refine ⟨n + 1, ?_⟩
    rcases hc with e | ⟨y, e⟩ <;> rw [step n _ _ _ e] <;> dsimp only <;>
      rw [List.findSome?_eq_none_iff.2 fun j hj => (said j hj).1, core.par] <;> exact hn
  · exact ⟨1, halt 0 a e ▸ ok⟩
  · refine ⟨1, ?_⟩
    obtain ⟨b, eb⟩ : ∃ b, (ps.places .all).findSome? (fun j => refusal (Party.round O (S j) (p j) (reply j)).1) = some b :=
      Option.ne_none_iff_exists'.1 fun z => by
        have := List.findSome?_eq_none_iff.1 z j hj
        simp only [(hp j hj).1, Party.round, heard j hj, bind, Except.bind, e, refusal] at this
        cases this
    obtain ⟨i, hi, ei⟩ := List.exists_of_findSome?_eq_some eb
    have : G (.error b) := by
      rcases each i hi with ⟨a, e, ok⟩ | ⟨r, u, v, e⟩ <;> simp only [(hp i hi).1, Party.round, heard i hi, bind, Except.bind, e, refusal] at ei <;> cases ei
      exact ok
    rcases hc with e | ⟨y, e⟩ <;> rw [step 0 _ _ _ e] <;> dsimp only <;> rw [eb] <;> exact this
end Refine.GlazeEngine.Truly
