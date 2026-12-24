import ExactSeeds.Robust.Proof.Join.EngineBelow
/-! # What holds between two calls of the preparation -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotBatch.Joined.Proof.Backs (Akin Near)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat}

/-- The offer in the ideal game for the offer `y` on the record `B`. -/
def offerOf (names : List (J A).E.Name) (t : G.Streams) (B : (J A).E.Record) (y : (J A).Offer (h A)) : G.Offer (rule J h) :=
  ⟨names.idxOf B.x, ⟨A, y.z, (J A).π.reading.req B.req.prog⟩, y.named, fun i => t.mask ((J A).digest y.rid, i),
    fun i => t.blind (((J A).digest y.rid, i.1), i.2)⟩
/-- The ideal game holds under the number `b` the wires `held`. -/
def Matches (B : (J A).E.Record) (b : ℕ) (r : BatchReq Γ.N) (held : Held ((J A).ρ (h A))) (v : Held (rule J h)) : Prop :=
  (∀ j, v.kept (b, j) = held.kept (0, j) ∧ v.fresh (b, j) = held.fresh (0, j) ∧ v.gate (b, j) = held.gate (0, j) ∧
    v.slot (b, j) = held.slot (0, j) ∧ v.parts (b, j) = r.attempts.getD j default ∧
    (j < r.attempts.length → modq (v.nonce (b, j)) = modq (held.nonce (0, j)))) ∧
  ∃ m ζ ω, v.spoils b = some (m, ζ, ⟨A, ω⟩) ∧ held.spoils 0 = some (residues ((J A).π.reading.req B.req.prog) m, ζ, ω) ∧
    B.car = carsOf B m.nonces
/-- Carried parts come from other batches that went on. -/
def Earlier (B : (J A).E.Record) (b : ℕ) (r : BatchReq Γ.N) (batches : List (Protocol.Batch Γ.N)) : Prop :=
  ∀ (a : ℕ) p q, ((J A).π.reading.req B.req.prog).attempts[a]? = some p → r.attempts[a]? = some q →
    ∀ y ∈ [(p.1, q.1), (p.2, q.2)], y.1.1 ≠ 0 → y.2.1 ≠ b ∧ ∃ T' ∈ batches[y.2.1]?, T'.going = true

/-- The desk `d` with true values, beside the desk `d'` over the ideal game `x`, within a call that began at the clerk `k`. The masks under
offers agree unless `bad` holds. -/
structure Core (bad : Prop) (cap : ℕ) (k : Clerk J h A)
    (ends : (J A).Table → ℕ → (J A).E.Dg → (J A).E.Str → (J A).Offer (h A) → Prop) (d d' : (J A).Desk (h A)) (x : Ideal J h) :
    Prop where
  same : d'.table = d.table ∧ d'.offers = d.offers ∧ d'.went = d.went ∧ hollow d'.state.1 = hollow d.state.1
  held : ∀ rid, (d'.state.2 rid).map (·.2) = (d.state.2 rid).map (·.2) ∧ ∀ B ∈ d.state.1.records rid, B.spoiled →
    (d'.state.2 rid).map (·.1.spoils 0) = (d.state.2 rid).map (·.1.spoils 0)
  names : k.names.Nodup ∧ x.2.1.batches.length = k.names.length ∧ x.1.reqs = x.2.1.batches.map (·.req) ∧
    ∀ rid B, d.state.1.records rid = some B → B.x ∈ k.names
  request : ∀ (b : ℕ) y, k.names[b]? = some y → ∃ T ∈ x.2.1.batches[b]?, (J A).request y b (numberOf k.names d) = some T.req
  stage : ∀ (b : ℕ) (T : Protocol.Batch Γ.N), x.2.1.batches[b]? = some T → (x.1.passed b ↔ T.passed = true) ∧
    (T.spoiled = true ∨ T.passed = true → T.going = true) ∧ (T.going = true → ∃ rid, numberOf k.names d rid = some b) ∧
    ∀ rid B, d.state.1.records rid = some B → k.names.idxOf B.x = b → (T.going = true ↔ d.state.2 rid ≠ none) ∧
      (T.spoiled = true ↔ B.spoiled) ∧ (T.passed = true → B.first ≠ none) ∧ x.1.digest b = (d.went rid).map (J A).digest
  blank : ∀ b : ℕ, (∀ T ∈ x.2.1.batches[b]?, T.going = false) → ¬ x.1.passed b ∧ x.1.digest b = none
  count : x.2.1.count = ((x.2.1.batches.filter (·.going)).map (·.req.attempts.length)).sum
  known : (x.1.known = none ↔ k.known = none) ∧
    (k.known ≠ none → x.1.streams.word = k.streams.word ∧ x.1.streams.tally = k.streams.tally) ∧
    ∀ g, x.1.shown ((J A).digest g) → d.offers g ≠ none
  offers : ∀ g, match d.offers g with
    | none => x.1.offers ((J A).digest g) = none
    | some y => ∃ B ∈ d.state.1.records y.rid, x.1.offers ((J A).digest g) = some (offerOf k.names k.streams B y) ∧
      (bad ∨ ∀ i, x.1.streams.mask ((J A).digest g, i) = k.streams.mask ((J A).digest y.rid, i) ∧
        ∀ n, x.1.streams.blind (((J A).digest g, i), n) = k.streams.blind (((J A).digest y.rid, i), n))
  carried : ∀ rid B (T : Protocol.Batch Γ.N), d.state.1.records rid = some B → x.2.1.batches[k.names.idxOf B.x]? = some T →
    B.car = carsOf B (Batch.heldParts x.2.1.values T.req) ∧ Earlier B (k.names.idxOf B.x) T.req x.2.1.batches
  values : ∀ rid B (T : Protocol.Batch Γ.N) held gives, d.state.1.records rid = some B →
    x.2.1.batches[k.names.idxOf B.x]? = some T → d.state.2 rid = some (held, gives) →
    Matches B (k.names.idxOf B.x) T.req held x.2.1.values
  fixed : ∀ rid, (k.inner.desk.state.1.records rid).map (fun B => (B.x, B.req)) = (d.state.1.records rid).map fun B => (B.x, B.req)
  ends : ∀ T r g e y, ends T r g e y → d.state.1.records y.rid ≠ none
  record : ∀ rid B, d.state.1.records rid = some B → k.known ≠ none ∧ (J A).X.parse B.x = some B.req ∧
    ∀ rid' B', d.state.1.records rid' = some B' → B'.x = B.x → rid' = rid
  going : ∀ rid, d.state.2 rid ≠ none → ∃ B ∈ d.state.1.records rid, B.Joined
  joined : ∀ rid B (T : Protocol.Batch Γ.N), d.state.1.records rid = some B → B.Joined →
    x.2.1.batches[k.names.idxOf B.x]? = some T →
    2 * Γ.f + 1 ≤ #T.req.prep ∧ ∀ j ∈ T.req.prep, j ∉ G.corrupt → (x.2.1.party j).joined (k.names.idxOf B.x) ≠ none
  cap : ∀ F : Finset ℕ, (∀ b ∈ F, ∃ rid B, d.state.1.records rid = some B ∧ B.Joined ∧ k.names.idxOf B.x = b) →
    ∑ b ∈ F, (x.2.1.batches[b]?.elim 0 (·.req.attempts.length)) ≤ cap

theorem near_number {P} {d d₁ : (J A).Desk (h A)} (n : Near P d.state.1 d₁.state.1) (names : List (J A).E.Name) :
    numberOf names d₁ = numberOf names d := funext fun rid => n.map (fun y => names.idxOf y.1) rid
theorem carsOf_akin {B B₁ : (J A).E.Record} (a : Akin B B₁) : carsOf B₁ = carsOf B := by
  funext y s c; cases s <;> simp only [carsOf, a.2.1]
theorem Matches.akin {B B₁ : (J A).E.Record} {b r held} {v : Held (rule J h)} (a : Akin B B₁) (m : Matches B b r held v) :
    Matches B₁ b r held v := by
  unfold Matches at *; rwa [carsOf_akin a, a.2.1, a.2.2.2]

variable {bad : Prop} {cap : ℕ} {k : Clerk J h A} {ends : (J A).Table → ℕ → (J A).E.Dg → (J A).E.Str → (J A).Offer (h A) → Prop}
  {d d' d₁ d₁' : (J A).Desk (h A)} {x : Ideal J h}
/-- A step that leaves values, offers and the ideal game as they are. -/
theorem Core.near (c : Core bad cap k ends d d' x)
    (n : Near (fun _ B B₁ => (B₁.spoiled ↔ B.spoiled) ∧ (B.first ≠ none → B₁.first ≠ none)) d.state.1 d₁.state.1)
    (e : d₁.state.2 = d.state.2 ∧ d₁.offers = d.offers ∧ d₁.went = d.went)
    (e' : d₁'.state.2 = d'.state.2 ∧ d₁'.offers = d'.offers ∧ d₁'.went = d'.went) (ht : d₁'.table = d₁.table)
    (hh : hollow d₁'.state.1 = hollow d₁.state.1) : Core bad cap k ends d₁ d₁' x where
  same := ⟨ht, by rw [e.2.1, e'.2.1, c.same.2.1], by rw [e.2.2, e'.2.2, c.same.2.2.1], hh⟩
  held rid := by
    rw [e.1, e'.1]
    refine ⟨(c.held rid).1, fun B₁ hB sp => ?_⟩
    obtain ⟨B, hB, -, p⟩ := n.back rid B₁ hB
    exact (c.held rid).2 B hB (p.1.1 sp)
  names := ⟨c.names.1, c.names.2.1, c.names.2.2.1, fun rid B₁ hB => by
    obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB; exact a.1 ▸ c.names.2.2.2 rid B hB⟩
  request := by rw [near_number n]; exact c.request
  stage b T hT := by
    obtain ⟨s1, s2, s3, s4⟩ := c.stage b T hT
    refine ⟨s1, s2, by rwa [near_number n], fun rid B₁ hB hb => ?_⟩
    obtain ⟨B, hB, a, p⟩ := n.back rid B₁ hB
    obtain ⟨t1, t2, t3, t4⟩ := s4 rid B hB (a.1 ▸ hb)
    exact ⟨by rwa [e.1], t2.trans p.1.symm, fun q => p.2 (t3 q), by rwa [e.2.2]⟩
  blank := c.blank
  count := c.count
  known := ⟨c.known.1, c.known.2.1, by rw [e.2.1]; exact c.known.2.2⟩
  offers g := by
    have := c.offers g
    rw [e.2.1]
    split <;> rename_i q <;> rw [q] at this
    · exact this
    · obtain ⟨B, hB, o⟩ := this
      obtain ⟨B₁, hB₁, a, -⟩ := n.forth _ B hB
      exact ⟨B₁, hB₁, by unfold offerOf at *; rwa [a.1, a.2.1]⟩
  carried rid B₁ T hB hT := by
    obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB
    have := c.carried rid B T hB (a.1 ▸ hT)
    unfold Earlier at *; rwa [carsOf_akin a, a.1, a.2.1, a.2.2.2]
  values rid B₁ T held gives hB hT hv := by
    obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB
    exact a.1 ▸ (c.values rid B T held gives hB (a.1 ▸ hT) (e.1 ▸ hv)).akin a
  fixed rid := (c.fixed rid).trans (n.map id rid).symm
  ends T r g s y hy q := by
    obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 (c.ends T r g s y hy)
    obtain ⟨B₁, hB₁, -⟩ := n.forth _ B hB
    rw [q] at hB₁; cases hB₁
  record rid B₁ hB := by
    obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB
    obtain ⟨r1, r2, r3⟩ := c.record rid B hB
    refine ⟨r1, by rwa [a.1, a.2.1], fun rid' B₂ hB₂ q => ?_⟩
    obtain ⟨B', hB', a', -⟩ := n.back rid' B₂ hB₂
    exact r3 rid' B' hB' (by rw [← a'.1, q, a.1])
  going rid hv := by
    obtain ⟨B, hB, j⟩ := c.going rid (e.1 ▸ hv)
    obtain ⟨B₁, hB₁, a, -⟩ := n.forth _ B hB
    exact ⟨B₁, hB₁, a.joined.2 j⟩
  joined rid B₁ T hB j hT := by
    obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB
    exact a.1 ▸ c.joined rid B T hB (a.joined.1 j) (a.1 ▸ hT)
  cap F hF := c.cap F fun b hb => by
    obtain ⟨rid, B₁, hB, j, q⟩ := hF b hb
    obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB
    exact ⟨rid, B, hB, a.joined.1 j, a.1 ▸ q⟩

theorem Core.mono {bad' : Prop} (c : Core bad cap k ends d d' x) (i : bad → bad') : Core bad' cap k ends d d' x :=
  { c with
    offers := fun g => by
      have := c.offers g
      split <;> rename_i u <;> rw [u] at this
      · exact this
      · obtain ⟨B, hB, o, m⟩ := this
        exact ⟨B, hB, o, m.imp_left i⟩ }
/-- A new offer. Its masks stand unless an earlier offer has shown the digest. -/
theorem Core.offer (c : Core bad cap k ends d d' x) {y : (J A).Offer (h A)} {B : (J A).E.Record}
    (hB : d.state.1.records y.rid = some B) (g : (J A).E.Dg) (hg : d.offers g ≠ none → bad) :
    Core bad cap k ends { d with offers := update d.offers g (some y) } { d' with offers := update d'.offers g (some y) }
      (x.1.offer ((J A).digest g) (offerOf k.names k.streams B y), x.2) :=
  { c with
    same := ⟨c.same.1, by rw [c.same.2.1], c.same.2.2⟩
    known := ⟨by simp [Engine.Mem.offer, (c.record _ B hB).1], fun ht => by
      simpa [Engine.Mem.offer, Engine.Mem.streams] using c.known.2.1 ht, fun g' s => by
      by_cases q : g' = g
      · subst q; simp
      · have q' : (J A).digest g' ≠ (J A).digest g := (J A).digest.injective.ne q
        simp only [Engine.Mem.offer, update_of_ne q'] at s
        simpa only [update_of_ne q] using c.known.2.2 g' s⟩
    offers := fun g' => by
      by_cases q : g' = g
      · subst q
        simp only [update_self]
        refine ⟨B, hB, by simp [Engine.Mem.offer], ?_⟩
        by_cases s : x.1.shown ((J A).digest g')
        · exact .inl (hg (c.known.2.2 g' s))
        · exact .inr fun i => by simp [Engine.Mem.offer, Engine.Mem.streams, offerOf, s]
      · have q' : (J A).digest g' ≠ (J A).digest g := (J A).digest.injective.ne q
        have := c.offers g'
        simp only [update_of_ne q]
        split <;> rename_i u <;> rw [u] at this
        · simpa [Engine.Mem.offer, update_of_ne q'] using this
        · obtain ⟨B', hB', o, m⟩ := this
          exact ⟨B', hB', by simpa [Engine.Mem.offer, update_of_ne q'] using o, m.imp_right fun m i => by
            simpa [Engine.Mem.offer, Engine.Mem.streams, q'] using m i⟩ }
end ExactSeeds.Robust.Join.Proof.Backs
