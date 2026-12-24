import ExactSeeds.SlotBatch.Proof.Joined.EngineBelow
/-! # What holds between two calls of the preparation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotRuns (Engine)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat}

/-- The offer in the ideal game for the offer `y` on the record `B`. -/
def offerOf (names : List (J A).E.Name) (t : G.Streams) (B : (J A).E.Record) (y : (J A).Offer (h A)) : G.Offer (rule J h) :=
  ⟨names.idxOf B.x, ⟨A, y.z, (J A).π.reading.req B.req.prog⟩, y.named, fun i => t.mask ((J A).digest y.rid, i),
    fun i => t.blind ((J A).digest y.rid, i)⟩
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

/-- The desk `d` with true values, beside the desk `d'` over the ideal game `x`, within a call that began at the clerk `k`. -/
structure Core (C : Finset G.H) (cap : ℕ) (k : Clerk J h A)
    (ends : (J A).Table → ℕ → (J A).E.Dg → (J A).E.Str → (J A).Offer (h A) → Prop) (d d' : (J A).Desk (h A)) (x : Ideal J h) :
    Prop where
  same : d'.table = d.table ∧ d'.offers = d.offers ∧ d'.went = d.went ∧ hollow d'.state.1 = hollow d.state.1
  held : ∀ rid, (d'.state.2 rid).map (·.2) = (d.state.2 rid).map (·.2) ∧ ∀ B ∈ d.state.1.records rid, B.spoiled →
    (d'.state.2 rid).map (·.1.spoils 0) = (d.state.2 rid).map (·.1.spoils 0)
  names : k.names.Nodup ∧ x.2.batches.length = k.names.length ∧ x.1.reqs = x.2.batches.map (·.req) ∧
    ∀ rid B, d.state.1.records rid = some B → B.x ∈ k.names
  request : ∀ (b : ℕ) y, k.names[b]? = some y → ∃ T ∈ x.2.batches[b]?, (J A).request y b (numberOf k.names d) = some T.req
  stage : ∀ (b : ℕ) (T : Protocol.Batch Γ.N), x.2.batches[b]? = some T → (x.1.passed b ↔ T.passed = true) ∧
    (T.spoiled = true ∨ T.passed = true → T.going = true) ∧ (T.going = true → ∃ rid, numberOf k.names d rid = some b) ∧
    ∀ rid B, d.state.1.records rid = some B → k.names.idxOf B.x = b → (T.going = true ↔ d.state.2 rid ≠ none) ∧
      (T.spoiled = true ↔ B.spoiled) ∧ (T.passed = true → B.first ≠ none) ∧ x.1.digest b = (d.went rid).map (J A).digest
  blank : ∀ b : ℕ, (∀ T ∈ x.2.batches[b]?, T.going = false) → ¬ x.1.passed b ∧ x.1.digest b = none
  count : x.2.count = ((x.2.batches.filter (·.going)).map (·.req.attempts.length)).sum
  known : (x.1.known = none ↔ k.known = none) ∧ ∀ t ∈ k.known,
    x.1.streams.pad = t.pad ∧ x.1.streams.verdict = t.verdict ∧ x.1.streams.mac = t.mac ∧ x.1.streams.cover = t.cover
  offers : ∀ g, match d.offers g with
    | none => x.1.offers ((J A).digest g) = none
    | some y => ∃ t ∈ k.known, ∃ B ∈ d.state.1.records y.rid, x.1.offers ((J A).digest g) = some (offerOf k.names t B y) ∧
      ∀ i, x.1.streams.mask ((J A).digest g, i) = t.mask ((J A).digest y.rid, i) ∧
        x.1.streams.blind ((J A).digest g, i) = t.blind ((J A).digest y.rid, i)
  carried : ∀ rid B (T : Protocol.Batch Γ.N), d.state.1.records rid = some B → x.2.batches[k.names.idxOf B.x]? = some T →
    B.car = carsOf B (Batch.heldParts x.2.values T.req) ∧ Earlier B (k.names.idxOf B.x) T.req x.2.batches
  values : ∀ rid B (T : Protocol.Batch Γ.N) held gives, d.state.1.records rid = some B →
    x.2.batches[k.names.idxOf B.x]? = some T → d.state.2 rid = some (held, gives) →
    Matches B (k.names.idxOf B.x) T.req held x.2.values
  fixed : ∀ rid, (k.inner.desk.state.1.records rid).map (fun B => (B.x, B.req)) = (d.state.1.records rid).map fun B => (B.x, B.req)
  ends : ∀ T r g e y, ends T r g e y → d.state.1.records y.rid ≠ none
  record : ∀ rid B, d.state.1.records rid = some B → k.known ≠ none ∧ (J A).X.parse B.x = some B.req ∧
    ∀ rid' B', d.state.1.records rid' = some B' → B'.x = B.x → rid' = rid
  going : ∀ rid, d.state.2 rid ≠ none → ∃ B ∈ d.state.1.records rid, B.Joined
  joined : ∀ rid B (T : Protocol.Batch Γ.N), d.state.1.records rid = some B → B.Joined →
    x.2.batches[k.names.idxOf B.x]? = some T →
    #T.req.prep = Γ.M ∧ ∀ j ∈ T.req.prep, j ∉ C → (x.2.party j).joined (k.names.idxOf B.x) ≠ none
  cap : ∀ F : Finset ℕ, (∀ b ∈ F, ∃ rid B, d.state.1.records rid = some B ∧ B.Joined ∧ k.names.idxOf B.x = b) →
    ∑ b ∈ F, (x.2.batches[b]?.elim 0 (·.req.attempts.length)) ≤ cap

/-- Two records of one name with one request, one list of parties that joined, and one list of carried values. -/
def Akin {G : SeedEngine.Setting} (B B₁ : G.Record) : Prop := B₁.x = B.x ∧ B₁.req = B.req ∧ B₁.priv = B.priv ∧ B₁.car = B.car
theorem Akin.joined {G : SeedEngine.Setting} {B B₁ : G.Record} (a : Akin B B₁) : B₁.Joined ↔ B.Joined := by
  unfold SeedEngine.Setting.Record.Joined; rw [a.2.1, a.2.2.1]
/-- Each record of `s₁` comes from a record of `s` under `P`, and each record of `s` stays. -/
structure Near {G : SeedEngine.Setting} (P : G.Dg → G.Record → G.Record → Prop) (s s₁ : G.Func) : Prop where
  back : ∀ rid B₁, s₁.records rid = some B₁ → ∃ B, s.records rid = some B ∧ Akin B B₁ ∧ P rid B B₁
  forth : ∀ rid B, s.records rid = some B → ∃ B₁, s₁.records rid = some B₁ ∧ Akin B B₁ ∧ P rid B B₁
theorem Near.of_eq {G : SeedEngine.Setting} {P : G.Dg → G.Record → G.Record → Prop} {s s₁ : G.Func} (e : s₁.records = s.records)
    (hP : ∀ rid B, P rid B B) : Near P s s₁ :=
  ⟨fun _ B hB => ⟨B, e ▸ hB, ⟨rfl, rfl, rfl, rfl⟩, hP _ _⟩, fun _ B hB => ⟨B, e ▸ hB, ⟨rfl, rfl, rfl, rfl⟩, hP _ _⟩⟩
theorem Near.of_note {G : SeedEngine.Setting} {P : G.Dg → G.Record → G.Record → Prop} {s s₁ : G.Func} {rid : G.Dg} {B B₁ : G.Record}
    (hB : s.records rid = some B) (e : s₁.records = update s.records rid (some B₁)) (a : Akin B B₁) (p : P rid B B₁)
    (hP : ∀ rid' B, rid' ≠ rid → P rid' B B) : Near P s s₁ := by
  constructor <;> intro rid' B' hB' <;> by_cases q : rid' = rid
  · subst q; rw [e, update_self] at hB'; cases hB'; exact ⟨B, hB, a, p⟩
  · rw [e, update_of_ne q] at hB'; exact ⟨B', hB', ⟨rfl, rfl, rfl, rfl⟩, hP _ _ q⟩
  · subst q; rw [hB] at hB'; cases hB'; exact ⟨B₁, by rw [e, update_self], a, p⟩
  · exact ⟨B', by rw [e, update_of_ne q, hB'], ⟨rfl, rfl, rfl, rfl⟩, hP _ _ q⟩
theorem Near.map {G : SeedEngine.Setting} {P : G.Dg → G.Record → G.Record → Prop} {s s₁ : G.Func} (n : Near P s s₁) {β : Type}
    (f : G.Name × G.Request → β) (rid : G.Dg) :
    (s₁.records rid).map (fun B => f (B.x, B.req)) = (s.records rid).map fun B => f (B.x, B.req) := by
  cases e : s.records rid with
  | none =>
    cases e₁ : s₁.records rid with
    | none => rfl
    | some B₁ => obtain ⟨B, hB, -⟩ := n.back rid B₁ e₁; rw [e] at hB; cases hB
  | some B => obtain ⟨B₁, hB, a, -⟩ := n.forth rid B e; rw [hB, Option.map_some, Option.map_some, a.1, a.2.1]
theorem Near.number {P} {d d₁ : (J A).Desk (h A)} (n : Near P d.state.1 d₁.state.1) (names : List (J A).E.Name) :
    numberOf names d₁ = numberOf names d := funext fun rid => n.map (fun y => names.idxOf y.1) rid
theorem carsOf_akin {B B₁ : (J A).E.Record} (a : Akin B B₁) : carsOf B₁ = carsOf B := by
  funext y s c; cases s <;> simp only [carsOf, a.2.1]
theorem Matches.akin {B B₁ : (J A).E.Record} {b r held} {v : Held (rule J h)} (a : Akin B B₁) (m : Matches B b r held v) :
    Matches B₁ b r held v := by
  unfold Matches at *; rwa [carsOf_akin a, a.2.1, a.2.2.2]

variable {C : Finset G.H} {cap : ℕ} {k : Clerk J h A} {ends : (J A).Table → ℕ → (J A).E.Dg → (J A).E.Str → (J A).Offer (h A) → Prop}
  {d d' d₁ d₁' : (J A).Desk (h A)} {x : Ideal J h}
/-- A step that leaves values, offers and the ideal game as they are. -/
theorem Core.near (c : Core C cap k ends d d' x)
    (n : Near (fun _ B B₁ => (B₁.spoiled ↔ B.spoiled) ∧ (B.first ≠ none → B₁.first ≠ none)) d.state.1 d₁.state.1)
    (e : d₁.state.2 = d.state.2 ∧ d₁.offers = d.offers ∧ d₁.went = d.went)
    (e' : d₁'.state.2 = d'.state.2 ∧ d₁'.offers = d'.offers ∧ d₁'.went = d'.went) (ht : d₁'.table = d₁.table)
    (hh : hollow d₁'.state.1 = hollow d₁.state.1) : Core C cap k ends d₁ d₁' x where
  same := ⟨ht, by rw [e.2.1, e'.2.1, c.same.2.1], by rw [e.2.2, e'.2.2, c.same.2.2.1], hh⟩
  held rid := by
    rw [e.1, e'.1]
    refine ⟨(c.held rid).1, fun B₁ hB sp => ?_⟩
    obtain ⟨B, hB, -, p⟩ := n.back rid B₁ hB
    exact (c.held rid).2 B hB (p.1.1 sp)
  names := ⟨c.names.1, c.names.2.1, c.names.2.2.1, fun rid B₁ hB => by
    obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB; exact a.1 ▸ c.names.2.2.2 rid B hB⟩
  request := by rw [n.number]; exact c.request
  stage b T hT := by
    obtain ⟨s1, s2, s3, s4⟩ := c.stage b T hT
    refine ⟨s1, s2, by rwa [n.number], fun rid B₁ hB hb => ?_⟩
    obtain ⟨B, hB, a, p⟩ := n.back rid B₁ hB
    obtain ⟨t1, t2, t3, t4⟩ := s4 rid B hB (a.1 ▸ hb)
    exact ⟨by rwa [e.1], t2.trans p.1.symm, fun q => p.2 (t3 q), by rwa [e.2.2]⟩
  blank := c.blank
  count := c.count
  known := c.known
  offers g := by
    have := c.offers g
    rw [e.2.1]
    split <;> rename_i q <;> rw [q] at this
    · exact this
    · obtain ⟨t, ht, B, hB, o⟩ := this
      obtain ⟨B₁, hB₁, a, -⟩ := n.forth _ B hB
      exact ⟨t, ht, B₁, hB₁, by unfold offerOf at *; rwa [a.1, a.2.1]⟩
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

/-- A new offer. -/
theorem Core.offer (c : Core C cap k ends d d' x) {y : (J A).Offer (h A)} {B : (J A).E.Record} {t : G.Streams}
    (hB : d.state.1.records y.rid = some B) (ht : k.known = some t) (g : (J A).E.Dg) :
    Core C cap k ends { d with offers := update d.offers g (some y) } { d' with offers := update d'.offers g (some y) }
      (x.1.offer ((J A).digest g) (offerOf k.names t B y), x.2) :=
  { c with
    same := ⟨c.same.1, by rw [c.same.2.1], c.same.2.2⟩
    known := ⟨by simp [Engine.Mem.offer, ht], fun t' ht' => by simpa [Engine.Mem.offer, Engine.Mem.streams] using c.known.2 t' ht'⟩
    offers := fun g' => by
      by_cases q : g' = g
      · subst q
        simp only [update_self]
        exact ⟨t, ht, B, hB, by simp [Engine.Mem.offer], fun i => by simp [Engine.Mem.offer, Engine.Mem.streams, offerOf]⟩
      · have q' : (J A).digest g' ≠ (J A).digest g := (J A).digest.injective.ne q
        have := c.offers g'
        simp only [update_of_ne q]
        split <;> rename_i u <;> rw [u] at this
        · simpa [Engine.Mem.offer, update_of_ne q'] using this
        · obtain ⟨t', ht', B', hB', o, m⟩ := this
          exact ⟨t', ht', B', hB', by simpa [Engine.Mem.offer, update_of_ne q'] using o, fun i => by
            simpa [Engine.Mem.offer, Engine.Mem.streams, q'] using m i⟩ }
end ExactSeeds.SlotBatch.Joined.Proof.Backs
