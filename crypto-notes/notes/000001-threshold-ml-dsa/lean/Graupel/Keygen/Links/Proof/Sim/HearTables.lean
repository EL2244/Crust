import Graupel.Keygen.Links.Proof.Sim.Steps
/-! # Tests of tags and calls of G on the last store -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
open MoulinUnaided (shareBits)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early}

/-- No two openings of one party have one fingerprint. -/
def Tables.Apart (t : Tables Λ) : Prop := ∀ x c r r' f, t.prints (x, c, r) = some f → t.prints (x, c, r') = some f → r = r'
/-- From m to m', the tables of G grew, and nothing else changed but the flag. -/
structure Mid.Rose (m m' : Mid Λ) : Prop where
  rest : m' = { m with t := m'.t, lost := m'.lost }
  grew : m.t.Grew m'.t
  tags : m'.t.tags = m.t.tags
  lost : m.lost → m'.lost
  apart : ¬ m'.lost → m.t.Apart → m'.t.Apart
theorem Mid.Rose.refl (m : Mid Λ) : m.Rose m := ⟨rfl, .refl _, rfl, id, fun _ => id⟩
theorem Mid.Rose.trans {m m' m'' : Mid Λ} (h : m.Rose m') (h' : m'.Rose m'') : m.Rose m'' :=
  ⟨by rw [h'.rest, h.rest], h.grew.trans h'.grew, h'.tags.trans h.tags, h'.lost ∘ h.lost,
    fun n a => h'.apart n (h.apart (n ∘ h'.lost) a)⟩
theorem Mid.Rose.at {m m' : Mid Λ} (h : m.Rose m') : m'.t.at = m.t.at := by
  funext i j x; rw [Tables.at, show m'.t.names = m.t.names from congrArg (·.names) h.grew.rest]; rfl
theorem World.Core.rose {W : World Λ} (c : W.Core T N C v) {m : Mid Λ} (h : W.m.Rose m) (n : ¬ m.lost) :
    World.Core T N C v { W with m } := by
  rw [h.rest]
  exact c.grow (.refl _) h.grew (fun x e => .inl (h.tags ▸ e)) (h.apart n c.prints) n

theorem mem_test {i j e h y} {m : Mid Λ} {r} (hr : r ∈ (Mid.answer N C v (.test i j e h y) m).support) : m.Rose r.2 ∧
    (j ∉ C → r.1 → r.2.t.tags (r.2.t.at i j (j, i, .tag e h)) = some y) ∧
    (j ∈ C → ∀ c, e = .vow c → (r.2.t.pads (Λ.sid h.1, j, c.1)).isSome) := by
  rw [Mid.answer, Mid.tables_eq, Tables.law_test, PMF.mem_support_map_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  split_ifs at hz with hj
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    cases e
    case vow c =>
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
      exact ⟨⟨rfl, ⟨rfl, .refl _, .refl _, .refl _, (Order.ro_keeps _ hb).1⟩, rfl, id, fun _ => id⟩, fun n => (n hj).elim,
        fun _ c' e => by cases e; exact Option.isSome_iff_exists.2 ⟨_, (Order.ro_keeps _ hb).2⟩⟩
    all_goals rw [(PMF.mem_support_pure_iff ..).1 ht]; exact ⟨.refl _, fun n => (n hj).elim, fun _ _ => nofun⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hz]; exact ⟨.refl _, fun _ => id, fun n => (hj n).elim⟩
theorem mem_hash {x} {m : Mid Λ} {r} (hr : r ∈ (Mid.answer N C v (.G x) m).support) : m.Rose r.2 ∧
    (x.2.1 ∈ C → r.2.t.prints x = some r.1.1 ∧ r.2.t.pads (x.1, x.2.1, r.1.1) = some r.1.2) ∧ (x.2.1 ∉ C → r.2.t.com x = some r.1) := by
  rw [Mid.answer, Mid.tables_eq, Tables.law_hash, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  split_ifs at hz with hj
  · obtain ⟨a, ha, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    have ka := Order.ro_keeps _ ha
    have kb := Order.ro_keeps _ hb
    refine ⟨⟨rfl, ⟨rfl, .refl _, .refl _, ka.1, kb.1⟩, rfl, .inl, fun n old y c r r' f e e' => ?_⟩, fun _ => ⟨ka.2, kb.2⟩,
      fun n => (n hj).elim⟩
    have new : ∀ r, (y, c, r) ≠ x → a.2 (y, c, r) = some f → m.t.prints (y, c, r) = some f := fun r q e => ro_other ha q ▸ e
    have one : ∀ r r', (y, c, r) = x → (y, c, r') ≠ x → a.2 (y, c, r) = some f → a.2 (y, c, r') = some f → r = r' := by
      rintro r r' rfl q e e'
      obtain rfl : a.1 = f := Option.some.inj (ka.2.symm.trans e)
      rcases o : m.t.prints (y, c, r) with _ | g
      · exact (n (.inr ⟨hj, o, r', new r' q e'⟩)).elim
      · obtain rfl : g = a.1 := Option.some.inj ((ka.1 _ _ o).symm.trans e)
        exact old _ _ _ _ _ o (new r' q e')
    by_cases p : (y, c, r) = x <;> by_cases q : (y, c, r') = x
    · exact congrArg (·.2.2) (p.trans q.symm)
    · exact one r r' p q e e'
    · exact (one r' r q p e' e).symm
    · exact old _ _ _ _ _ (new r p e) (new r' q e')
  · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    have kb := Order.ro_keeps _ hb
    exact ⟨⟨rfl, ⟨rfl, .refl _, kb.1, .refl _, .refl _⟩, rfl, .inl, fun _ => id⟩, fun n => (hj n).elim, fun _ => kb.2⟩
theorem hashes : Hashing := fun _ _ _ _ _ _ _ c r hr => (Classical.em r.2.lost).imp id (c.rose (mem_hash hr).1)

/-! ## The loops -/
/-- The oracles stay, and the store rose. -/
def Risen (s s' : Answers × Mid Λ) : Prop := s'.1 = s.1 ∧ s.2.Rose s'.2
theorem Risen.refl (s : Answers × Mid Λ) : Risen s s := ⟨rfl, .refl _⟩
theorem Risen.trans {s t u : Answers × Mid Λ} (h : Risen s t) (h' : Risen t u) : Risen s u := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
theorem mem_prim {x : Prim Λ} {s : Answers × Mid Λ} {r} (hr : r ∈ (lawWith (lower N C v) (prim x) s).support) :
    r.2.1 = s.1 ∧ (r.1, r.2.2) ∈ (Mid.answer N C v x s.2).support := by
  rw [show s = (s.1, s.2) from rfl, lower_prim, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr; exact ⟨rfl, hy⟩
/-- What a test of the tag y of the peer j leaves, where ok says that it passed. -/
def Tested (C : Finset Party) (a : Seat Λ) (j : Party) (e : Echoed) (y : Key) (ok : Prop) (m : Mid Λ) : Prop :=
  (j ∉ C → ok → m.t.tags (m.t.at a.me j (j, a.me, .tag e a.hist)) = some y) ∧
    (j ∈ C → ∀ c, e = .vow c → (m.t.pads (Λ.sid a.hist.1, j, c.1)).isSome)
theorem Tested.mono {a : Seat Λ} {j e y ok} {m m' : Mid Λ} (h : m.Rose m') (t : Tested C a j e y ok m) : Tested C a j e y ok m' :=
  ⟨fun p q => by rw [h.at, h.tags]; exact t.1 p q, fun p c q =>
    let ⟨z, hz⟩ := Option.isSome_iff_exists.1 (t.2 p c q); Option.isSome_iff_exists.2 ⟨z, h.grew.pads _ _ hz⟩⟩
theorem mem_tested {a : Seat Λ} {e t} {s : Answers × Mid Λ} {r} (hr : r ∈ (lawWith (lower N C v) (a.tested N e t) s).support) :
    Risen s r.2 ∧ ∀ j, Peer N a.me j → Tested C a j (e j) (t j) r.1 r.2.2 := by
  unfold Seat.tested at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨p, q⟩ := each_post (Le := Risen) (Pre := fun _ _ => True)
    (Post := fun j z s => Peer N a.me j → Tested C a j (e j) (t j) (¬ z) s.2) Risen.refl Risen.trans
    (fun _ _ _ _ l h p => (h p).mono l.2) (fun j s _ r hr => by
      refine ⟨?_, ?_, fun _ _ => id⟩ <;> split_ifs at hr with p
      · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
        exact ⟨(mem_prim hz).1, (mem_test (mem_prim hz).2).1⟩
      · rw [mem_lawWith_pure.1 hr]; exact .refl _
      · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
        exact fun _ => ⟨fun n k => (mem_test (mem_prim hz).2).2.1 n (not_not.1 k), (mem_test (mem_prim hz).2).2.2⟩
      · exact fun q => (p q).elim) (fun _ => trivial) y hy
  exact ⟨p, fun j h => ⟨fun n k => (q j h).1 n (k j), (q j h).2⟩⟩
/-- What the opening r of party j gives. -/
def Unveiled (C : Finset Party) (a : Seat Λ) (j : Party) (r : Digest) (x : Option Moulin.F) (m : Mid Λ) : Prop := ∃ g : Vow,
  x = (if g.1 = (a.vows j).1 then partialInv shareBits ((a.vows j).2 - g.2) else none) ∧
  (j ∈ C → m.t.prints (Λ.sid a.hist.1, j, r) = some g.1 ∧ m.t.pads (Λ.sid a.hist.1, j, g.1) = some g.2) ∧
  (j ∉ C → m.t.com (Λ.sid a.hist.1, j, r) = some g)
theorem mem_opened {a : Seat Λ} {z : Party → Digest} {s : Answers × Mid Λ} {r}
    (hr : r ∈ (lawWith (lower N C v) (each 128 fun j : Party => if j.val < N then a.opened j (z j) else pure (some 0)) s).support) :
    Risen s r.2 ∧ ∀ j : Party, if j.val < N then Unveiled C a j (z j) (r.1 j) r.2.2 else r.1 j = some 0 := by
  refine each_post (Le := Risen) (Pre := fun _ _ => True)
    (Post := fun j x s => if j.val < N then Unveiled C a j (z j) x s.2 else x = some 0) Risen.refl Risen.trans
    (fun j _ _ _ l h => ?_) (fun j s _ r hr => ?_) (fun _ => trivial) r hr
  · split_ifs at h ⊢
    · obtain ⟨g, x, p, q⟩ := h
      exact ⟨g, x, fun k => ⟨l.2.grew.prints _ _ (p k).1, l.2.grew.pads _ _ (p k).2⟩, fun k => l.2.grew.com _ _ (q k)⟩
    · exact h
  · split_ifs at hr ⊢
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨p, q⟩ := mem_prim hy
      exact ⟨⟨p, (mem_hash q).1⟩, ⟨y.1, rfl, (mem_hash q).2⟩, fun _ _ => id⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨.refl _, rfl, fun _ _ => id⟩
end Graupel.Keygen.Links
