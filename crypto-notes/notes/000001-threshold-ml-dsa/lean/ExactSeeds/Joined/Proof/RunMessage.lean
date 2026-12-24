import ExactSeeds.Joined.Proof.RunSight
/-! A party sends the same message on both sides, and views stay side by side along a run. -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Setup
open Shares Shares.Engine
open Shares.Proof.Setup.Congr (Gated gated_check)
open ExactSeeds.Proof (step_tail step_tail_release spot)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {φ : ℕ → ℕ} {t : Vec 6 Fq} {u u' : G.Sight} {m : G.Mem noRule}
  {books : List J.Book} {w w' : G.Wires} {τ τ' : G.Streams} {A : Mat}

/-- What the two sides of a run share: true points on all that it names, and equal streams at its labels. -/
structure Shared (φ : ℕ → ℕ) (m : G.Mem noRule) (books : List J.Book) (r : RunReq Γ.N) (w w' : G.Wires) (τ τ' : G.Streams) :
    Prop where
  reqs : m.reqs = books.map (·.req)
  whole : ∀ x ∈ r.attempts, Whole books x
  gates : ∀ x ∈ r.gates, HasGate books x
  wires : ∀ c y, Sure books c y → w c y = w' c (onWire φ c y)
  labels : ∀ x ∈ r.attempts, τ.mask (m.tag x) = τ'.mask (m.tag x) ∧ τ.blind (m.tag x) = τ'.blind (m.tag x)
  pad : τ.pad = τ'.pad
  verdict : τ.verdict = τ'.verdict

section Message
variable (h : Sights φ t m u u') (k : Shared φ m books u.req w w' τ τ')
include h k
theorem Sights.match {a : ℕ} (l : a < u.req.attempts.length) (j : G.H) :
    Match (u.seen a) (u'.seen a) (hand w τ (u.seen a).tag (some j)) (hand w' τ' (u'.seen a).tag (some j)) := by
  have x := List.getElem?_eq_getElem l
  obtain ⟨n, tg, ps, n', kp, fr⟩ := h.names a _ x
  obtain ⟨low, B, hB, q, hq, kept, fresh⟩ := k.whole _ (List.getElem_mem l)
  rw [k.reqs, List.getElem?_map, show books[_]? = some B from hB, Option.map_some, Option.bind_some,
    show B.req.attempts[_]? = some q from hq] at ps
  obtain rfl := Option.some.inj ps
  rw [← n] at low n'
  have gave (T : Part) : Gave books T ((u.seen a).owner T) := by cases T <;> assumption
  have own (T : Part) : (u'.seen a).owner T = onName φ ((u.seen a).owner T) := by cases T <;> assumption
  refine ⟨h.seen a, ?_, fun i b => ?_, fun x n b => ?_, fun x n b => ?_, fun x => ?_, fun x n => ?_, fun x n b => ?_,
    fun x => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · funext y
    simp only [hand, same_tag (h.seen a), tg, (k.labels _ (List.getElem_mem l)).1]
  · rw [n']; exact (k.wires .two (.top ..) low).symm
  · rw [own]; exact (k.wires .two (.rows ..) ⟨gave _, x.2.2, b⟩).symm
  · rw [own]; exact (k.wires .two (.columns ..) ⟨gave _, x.2.2, b⟩).symm
  · rw [own]; exact (k.wires .two (.lam ..) ⟨gave _, x.2.2⟩).symm
  · rw [own]; exact (k.wires .short (.a ..) ⟨gave _, x.2.2, n.2⟩).symm
  · rw [own]; exact (k.wires .short (.b ..) ⟨gave _, x.2.2, b⟩).symm
  · rw [own]; exact (k.wires .short (.zeta ..) ⟨gave _, x.2.2⟩).symm
  · exact (k.wires .short (.key₁ i) trivial).symm
  · exact (k.wires .short (.key₂ i) trivial).symm
  · exact (k.wires .long (.key₁ i) trivial).symm
  · exact (k.wires .long (.key₂ i) trivial).symm
  · rw [kp]; exact (k.wires .long (.kept ..) kept).symm
  · rw [fr]; exact (k.wires .long (.fresh ..) fresh).symm
theorem Sights.gates {a : ℕ} (r : ReadsGate t u a) (j : G.H) :
    Gates (u.seen a) (u'.seen a) (hand w τ (u.seen a).tag (some j)) (hand w' τ' (u'.seen a).tag (some j)) := fun i => by
  obtain ⟨g, e⟩ := h.gate a r
  rw [e]; exact (k.wires .long (.gate ..) (k.gates _ g)).symm
end Message

theorem step_lt {a g : ℕ} (h : spot (u.step t) = some (a, g)) : a < u.req.attempts.length := by
  obtain ⟨_, _, _, _, _, _, -, -, -, l, -⟩ := step_tail h
  exact l
theorem clock_lt {a n : ℕ} (h : u.clock t = some (a, n)) : a < u.req.attempts.length := by
  unfold Sight.clock at h
  split at h
  · split_ifs at h with o
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    have := o.1
    simp only [Sight.one, beq_iff_eq] at this
    omega
  · rename_i a' g s
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact step_lt (g := g) (congrArg spot s)
  · cases h
theorem level_lt {c : Rg} {a n : ℕ} (h : u.level t c = some (a, n)) : c ≠ .long ∧ a < u.req.attempts.length := by
  obtain ⟨⟨a', n'⟩, q, w⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at w
  split_ifs at w with o
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj w)
  exact ⟨o.1, clock_lt q⟩
theorem release_lt {r : RunReq Γ.N} {e v a} (h : step Γ r e v = .release a) : a < r.attempts.length := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, l, -⟩ := step_tail_release h
  exact l
theorem holds_lt {a : ℕ} : ∀ {x : G.Spot}, u.Holds t a x → a < u.req.attempts.length
  | .plain .two (.top ..), q => q.2.1
  | .plain .two (.mark _), q | .plain .short (.fetch ..), q | .plain .short (.shift _), q => q.1.1
  | .plain .long (.low _), ⟨_, q⟩ | .plain .long (.band _), ⟨_, _, q, _⟩ => step_lt (congrArg spot q)
  | .plain .long (.release _), q => release_lt q
  | .level .., q => (level_lt q.1).2
  | .opened _, q => clock_lt q.2
theorem holds_reads {a : ℕ} : ∀ {c : Rg} {x : Place Γ.σ c}, u.Holds t a (.plain c x) → Gated c x → ReadsGate t u a
  | .two, _, _, g | .short, _, _, g | .long, .release _, _, g => g.elim
  | .long, .low _, ⟨g, q⟩, _ => ⟨g, .inl q⟩
  | .long, .band _, ⟨g, D, q, _⟩, _ => ⟨g, .inr (.inl ⟨D, q⟩)⟩
theorem check_facts {k : Check} {a : ℕ} (q : u.check t = some (k, a)) :
    a < u.req.attempts.length ∧ (k = .second ∨ k = .third → ReadsGate t u a) := by
  unfold Sight.check at q
  split at q
  · rename_i g s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q)
    refine ⟨step_lt (congrArg spot s), ?_⟩
    rintro (rfl | rfl)
    exacts [⟨g, .inr (.inr (.inl s))⟩, ⟨g, .inr (.inr (.inr s))⟩]
  · split_ifs at q with o
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q)
    simp only [Profile.short, Bool.and_eq_true, beq_iff_eq] at o
    exact ⟨by omega, by rintro (w | w) <;> cases w⟩
  · cases q

section Message
variable (h : Sights φ t m u u') (k : Shared φ m books u.req w w' τ τ')
include h k
theorem Sights.toward (v j : G.H) : toward A t w' τ' u' v j = toward A t w τ u v j := by
  have e := h.like
  funext c
  simp only [Engine.toward, sealing, e.tests, e.check, e.O, e.g, k.verdict]
  rcases q : u.check t with _ | ⟨y, a⟩
  · simp only [Option.map_none]
  · obtain ⟨l, r⟩ := check_facts q
    have b : τ'.blind (u'.seen a).tag = τ.blind (u.seen a).tag := by
      rw [same_tag (h.seen a), (h.names a _ (List.getElem?_eq_getElem l)).2.1, (k.labels _ (List.getElem_mem l)).2]
    simp only [Option.map_some, blinded, b, e.O, e.one, e.last,
      (h.match k l j).tested (k := y) (c := c) (one := u.one) fun _ o g => h.gates k (r (gated_check o g)) j]
theorem Sights.message (j : G.H) : message A t w' τ' u' j = message A t w τ u j := by
  have e := h.like
  simp only [Engine.message, e.senders, e.O, h.toward k]
  congr 1
  funext a x
  split_ifs with o
  · have q : u.Holds t a x := by
      by_contra q
      unfold Sight.senders at o
      rw [if_neg q] at o
      exact notMem_empty _ o
    have z := h.match k (holds_lt q) j
    have : (u'.seen a).term A (hand w' τ' (u'.seen a).tag (some j)) u.one x =
        (u.seen a).term A (hand w τ (u.seen a).tag (some j)) u.one x := by
      rcases x with ⟨c, x⟩ | _ | _
      exacts [z.term_plain x fun g => h.gates k (holds_reads q g) j, z.term_level (level_lt q.1).1 .., z.term_opened q.1]
    simp only [weighted, padding, e.senders, e.one, e.round, e.g, k.pad, this]
  · rfl
end Message

/-- The next views stand side by side, if each holds the gate that its step reads. -/
theorem Sights.next (h : Sights φ t m u u') (e ch y)
    (g : ∀ v ∈ [u.next t e ch y, u'.next t e ch y], ∀ a n, (v.step t = .low a n ∨ (∃ D, v.step t = .band a n D) ∨
      v.step t = .verdict .second a n ∨ v.step t = .verdict .third a n) → v.req.gates[n]? = some (v.seen a).gate) :
    Sights φ t m (u.next t e ch y) (u'.next t e ch y) := by
  have l := h.like.next t e ch y
  refine ⟨l.req, ⟨l.view, l.sub, l.round, l.g, l.last⟩, l.seen, h.names, fun a ⟨n, r⟩ => ?_⟩
  have g₁ := g _ (by simp) a n r
  have g₂ := g (u'.next t e ch y) (by simp) a n (by rwa [l.step])
  rw [l.req] at g₂
  simp only [onRun, List.getElem?_map, g₁, Option.map_some, Option.some.injEq] at g₂
  exact ⟨List.mem_of_getElem? g₁, g₂.symm⟩
/-- The first views stand side by side. -/
theorem sights_first {ρ : Rule} {m' : G.Mem ρ} {r : RunReq Γ.N} (d : G.Dg)
    (k : ∀ x ∈ r.attempts, m'.tag (onName φ x) = m.tag x ∧ ∃ q, (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some q ∧
      (m'.reqs[φ x.1]?).bind (·.attempts[x.2]?) = some (onName φ q.1, onName φ q.2)) :
    Sights φ t m (m.first r d) (m'.first (onRun φ r) d) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun a => ?_, fun a x e => ?_, fun a ⟨g, q⟩ => ?_⟩
  · rcases e : r.attempts[a]? with _ | x
    · simp [Mem.first, nameless, onRun, e]
    · simp [Mem.first, nameless, onRun, e, (k x (List.mem_of_getElem? e)).1]
  · replace e : r.attempts[a]? = some x := e
    obtain ⟨-, q, b, b'⟩ := k x (List.mem_of_getElem? e)
    simp [Mem.first, onRun, e, b, show (onName φ x).1 = φ x.1 from rfl, show (onName φ x).2 = x.2 from rfl, b']
  · have : (m.first r d).step t = .top := rfl
    simp [this] at q
end ExactSeeds.Joined.Proof
