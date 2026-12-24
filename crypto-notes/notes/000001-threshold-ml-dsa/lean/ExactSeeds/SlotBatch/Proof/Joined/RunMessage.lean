import ExactSeeds.SlotBatch.Proof.Joined.RunSight
import ExactSeeds.SlotRuns.Proof.Held
/-! A party sends the same message on both sides, and views stay side by side along a run. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns SlotRuns.Engine
open SlotRuns.Proof.Setup.Congr (Gated gated_check Noted Same toward_congr round_congr packet_congr)
open SlotRuns.Proof (touches_gate touches_congr)
open ExactSeeds.Proof (step_tail step_tail_release spot)

section Views
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {φ : ℕ → ℕ} {t : Vec 6 Fq} {u u' : G.Sight} {m : G.Mem noRule}
  {w' : G.Wires} {τ : G.Streams} {A : Mat}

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
  | .opened .., q => clock_lt q.2.1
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

/-! ## Other names -/

variable (φ w') in
/-- Points read under the numbers `φ`. -/
def pulled : G.Wires := fun c y n => w' c (onWire φ c y) n
variable (h : Sights φ t m u u')
include h
theorem Sights.renamed {a : ℕ} (l : a < u.req.attempts.length) : u'.seen a = renamed φ (u.seen a) (u'.seen a).gate := by
  obtain ⟨n, -, -, n', k, f⟩ := h.names a _ (List.getElem?_eq_getElem l)
  exact eq_renamed (h.seen a) (n ▸ n') k f
theorem Sights.part {a : ℕ} {c x} (q : u.Holds t a (.plain c x)) (j : G.H) :
    (u'.seen a).part A (hand w' τ (u'.seen a).tag (some j)) c x =
      (u.seen a).part A (hand (pulled φ w') τ (u.seen a).tag (some j)) c x := by
  rw [same_tag (h.seen a), h.renamed (holds_lt q)]
  exact Renaming.part _ c x fun g => (h.gate a (holds_reads q g)).2
theorem Sights.toward_pulled (v j : G.H) : toward A t w' τ u' v j = toward A t (pulled φ w') τ u v j := by
  have e := h.like
  funext c
  simp only [Engine.toward, sealing, e.tests, e.check, e.O, e.g]
  rcases q : u.check t with _ | ⟨y, a⟩
  · simp only [Option.map_none]
  · obtain ⟨l, r⟩ := check_facts q
    have this (i) : (u'.seen a).tested A (hand w' τ (u.seen a).tag (some j)) u.one y u.last c i =
        (u.seen a).tested A (hand (pulled φ w') τ (u.seen a).tag (some j)) u.one y u.last c i := by
      rw [h.renamed l]
      exact Renaming.tested _ (fun _ o g => (h.gate a (r (gated_check o g))).2) _ _
    simp only [Option.map_some, blinded, e.O, e.one, e.last, same_tag (h.seen a), this]
theorem Sights.message_pulled (j : G.H) : message A t w' τ u' j = message A t (pulled φ w') τ u j := by
  have e := h.like
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a x
    simp only [Engine.message, e.senders]
    split_ifs with o
    · have q : u.Holds t a x := by
        by_contra q
        have o := o.1
        unfold Sight.senders at o
        rw [if_neg q] at o
        exact notMem_empty _ o
      have : (u'.seen a).term A (hand w' τ (u'.seen a).tag (some j)) u.one x =
          (u.seen a).term A (hand (pulled φ w') τ (u.seen a).tag (some j)) u.one x := by
        rcases x with ⟨c, x⟩ | _ | _
        · exact h.part q j
        · rw [same_tag (h.seen a), h.renamed (holds_lt q)]; exact Renaming.term_level _ (level_lt q.1).1 ..
        · rw [same_tag (h.seen a), h.renamed (holds_lt q)]; exact Renaming.term_opened _ q.1 _
      simp only [weighted, padding, e.senders, e.one, e.round, e.g, this]
    · rfl
  · funext v
    simp only [Engine.message, e.O, h.toward_pulled]
  · funext c n
    simp only [Engine.message, e.O, e.bundle]
    refine if_congr Iff.rfl ?_ rfl
    simp only [packet, Sight.joined, e.O, e.round, e.g, e.bundle, e.home, e.pos]
    refine congrArg (· + _) (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun x hx => congrArg _ ?_))
    exact congrFun (h.part (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).2.1 j) i
omit h

/-- The next views stand side by side, if each holds the gate that its step reads. -/
theorem Sights.next (h : Sights φ t m u u') (e ch y)
    (g : ∀ v ∈ [u.next t e ch y, u'.next t e ch y], ∀ a n, (v.step t = .low a n ∨ (∃ D, v.step t = .band a n D) ∨
      v.step t = .verdict .second a n ∨ v.step t = .verdict .third a n) → v.req.gates[n]? = some (v.seen a).gate) :
    Sights φ t m (u.next t e ch y) (u'.next t e ch y) := by
  have l := h.like.next t e ch y
  refine ⟨l.req, l.plan, ⟨l.view, l.sub, l.round, l.g, l.last⟩, l.seen, h.names, fun a ⟨n, r⟩ => ?_⟩
  have g₁ := g _ (by simp) a n r
  have g₂ := g (u'.next t e ch y) (by simp) a n (by rwa [l.step])
  rw [l.req] at g₂
  simp only [onRun, List.getElem?_map, g₁, Option.map_some, Option.some.injEq] at g₂
  exact ⟨List.mem_of_getElem? g₁, g₂.symm⟩
/-- The first views stand side by side. -/
theorem sights_first {ρ : Rule} {m' : G.Mem ρ} {r : RunReq Γ.N} (l : G.Plan) (d : G.Dg)
    (k : ∀ x ∈ r.attempts, m'.tag (onName φ x) = m.tag x ∧ ∃ q, (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some q ∧
      (m'.reqs[φ x.1]?).bind (·.attempts[x.2]?) = some (onName φ q.1, onName φ q.2)) :
    Sights φ t m (m.first r l d) (m'.first (onRun φ r) l d) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun a => ?_, fun a x e => ?_, fun a ⟨g, q⟩ => ?_⟩
  · rcases e : r.attempts[a]? with _ | x
    · simp [Mem.first, nameless, onRun, e]
    · simp [Mem.first, nameless, onRun, e, (k x (List.mem_of_getElem? e)).1]
  · replace e : r.attempts[a]? = some x := e
    obtain ⟨-, q, b, b'⟩ := k x (List.mem_of_getElem? e)
    simp [Mem.first, onRun, e, b, show (onName φ x).1 = φ x.1 from rfl, show (onName φ x).2 = x.2 from rfl, b']
  · have : (m.first r l d).step t = .top := rfl
    simp [this] at q
end Views

/-! ## The points that a view reads -/

section Points
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {books : List J.Book}
/-- The wires that a place touches gave output. -/
theorem sure_of {s : G.Seen} (gave : ∀ P, Gave books P (s.owner P)) :
    ∀ c (x : Place Γ.σ c) w, (Gated c x → HasGate books s.gate) → s.Touches c x w → Sure books c w := by
  have nonce (i) : Sure books .long (s.nonceWire i) := by
    unfold Seen.nonceWire
    split_ifs
    exacts [gave .kept, gave .fresh]
  have fetch {x : Seat Γ.σ} {w} (r : s.Fetches x w) : Sure books .short w := by
    rcases r with ⟨i, l, rfl⟩ | r
    · exact ⟨gave _, x.2.2, l⟩
    · split_ifs at r <;> obtain ⟨k, rfl⟩ := r <;> trivial
  intro c x w g r
  rcases c with _ | _ | _ <;> cases x
  case two.top => exact r ▸ gave .low
  case two.mark x =>
    rcases r with rfl | ⟨n, l, rfl⟩ | ⟨n, l, rfl⟩
    exacts [⟨gave _, x.2.2⟩, ⟨gave _, x.2.2, l⟩, ⟨gave _, x.2.2, l⟩]
  case short.fetch => exact fetch r
  case short.shift x =>
    rcases r with rfl | ⟨n, l, rfl⟩ | r
    exacts [⟨gave _, x.2.2⟩, ⟨gave _, x.2.2, l⟩, fetch r]
  case long.low k =>
    rcases r with r | rfl | ⟨_, -, rfl⟩
    · split_ifs at r
      · exact r ▸ gave .low
      · obtain ⟨i, rfl⟩ := r; exact nonce i
    exacts [g trivial, trivial]
  case long.band => exact r ▸ g trivial
  case long.release i =>
    rcases r with rfl | ⟨_, -, rfl⟩
    exacts [nonce i, trivial]
end Points

variable {X : SlotRuns.Proof.Setup} {J : Setup X.Γ X.G} {φ : ℕ → ℕ} {u u' : X.G.Sight} {m : X.G.Mem noRule} {books : List J.Book}
  {w w' : X.G.Wires} {τ τ' : X.G.Streams}
/-- A view needs each wire that a place of another view with the same names, layout and gates reads. -/
theorem needs_at {u₀ : X.G.Sight} (req : u₀.req = u.req) (plan : u₀.plan = u.plan) (o : u.req.gates ≠ []) {a : ℕ}
    (l : a < u.req.attempts.length) (e₁ : (u₀.seen a).name = (u.seen a).name) (e₂ : (u₀.seen a).kept = (u.seen a).kept)
    (e₃ : (u₀.seen a).fresh = (u.seen a).fresh) (e₄ : (u₀.seen a).lay = (u.seen a).lay) (c x y) (g : Gated c x → Noted u a)
    (r : (u.seen a).Touches c x y) : u₀.Needs c y ((u.seen a).slot c x c y) := by
  unfold Sight.Needs
  rw [req, plan]
  by_cases d : Gated c x
  · obtain ⟨i, li, e, e'⟩ := g d
    have k := touches_congr (s := u.seen a) (s' := { u₀.seen a with
      gate := u.req.gates.getD i default, gateAt := u.plan.gates.getD i fun _ => X.G.base }) e₁ e₂ e₃ e₄ e.symm e'.symm c x y
    exact ⟨a, l, i, li, x, k.1 r, k.2⟩
  · obtain ⟨r', e⟩ := touches_gate (u.seen a) (u.req.gates.getD 0 default) (u.plan.gates.getD 0 fun _ => X.G.base) c x y d r
    have k := touches_congr
      (s := { u.seen a with gate := u.req.gates.getD 0 default, gateAt := u.plan.gates.getD 0 fun _ => X.G.base })
      (s' := { u₀.seen a with gate := u.req.gates.getD 0 default, gateAt := u.plan.gates.getD 0 fun _ => X.G.base })
      e₁ e₂ e₃ e₄ rfl rfl c x y
    exact ⟨a, l, 0, List.length_pos_iff.2 o, x, k.1 r', k.2.trans e⟩
theorem lay_of (h : X.Grown u) (a : ℕ) : (u.seen a).lay = u.plan.attempts.getD a (Classical.arbitrary _) := by
  obtain ⟨u₀, ⟨-, -, m, e⟩, p⟩ := h
  rw [SlotRuns.Proof.Setup.after_lay p, SlotRuns.Proof.Setup.after_plan p, e]
  rfl

/-- What the two sides of a run share: true points on all that it needs, and equal streams at its labels. -/
structure Shared {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (φ : ℕ → ℕ) (m : G.Mem noRule) (books : List J.Book) (r : RunReq Γ.N)
    (l : G.Plan) (w w' : G.Wires) (τ τ' : G.Streams) : Prop where
  reqs : m.reqs = books.map (·.req)
  whole : ∀ x ∈ r.attempts, Whole books x
  gates : r.gates ≠ [] ∧ ∀ x ∈ r.gates, HasGate books x
  admits : Admits books r l
  wires : ∀ c y n, Sure books c y → Setup.Holds books c y n → w c y n = w' c (onWire φ c y) n
  labels : ∀ x ∈ r.attempts, τ.mask (m.tag x) = τ'.mask (m.tag x) ∧ τ.blind (m.tag x) = τ'.blind (m.tag x)
  pad : τ.pad = τ'.pad
  verdict : τ.verdict = τ'.verdict
  cover : τ.cover = τ'.cover

variable (h : Sights φ X.t m u u') (k : Shared φ m books u.req u.plan w w' τ τ') (g : X.Grown u)
include h k g
theorem Sights.agree (j : X.G.H) (a : ℕ) (l : a < u.req.attempts.length) :
    Same u a (hand w τ (u.seen a).tag (some j)) (hand (pulled φ w') τ' (u.seen a).tag (some j)) := by
  have x := List.getElem?_eq_getElem l
  obtain ⟨n, tg, ps, -⟩ := h.names a _ x
  obtain ⟨low, B, hB, q, hq, kept, fresh⟩ := k.whole _ (List.getElem_mem l)
  have ps' := ps
  rw [k.reqs, List.getElem?_map, show books[_]? = some B from hB, Option.map_some, Option.bind_some,
    show B.req.attempts[_]? = some q from hq] at ps'
  obtain rfl := Option.some.inj ps'
  refine ⟨fun s => funext fun y => by simp only [hand, tg, (k.labels _ (List.getElem_mem l)).1], fun c y z d r => ?_⟩
  refine k.wires c z _
    (sure_of (fun P => by cases P; exacts [(n.symm ▸ low : Gave books .low (u.seen a).name), kept, fresh]) c y z (fun e => ?_) r)
    (k.admits c z _ (needs_at (u := u) (u₀ := Mem.first _ u.req u.plan _) rfl rfl k.gates.1 l ?_ ?_ ?_ (lay_of g a).symm c y z d r))
  · obtain ⟨i, li, e, -⟩ := d e
    rw [e, List.getD_eq_getElem _ _ li]
    exact k.gates.2 _ (List.getElem_mem li)
  · simp only [Mem.first, x, Option.getD_some, n]
  · simp only [Mem.first, x, Option.bind_some, ← k.reqs, ps, Option.getD_some]
  · simp only [Mem.first, x, Option.bind_some, ← k.reqs, ps, Option.getD_some]
theorem Sights.toward (v j : X.G.H) : toward X.A X.t w' τ' u' v j = toward X.A X.t w τ u v j := by
  rw [h.toward_pulled]
  refine (toward_congr g (h.agree k g j) k.verdict (fun a l => ?_) v).symm
  rw [(h.names a _ (List.getElem?_eq_getElem l)).2.1, (k.labels _ (List.getElem_mem l)).2]
theorem Sights.message (j : X.G.H) : message X.A X.t w' τ' u' j = message X.A X.t w τ u j := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [h.message_pulled]; exact (round_congr g (h.agree k g j) k.pad).symm
  · funext v
    simp only [Engine.message, h.like.O, h.toward k g]
  · rw [h.message_pulled]
    exact funext₂ fun c n => if_congr Iff.rfl (congrFun₂ (packet_congr g (h.agree k g j) k.cover) c n).symm rfl
end ExactSeeds.SlotBatch.Joined.Proof
