import RobustTables.Proof.PassesJoined.OpeningBase

/-! # The rounds of a run: the answer of one honest preparer -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
namespace Unrolling
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {Z : J.Cheats C} {u u' : Sim J C}
  {n : Name} {x : Bytes} {D : Set Name} {N : J.Net Z.σ} {j : p.Party}

variable (n) in
/-- The view, the phase and the record of `j`. -/
def Holds (j : p.Party) (v : J.R.Sight) (ph : Course.Phase) (L : List (J.R.Sight × J.R.Msg)) (e : Option J.R.Λ) (u : Sim J C) : Prop :=
  u.track.runs j n = some (v, ph) ∧ u.board.records j n = some ⟨v, L, e⟩
theorem Holds.same {v ph L e} (h : Holds n j v ph L e u) (s : Same n j u u') : Holds n j v ph L e u' := ⟨s.1.trans h.1, s.2.1.trans h.2⟩
variable (n) in
/-- The seat of `j` holds the root `ρ` and the entry `E`. -/
def Seated (j : p.Party) (v : J.R.Sight) (ρ : Option J.R.Dg) (E : J.R.Shown C) (u : Sim J C) : Prop :=
  ∃ y, u.seats.1.seat v.last j = some y ∧ y.root = ρ ∧ ¬ y.listed ∧ ¬ y.gone ∧ E = (y.m, y.salt) ∧ y.frame = ⟨X.crew n, univ, v.name⟩
theorem Seated.same {v ρ E} (h : Seated n j v ρ E u) (s : Same n j u u') : Seated n j v ρ E u' := by
  obtain ⟨y, e, q⟩ := h; exact ⟨y, (s.2.2 _).trans e, q⟩
theorem twice {β : Type} (K : p.Party → Name → β) (j b r l c) : update K j (update (K j) b r) l c = if l = j ∧ c = b then r else K l c := by
  by_cases e : l = j <;> simp [e, update_apply]
/-- A step of `j` touches its own run, record and seats alone. -/
theorem Base.own (b : Base U w key g n x D N u) (up : Upheld U w key g u') (grows : Grows u u') (front : u'.front = u.front) (state : u'.state = u.state)
    (offers : u'.track.offers = u.track.offers) (string : u'.track.string = u.track.string ∨ u'.track.string = update u.track.string n (some x))
    (runs : ∀ l c, ¬ (l = j ∧ c = n) → u'.track.runs l c = u.track.runs l c) (records : ∀ l ≠ j, u'.board.records l n = u.board.records l n)
    (seats : ∀ l ≠ j, ∀ κ, u'.seats.1.seat κ l = u.seats.1.seat κ l) : Base U w key g n x D N u' ∧ ∀ l ≠ j, Same n l u u' := by
  refine ⟨b.next up grows front (congrArg (·.1) state) (fun c hc => ?_) ?_, fun l hl => ⟨runs l n fun e => hl e.1, records l hl, seats l hl⟩⟩
  · have ne : c ≠ n := fun e => hc (e ▸ Set.mem_insert _ _)
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := b.fresh c hc
    refine ⟨state ▸ f₁, state ▸ f₂, offers ▸ f₃, ?_, fun l => (runs l c fun e => ne e.2).trans (f₅ l)⟩
    rcases string with e | e <;> rw [e]
    exacts [f₄, (update_of_ne ne ..).trans f₄]
  · rcases string with e | e <;> rw [e]
    · exact b.string
    · intro y hy; rw [update_self] at hy; exact (Option.some.inj hy).symm
/-- The start. -/
theorem Base.start (k : Kit J C U ε) (b : Base U w key g n x D N u) (hj : j ∈ X.crew n \ C) (run : u.track.runs j n = none) {a}
    (h : Acts U w Q key g (Option.join <$> Knit.turn (.start j n x)) u a u') : let d : J.R.Dg := (mid g).links (.inl (.name (n, x)))
    u'.Bad ∨ Base U w key g n x D N u' ∧ (∃ m, a = some m ∧ Holds n j ⟨d, d, []⟩ .talking [(⟨d, d, []⟩, m)] none u') ∧ ∀ l ≠ j, Same n l u u' := by
  obtain ⟨r, h', rfl⟩ := path_map.1 h
  refine (b.turn k (acts_turn h')).imp_right ?_
  rintro ⟨up, grows, front, z, hz, rfl, e, rec⟩
  obtain ⟨m, rfl⟩ := mem_start b.known b.offer (b.staged j hj) run b.string hz
  obtain ⟨e₁, e₂, e₃⟩ := parts e
  obtain ⟨b', s⟩ := b.own (j := j) up grows front e₁ (by rw [e₂]; rfl) (.inr (by rw [e₂])) (fun l c d => by rw [e₂]; exact (put_runs ..).trans (if_neg d))
    (fun l hl => by rw [rec]; exact (twice ..).trans (if_neg fun d => hl d.1)) fun l _ κ => by rw [e₃]
  exact ⟨b', ⟨m, rfl, by rw [e₂]; exact (put_runs ..).trans (if_pos ⟨rfl, rfl⟩), by rw [rec]; exact (twice ..).trans (if_pos ⟨rfl, rfl⟩)⟩, s⟩
/-- A party stops only on a knotted record. -/
theorem over_bad (up : Upheld U w key g u) (up' : Upheld U w key g u') (grows : Grows u u') {v v' : J.R.Sight} (run : u.track.runs j n = some (v, .talking))
    (run' : u'.track.runs j n = some (v', .over)) (h : (∃ z ∈ v'.said, SeedEngine.Meets J.R.node z.2.2) ∨ u.seats.1.seat v'.last j ≠ none) : u'.Bad := by
  refine .inr (.inr (.inr fun ⟨clean, safe⟩ => ?_))
  obtain ⟨y, lead⟩ := up'.runs.leads j n v' _ run'
  rcases h with ⟨z, hz, m⟩ | h
  · exact safe _ _ _ _ lead z hz m
  · obtain ⟨c, v₀, ph, r₀, ne, last⟩ := up.runs.seated _ j h
    obtain ⟨y₀, lead₀⟩ := up.runs.leads j c v₀ ph r₀
    obtain rfl : c = n := (Prod.mk.inj ((lead₀.mono grows.trail).unique clean lead last).1).1
    exact ne (Prod.mk.inj (Option.some.inj (r₀.symm.trans run))).2
/-- A reply, and the next message or the commit. -/
theorem Base.reply (k : Kit J C U ε) (b : Base U w key g n x D N u) (hj : j ∈ X.crew n \ C) {v L y} (held : Holds n j v .talking L none u) (due : v.Takes n y) {r}
    (h : Acts U w Q key g (Knit.turn (.reply j n y)) u r u') : let v' := after (mid g).links v y
    u'.Bad ∨ Base U w key g n x D N u' ∧ (∀ l ≠ j, Same n l u u') ∧
      ((v'.said.length < Course.Sight.rounds J.R n ∧ ∃ m, r = some (some (.inl m)) ∧ Holds n j v' .talking (L ++ [(v', m)]) none u') ∨
        ¬ v'.said.length < Course.Sight.rounds J.R n ∧ ∃ E : J.R.Shown C, r = some (some (.inr ((mid g).links (.inr (.commit v'.last j E.1 E.2))))) ∧
          Holds n j v' .committed L none u' ∧ Seated n j v' none E u') := by
  intro v'
  rcases b.turn k (acts_turn h) with bad | ⟨up, grows, front, z, hz, rfl, e, rec⟩
  · exact .inl bad
  rcases mem_reply b.known b.offer (b.staged j hj) held.1 due hj hz with ⟨q, stop⟩ | ⟨lt, m, rfl⟩ | ⟨ge, m, salt, t, rfl⟩
  · refine .inl (over_bad b.up up grows held.1 ?_ stop)
    have : u'.track = z.1.2.1 := by
      have := congrArg (·.1.2.1) e
      rcases z with ⟨⟨_, _, _ | _⟩, _⟩ <;> exact this
    rw [this, q]; exact (put_runs ..).trans (if_pos ⟨rfl, rfl⟩)
  · obtain ⟨e₁, e₂, e₃⟩ := parts e
    simp only [Knitting.recordOf, held.2, Option.elim_some] at rec
    obtain ⟨b', s⟩ := b.own (j := j) up grows front e₁ (by rw [e₂]; rfl) (.inl (by rw [e₂]; rfl)) (fun l c d => by rw [e₂]; exact (put_runs ..).trans (if_neg d))
      (fun l hl => by rw [rec]; exact (twice ..).trans (if_neg fun d => hl d.1)) fun l _ κ => by rw [e₃]
    exact .inr ⟨b', s, .inl ⟨lt, m, rfl, by rw [e₂]; exact (put_runs ..).trans (if_pos ⟨rfl, rfl⟩), by rw [rec]; exact (twice ..).trans (if_pos ⟨rfl, rfl⟩)⟩⟩
  · obtain ⟨e₁, e₂, e₃⟩ := parts e
    simp only [Knitting.recordOf, held.2, Option.elim_some] at rec
    obtain ⟨b', s⟩ := b.own (j := j) up grows front e₁ (by rw [e₂]; rfl) (.inl (by rw [e₂]; rfl)) (fun l c d => by rw [e₂]; exact (put_runs ..).trans (if_neg d))
      (fun l hl => by rw [rec]; exact (twice ..).trans (if_neg fun d => hl d.1)) fun l hl κ => by rw [e₃]; exact (put_seat ..).trans (if_neg fun d => hl d.2)
    refine .inr ⟨b', s, .inr ⟨ge, (m, salt), rfl, ⟨by rw [e₂]; exact (put_runs ..).trans (if_pos ⟨rfl, rfl⟩), ?_⟩,
      _, by rw [e₃]; exact (put_seat ..).trans (if_pos ⟨rfl, rfl⟩), rfl, id, id, rfl, rfl⟩⟩
    rw [rec]
    exact ((twice ..).trans (if_pos ⟨rfl, rfl⟩)).trans (by simp only [Sum.elim_inr, List.append_nil]; rfl)
/-- The root, and the reveal. -/
theorem Base.root (k : Kit J C U ε) (b : Base U w key g n x D N u) (hj : j ∈ X.crew n \ C) {v L E ρ} (held : Holds n j v .committed L none u) (seat : Seated n j v none E u) {a}
    (h : Acts U w Q key g (Option.join <$> Knit.turn (.root j n ρ)) u a u') :
    u'.Bad ∨ Base U w key g n x D N u' ∧ (a = some E ∧ Holds n j v .committed L (some (E.1 ())) u' ∧ Seated n j v (some ρ) E u') ∧ ∀ l ≠ j, Same n l u u' := by
  obtain ⟨r, h', rfl⟩ := path_map.1 h
  refine (b.turn k (acts_turn h')).imp_right ?_
  rintro ⟨up, grows, front, z, hz, rfl, e, rec⟩
  obtain ⟨y, s₁, s₂, s₃, s₄, rfl, s₅⟩ := seat
  obtain ⟨t, rfl⟩ := mem_root b.known b.offer (b.staged j hj) held.1 s₁ s₂ s₄ hz
  obtain ⟨e₁, e₂, e₃⟩ := parts e
  simp only [Knitting.recordOf, held.2, Option.elim_some] at rec
  obtain ⟨b', s⟩ := b.own (j := j) up grows front e₁ (by rw [e₂]) (.inl (by rw [e₂])) (fun l c _ => by rw [e₂])
    (fun l hl => by rw [rec]; exact (twice ..).trans (if_neg fun d => hl d.1)) fun l hl κ => by rw [e₃]; exact (put_seat ..).trans (if_neg fun d => hl d.2)
  exact ⟨b', ⟨rfl, ⟨by rw [e₂]; exact held.1, by rw [rec]; exact (twice ..).trans (if_pos ⟨rfl, rfl⟩)⟩,
    { y with root := some ρ, full := t }, by rw [e₃]; exact (put_seat ..).trans (if_pos ⟨rfl, rfl⟩), rfl, s₃, s₄, rfl, s₅⟩, s⟩
end Unrolling

end RobustTables.Passes.Onward
