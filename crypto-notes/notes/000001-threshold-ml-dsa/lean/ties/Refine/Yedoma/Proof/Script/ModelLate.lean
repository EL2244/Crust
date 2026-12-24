import Refine.Yedoma.Proof.Script.ModelViews
/-! The steps after the last Mark keep the tie to the view. -/
noncomputable section
namespace Refine.Yedoma.Sign.Model
open Aeneas Aeneas.Std Rust yedoma Classical Script
open _root_.ExactSeeds (Reply Step tail Shut Decided BandPasses doubt sure PerSlot RunReq unmarked)
open Common (Vec Fq q)
variable {t : List ℕ} {k : Core} {v : List Reply}

/-- k' differs from k at most in the marks of life and in the fields that the steps after Top change. -/
structure Like (k k' : Core) : Prop where
  (p : k'.p = k.p) (limits : k'.limits = k.limits) (gates : k'.gates = k.gates) (len : k'.minds.length = k.minds.length)
  (spend : k'.spend = k.spend) (v : k'.v = k.v)
  mind : ∀ a : ℕ, k'.minds[a]!.w1 = k.minds[a]!.w1 ∧ k'.minds[a]!.c = k.minds[a]!.c
theorem Like.tops {k'} (h : Like k k') : k'.tops = k.tops := funext fun a => by simp only [Core.tops, h.mind]
theorem Like.es {k'} (h : Like k k') : k'.es t = k.es t := funext fun a => by simp only [Core.es, h.mind]
theorem Like.short {k'} (h : Like k k') : k'.short = k.short := by simp only [Core.short, h.p, h.len]
theorem Like.tailOf {k'} (h : Like k k') : k'.tailOf t = k.tailOf t := by simp only [Core.tailOf, h.tops, h.es, h.short, h.p, h.gates]
theorem Like.clear {k'} (h : Like k k') : k'.clear = k.clear := funext fun _ => by simp only [Core.clear, h.len]
theorem Like.trans {k' k''} (h : Like k k') (h' : Like k' k'') : Like k k'' :=
  ⟨h'.p.trans h.p, h'.limits.trans h.limits, h'.gates.trans h.gates, h'.len.trans h.len, h'.spend.trans h.spend, h'.v.trans h.v,
    fun a => ⟨(h'.mind a).1.trans (h.mind a).1, (h'.mind a).2.trans (h.mind a).2⟩⟩

/-- The view holds the five first replies, and goes on as the steps on the attempts l from gate g on, after the replies loc. -/
def Tails (t : List ℕ) (k : Core) (v : List Reply) (l : List ℕ) (g : ℕ) (loc : List Reply) : Prop := ∃ x φ x' φ' rest,
  v = .tops k.tops :: .shifts x :: .marks φ :: .shifts x' :: .marks φ' :: rest ∧
    ∀ u, k.tailOf t (k.clear [φ, φ']) 0 (rest ++ u) = k.tailOf t l g (loc ++ u)
theorem Tails.like {k' l g loc} (h : Tails t k v l g loc) (e : Like k k') : Tails t k' v l g loc := by
  simpa only [Tails, e.tops, e.tailOf, e.clear] using h
theorem Tails.append {l g loc} (h : Tails t k v l g loc) (w) : Tails t k (v ++ w) l g (loc ++ w) := by
  obtain ⟨x, φ, x', φ', rest, rfl, h⟩ := h
  exact ⟨x, φ, x', φ', rest ++ w, rfl, fun u => by simpa only [List.append_assoc] using h (w ++ u)⟩
theorem Tails.moves {l g loc l' g'} (h : Tails t k v l g loc) (e : ∀ u, k.tailOf t l g (loc ++ u) = k.tailOf t l' g' u) :
    Tails t k v l' g' [] := by
  obtain ⟨x, φ, x', φ', rest, rfl, h⟩ := h
  exact ⟨x, φ, x', φ', rest, rfl, fun u => (h u).trans (e u)⟩
theorem late_iff {due} : k.Late t due v ↔ ∃ more loc, Tails t k v (k.current :: more) (k.begun - 1) loc ∧ k.alive = k.current :: more ∧
    0 < k.begun ∧ k.begun ≤ k.gates ∧ k.Phase t due more loc := by
  constructor
  · rintro ⟨x, φ, x', φ', rest, more, loc, e, a, b, c, d, f⟩; exact ⟨more, loc, ⟨x, φ, x', φ', rest, e, d⟩, a, b, c, f⟩
  · rintro ⟨more, loc, ⟨x, φ, x', φ', rest, e, d⟩, a, b, c, f⟩; exact ⟨x, φ, x', φ', rest, more, loc, e, a, b, c, d, f⟩
theorem Tails.stop {l g} (h : Tails t k v l g []) (hs : l = [] ∨ k.gates ≤ g) {r : RunReq k.p.model.N}
    (h1 : r.attempts.length = k.minds.length) (h2 : r.gates.length = k.gates) : ExactSeeds.step k.p.model r (k.es t) v = .stop := by
  obtain ⟨x, φ, x', φ', rest, rfl, h⟩ := h
  have := h []
  simp only [List.append_nil] at this
  rw [step_late h1 h2, this]
  rcases hs with rfl | hs
  · rfl
  · exact tail_gates _ hs

variable [X : Engine]
/-- The outcome of a step that goes on from the view v. -/
def Goes (t : List ℕ) (k k' : Core) (v : List Reply) : Prop := Like k k' ∧ ∀ due, k'.At t due (v ++ k'.lead due) ∧ k'.stage ≠ .top

theorem first_check {s a s' more} (h : after 1 s = some (a, s')) (hT : Tails t s.core v (s.current :: more) (s.begun - 1) [])
    (ha : s.core.alive = s.current :: more) (b0 : 0 < s.begun) (b1 : s.begun ≤ s.gates) : Goes t s.core s'.core v := by
  rcases after_core h with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, fun due => ⟨?_, by simp [past]⟩⟩
  · exact late_iff.2 ⟨more, _, hT.append _, ha, b0, b1, List.nil_append _⟩
  · exact late_iff.2 ⟨more, _, hT.append _, ha, b0, b1, List.nil_append _⟩

/-- Check 1 on the next living attempt, or the stop. -/
theorem next_check {s b s1} (h : begin s = some (b, s1)) (hT : Tails t s.core v s.core.alive s.begun []) (b1 : s.begun ≤ s.gates) :
    (b = false ∧ s1 = s ∧ (s.core.alive = [] ∨ s.gates ≤ s.begun)) ∨
      (b = true ∧ ∀ a s', after 1 s1 = some (a, s') → Goes t s.core s'.core v) := by
  rcases begin_core h with ⟨rfl, rfl, e⟩ | ⟨rfl, a, more, c, ha, ne, e⟩
  · exact .inl ⟨rfl, rfl, e.imp id fun e => e.ge⟩
  · refine .inr ⟨rfl, fun _ s' h' => ?_⟩
    have l : Like s.core s1.core := by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    have c1 : s1.current = a := congrArg Core.current e
    have c2 : s1.begun = s.begun + 1 := congrArg Core.begun e
    have c3 : s1.gates = s.gates := congrArg Core.gates e
    have c4 : s1.core.alive = s.core.alive := by rw [e]; rfl
    have := first_check (t := t) (v := v) (more := more) h' (by rw [c1, c2, ← ha]; exact hT.like l) (by rw [c4, c1, ha]) (by omega) (by omega)
    exact ⟨l.trans this.1, this.2⟩

/-- The present attempt closes at the count. -/
theorem passes_on {s n b s' more} {goes : Prop} (h : counted goes n s = some (b, s')) (no : ¬ goes) (ha : s.core.alive = s.current :: more)
    (hT : Tails t s.core v more s.begun []) (b1 : s.begun ≤ s.gates) :
    (b = true → Goes t s.core s'.core v) ∧ (b = false → Like s.core s'.core ∧ (more = [] ∨ s.gates ≤ s.begun)) := by
  simp only [counted, if_neg no, run_bind, run_get, run_attempt, setTry, run_modify] at h
  obtain ⟨_, _, e, _, _, ⟨hc, e1⟩, _, _, e2, b', s2, h2, h3⟩ := h
  cases e; cases e1; cases e2
  set s1 : Script := { s with tries := s.tries.set s.current { s.tries[s.current] with alive := false } }
  have get : ∀ a : ℕ, s1.core.minds[a]! = { s.core.minds[a]! with alive := s.core.minds[a]!.alive && a ≠ s.current } := fun a => by
    simp only [mind_get, s1]
    by_cases e : a = s.current
    · subst e; simp [hc, Try.mind]
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), e, Try.mind]
  have l : Like s.core s1.core := ⟨rfl, rfl, rfl, by simp [s1, Script.core], rfl, rfl, fun a => by simp only [get, and_self]⟩
  have al : s1.core.alive = more := by
    have nd : s.core.alive.Nodup := List.nodup_range.filter _
    have : s1.core.alive = s.core.alive.filter (· ≠ s.current) := by
      simp only [Core.alive, get, l.len, List.filter_filter, Bool.and_comm]
    rw [this, ha, List.filter_cons_of_neg (by simp), List.filter_eq_self]
    rw [ha] at nd
    intro a h
    simpa using fun e : a = s.current => (List.nodup_cons.1 nd).1 (e ▸ h)
  rcases next_check (t := t) (v := v) h2 (by rw [al]; exact hT.like l) b1 with ⟨rfl, rfl, e⟩ | ⟨rfl, g⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj h3)
    rw [← e1, ← e2]; exact ⟨by simp, fun _ => ⟨l, al ▸ e⟩⟩
  · obtain ⟨_, _, h4, e⟩ := run_bind.1 h3
    cases e
    exact ⟨fun _ => ⟨l.trans (g _ _ h4).1, (g _ _ h4).2⟩, by simp⟩

theorem goes_on {s n b s'} {goes : Prop} (h : counted goes n s = some (b, s')) (yes : goes) : b = true ∧ ∃ c,
    s'.core = { s.core with check := some c, stage := .check n } ∨ s'.core = { s.core with check := some c, stage := past n s.count } := by
  simp only [counted, if_pos yes, run_bind, run_pure] at h
  obtain ⟨_, s1, h1, _, s2, h2, e⟩ := h
  cases e
  obtain ⟨c, hc⟩ := checks_core h1
  have : s1.count = s.count := congrArg Core.count hc
  exact ⟨rfl, c, (after_core h2).imp (fun e => by rw [e.2, hc]) fun e => by rw [e.2, hc, this]⟩

omit X in
/-- After check 2. -/
theorem past_second {more due} (hp : k.p.Valid) (hw : Residues 16 1536 k.minds[k.current]!.w1) (c : k.Counted t)
    (hg : k.begun - 1 < k.gates) :
    Core.Phase t { k with stage := past 2 k.count } due more (pre k.short ++ [.low (vector q 6 k.v), .pass]) ∧
      Core.lead { k with stage := past 2 k.count } due = [.pass] ∧ past 2 k.count ≠ .top ∧
      ∀ v, Core.At t { k with stage := past 2 k.count } due v = Core.Late t { k with stage := past 2 k.count } due v := by
  obtain ⟨n1, ⟨n2, n3⟩ | ⟨n2, n3⟩⟩ := counted_cases hp hw c
  · have : past 2 k.count = .release := by rw [n3]; rfl
    rw [this]; exact ⟨tail_decided hg n1 n2, rfl, by simp, fun _ => rfl⟩
  · have : past 2 k.count = .band := by rw [n3]; rfl
    rw [this]; exact ⟨⟨rfl, c, _, _, n3⟩, rfl, by simp, fun _ => rfl⟩

end Refine.Yedoma.Sign.Model
