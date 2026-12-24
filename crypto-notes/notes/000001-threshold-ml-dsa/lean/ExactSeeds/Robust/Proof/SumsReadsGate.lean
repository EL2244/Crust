import ExactSeeds.Robust.Proof.Sched
import ExactSeeds.Robust.Proof.RulesStep
import ExactSeeds.Robust.Proof.SumsReads
/-! The positions that a view reads lie among its attempts, and each row that reads a gate reads one of its request. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Congr
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a g n : ℕ} {k : Check} {c : Rg} {x : X.G.Test}
  {r : Request X.Γ} {l : List (Refusal X.Γ)}

/-! ## Positions -/

theorem grown_next (h : X.Grown u) (t : X.Takes u e y) : X.Grown (X.next u e y) :=
  let ⟨u₀, i, w⟩ := h; ⟨u₀, i, w.tail ⟨e, y, t, rfl⟩⟩
theorem audit_step (q : u.task = .audit l) : u.step X.t = .levels 0 0 ∨ u.step X.t = .commit .first 0 0 ∨
    u.step X.t = .reveal .first 0 0 ∨ u.step X.t = .stop := by
  unfold Sight.step
  rw [q]
  rcases u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp
/-- An audit starts from entries that paths from first views of runs leave. -/
theorem audit_start (h : X.Grown u) (q : u.task = .audit l) : ∃ z zs g, l = (z :: zs).map (·.1) ∧ X.After (auditing X.t z zs g) u ∧
    ∀ w ∈ z :: zs, ∃ u₀ u' e y, X.Opening u₀ ∧ X.After u₀ u' ∧ X.Takes u' e y ∧ X.Shuts u' e y w := by
  obtain ⟨u₀, ⟨m, r, L, -, -, i⟩ | ⟨z, zs, g, rfl, -, w⟩, p⟩ := h
  · rw [after_task p, i] at q
    cases q
  · rw [after_task p] at q
    exact ⟨z, zs, g, (Task.audit.inj q).symm, p, w⟩
theorem spot_lt (h : X.Grown u) (q : spot (u.step X.t) = some (a, g)) : a < u.count := by
  rcases s : u.task with ⟨r, L⟩ | l
  · have i : u.key = .inl r := by simp only [Sight.key, s]
    rw [h.step i] at q
    obtain ⟨_, _, _, _, _, _, -, -, b, -⟩ := step_tail q
    simpa only [Sight.count, i, Sum.elim_inl] using b
  · obtain ⟨z, zs, _, rfl, -⟩ := audit_start h s
    have : a = 0 := by rcases audit_step s with i | i | i | i <;> rw [i] at q <;> simp_all [spot]
    simp [Sight.count, Sight.key, s, this]
theorem one_lt (q : u.mode = .one) : 0 < u.count := by
  unfold Sight.mode at q
  rcases s : u.task with ⟨r, L⟩ | l <;> simp only [s] at q
  · split_ifs at q with i
    simp [Sight.count, Sight.key, s, i]
  · cases q
theorem clock_lt (h : X.Grown u) (q : u.clock X.t = some (a, n)) : a < u.count := by
  unfold Sight.clock at q
  split at q
  · split_ifs at q with i
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj q)
    exact one_lt i
  · rename_i b g i
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj q)
    exact spot_lt h (g := g) (by rw [i]; rfl)
  · cases q
theorem clock_folding (q : u.clock X.t = some (a, n)) : u.folding X.t = u.test .first a := by simp [Sight.folding, q]
theorem level_clock (q : u.level X.t c = some (a, n)) : c ≠ .long ∧ ∃ i, u.clock X.t = some (a, i) := by
  unfold Sight.level at q
  rcases k : u.clock X.t with _ | ⟨b, i⟩
  · simp [k] at q
  · simp only [k, Option.bind_some] at q
    split_ifs at q with f
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj q)
    exact ⟨f.1.2.1, i, rfl⟩

/-! ## Gates -/

/-- The gates that a view may read for the attempt at position `a`. -/
def gates (u : X.G.Sight) (a : ℕ) : List Name := u.key.elim (·.gates) fun l => (l[a]?.map (·.req.gates)).getD []
/-- The gate that the view holds for the attempt is one of these. -/
def Noted (u : X.G.Sight) (a : ℕ) : Prop := (u.seen a).gate ∈ gates u a
theorem step_noted (h : X.Grown u) (p : u.step X.t = .low a g ∨ (∃ D, u.step X.t = .band a g D) ∨
    u.step X.t = .commit .second a g ∨ u.step X.t = .commit .third a g) : Noted u a := by
  rcases s : u.task with ⟨r, L⟩ | l
  · have i : u.key = .inl r := by simp only [Sight.key, s]
    simpa only [Noted, gates, i, Sum.elim_inl] using List.mem_of_getElem? (h.gate i p)
  · rcases audit_step s with i | i | i | i <;> simp [i] at p
theorem holds_noted (h : X.Grown u) : ∀ {c : Rg} {w : Place X.Γ.σ c}, u.Holds X.t a (.plain c w) → Gated c w → Noted u a
  | .two, _, _, g => g.elim
  | .short, _, _, g => g.elim
  | .long, .release _, _, g => g.elim
  | .long, .low _, ⟨_, q⟩, _ => step_noted h (.inl q)
  | .long, .band _, ⟨_, D, q, _⟩, _ => step_noted h (.inr (.inl ⟨D, q⟩))
/-- Only the checks after Low and after Band cover a place that reads the gate. -/
theorem gated_check {short : Bool} : ∀ {c : Rg} {w : Place X.Γ.σ c}, Covers short k c w → Gated c w → k = .second ∨ k = .third
  | .two, _, _, g => g.elim
  | .short, _, _, g => g.elim
  | .long, .release _, _, g => g.elim
  | .long, .low _, w, _ => by cases k <;> simp_all [Covers]
  | .long, .band _, w, _ => by cases k <;> simp_all [Covers]
/-- A gate changes only as Low starts on its attempt. -/
theorem arm_gate {Γ : Profile} {G : Engine Γ} (t : Vec 6 Fq) (u : G.Sight) (y : G.Dg × G.Coins) (a : ℕ) :
    ((u.arm t y).seen a).gate = (u.seen a).gate ∨ ∃ g r L, u.task = .run r L ∧ (u.arm t y).step t = .low a g := by
  have e : ((u.arm t y).seen a).gate = match (u.arm t y).step t, u.task with
    | .low a' g, .run r _ => if a = a' then r.gates.getD g default else (u.seen a).gate
    | _, _ => (u.seen a).gate := rfl
  rw [e]
  split
  · rename_i b g r L i j
    split_ifs with o
    · exact .inr ⟨g, r, L, j, o ▸ i⟩
    · exact .inl rfl
  · exact .inl rfl
theorem gate_cases : ((X.next u e y).seen a).gate = (u.seen a).gate ∨
    ∃ g r L, u.task = .run r L ∧ (X.next u e y).step X.t = .low a g := arm_gate X.t _ y a
theorem audit_gate (p : X.After u v) (q : u.task = .audit l) : (v.seen a).gate = (u.seen a).gate := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    obtain ⟨e, y, -, rfl⟩ := s
    rcases gate_cases with i | ⟨_, _, _, i, -⟩
    · exact i.trans ih
    · rw [after_task p, q] at i
      cases i
/-- The step at a view is the same under the challenges of the next view. -/
theorem step_next (h : X.Grown u) (t : X.Takes u e y) (q : u.key = .inl r) :
    r.step ((X.next u e y).hints X.t) u.view = u.step X.t := by
  have p : X.After u (X.next u e y) := .single ⟨e, y, t, rfl⟩
  rw [h.step q, stepAt]
  rcases s : u.view with _ | ⟨b, w⟩
  · exact (step_top.2 rfl).trans (step_top.2 rfl).symm
  · obtain ⟨w', o⟩ := after_view p
    have i : (X.next u e y).hints X.t = hintOf X.H X.pk r (b :: w).head? := funext fun a => by
      have := (Prod.ext_iff.1 ((grown_next h t).chal ((after_key p).1.trans q) a)).2
      simp only [← o, s, List.cons_append, List.head?_cons] at this
      simp only [Sight.hints, hintOf, List.head?_cons, this]
    rw [i]
/-- An attempt that closes at the count or at Band holds a gate of its request. -/
theorem shut_noted (h : X.Grown u) (t : X.Takes u e y) {z : X.Shut} (q : X.Shuts u e y z) {w} (o : z.1.Left c w) (d : Gated c w) :
    z.2.2.gate ∈ z.1.req.gates := by
  obtain ⟨r, a, i, -, -, f, rfl⟩ := q
  have p : X.After u (X.next u e y) := .single ⟨e, y, t, rfl⟩
  have key (n : Noted u a) : ((X.next u e y).seen a).gate ∈ r.gates := by
    rcases gate_cases (u := u) (e := e) (y := y) (a := a) with j | ⟨g, _, _, -, j⟩
    · simpa only [j, Noted, gates, i, Sum.elim_inl] using n
    · simpa only [Noted, gates, (after_key p).1, i, Sum.elim_inl] using step_noted (grown_next h t) (.inl j)
  refine key ?_
  unfold Request.Refuses at f
  rw [step_next h t i] at f
  split at f
  · rename_i j
    simp only [Refusal.Left, List.getLast?_concat, j] at o
    split_ifs at o
    · match c, w, o, d with
      | .two, _, _, d | .short, _, _, d => exact d.elim
      | .long, _, o, _ => exact o.elim
    · rcases gated_check o d with j | j <;> cases j
  · rename_i j _
    exact f.1 ▸ step_noted h (.inl j)
  · rename_i j _
    exact f.1 ▸ step_noted h (.inr (.inl ⟨_, j⟩))
  · exact f.elim
theorem audit_noted (h : X.Grown u) (q : u.task = .audit l) {z} (p : l[a]? = some z) {w} (o : z.Left c w) (d : Gated c w) : Noted u a := by
  obtain ⟨z₀, zs, g, rfl, s, f⟩ := audit_start h q
  rw [List.getElem?_map] at p
  obtain ⟨z', p', rfl⟩ := Option.map_eq_some_iff.1 p
  obtain ⟨u₀, u', e, y, i, s', t, b⟩ := f z' (List.mem_of_getElem? p')
  have j : (u.seen a).gate = z'.2.2.gate := by
    have : ((auditing X.t z₀ zs g).seen a).gate = ((z₀ :: zs).getD a z₀).2.2.gate :=
      (arm_gate X.t _ g a).resolve_right fun ⟨_, _, _, i, _⟩ => by cases i
    rw [audit_gate s rfl, this, List.getD_eq_getElem?_getD, p', Option.getD_some]
  have := shut_noted ⟨u₀, .inl i, s'⟩ t b o d
  simpa only [Noted, gates, Sight.key, q, Sum.elim_inr, List.getElem?_map, p', Option.map_some, Option.getD_some, j] using this
/-- The test of a commit is on a position of the view, and in a run its rows read a gate of the request only. -/
theorem check_cases (h : X.Grown u) (q : u.check X.t = some x) : ∃ k a, x = u.test k a ∧ a < u.count ∧
    (k = .second ∨ k = .third → Noted u a) := by
  unfold Sight.check at q
  split at q
  · rename_i k a g i
    refine ⟨k, a, (Option.some.inj q).symm, spot_lt h (g := g) (by rw [i]; rfl), ?_⟩
    rintro (rfl | rfl)
    exacts [step_noted h (.inr (.inr (.inl i))), step_noted h (.inr (.inr (.inr i)))]
  · split_ifs at q with i
    exact ⟨.early, 0, (Option.some.inj q).symm, one_lt i.2, by simp⟩
  · cases q
end ExactSeeds.Robust.Proof.Setup.Congr
