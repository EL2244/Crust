import Gyre.Keyed.Proof.Reader
/-! # The invariant of the parties' state, the signed texts and the values that honest code has read -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical
variable {p : Setup} {π : Primitives} {τ : Type} {z : Seeds p.N π} (ρ : Reader z τ) (enc : Text p π → Bytes)

/-- The wire of dealer `i` to `l` carries the key `k`, on the link if `l` is honest. -/
def Carries (t : τ) (sid : Batch p π) (i l : Party p) (k : Key) (w : Wire p π) : Prop :=
  ρ.Val t (.kappa k sid i l) w.kappa ∧ (l ∉ p.C → w.spare = false ∧ ∃ K m : Key, uniformKey p.C True z l w.ct = some K ∧
    ρ.Val t (.mask false K w.ct sid i l w.kappa) m ∧ w.c = k + m)
/-- What holds of process `n`. -/
structure Fine (s : State p π) (t : τ) (n : ℕ) (x : Proc p π) : Prop where
  honest : x.party ∉ p.C
  small : n < p.procs
  idle : x.members = none → x.own = none ∧ x.script = none ∧ x.said = [] ∧ ∀ i, x.keys i = none
  dealt : ∀ M ∈ x.members, M.1 x.party = some n ∧ ∃ h ∈ x.own, ∀ l,
    ((M.1 l).isSome ∧ l ≠ x.party ↔ (h.wires l).isSome) ∧ ∀ w ∈ h.wires l, Carries ρ t (x.job, M.1) x.party l (x.out l) w
  objected : ∀ i ∈ x.objected, i ∈ p.C
  keys : ∀ M ∈ x.members, ∀ i ∉ p.C, ∀ k ∈ x.keys i, ∃ y ∈ s.dealer (x.job, M.1) i, k = y.2.out x.party
  script : ∀ V ∈ x.script, ∀ i ∈ V.D, (x.keys i).isSome ∨ i = x.party
/-- A signed text has its source. -/
def Sourced (s : State p π) (i : Party p) : Text p π → Prop
  | .hello n job e => ∃ x ∈ s.procs[n]?, x.party = i ∧ x.job = job ∧ x.spare.1 = e
  | .head sid h => ∃ y ∈ s.dealer sid i, y.2.own = some h
  | .objection j => j ∈ p.C
  | .claim sid c => ∃ y ∈ s.dealer sid i, c ∈ y.2.said
structure Good (s : State p π) (t : τ) : Prop where
  procs : ∀ n x, s.procs[n]? = some x → Fine ρ s t n x
  signed : ∀ i m, ρ.Signed t i (enc m) → Sourced s i m
/-- Processes stay, with the parts that dealing has set. -/
def State.Later (s s' : State p π) : Prop := ∀ (n : ℕ) (x : Proc p π), s.procs[n]? = some x → ∃ y : Proc p π, s'.procs[n]? = some y ∧ y.party = x.party ∧
  y.job = x.job ∧ y.spare = x.spare ∧ (∀ c ∈ x.said, c ∈ y.said) ∧
  (x.members.isSome → y.members = x.members ∧ y.out = x.out ∧ y.own = x.own)

variable {ρ enc}
theorem State.dealer_iff {s : State p π} {sid i n x} : s.dealer sid i = some (n, x) ↔ sid.2 i = some n ∧ s.procs[n]? = some x ∧
    x.party = i ∧ x.job = sid.1 ∧ x.members.map (·.1) = some sid.2 := by
  simp only [State.dealer, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨m, h1, y, ⟨h2, h3⟩, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨n, h1, x, ⟨h2, h3⟩, rfl, rfl⟩
theorem State.Later.dealer {s s' : State p π} (h : s.Later s') {sid i y} (hy : y ∈ s.dealer sid i) :
    ∃ y' ∈ s'.dealer sid i, y'.1 = y.1 ∧ y'.2.out = y.2.out ∧ y'.2.own = y.2.own ∧ ∀ c ∈ y.2.said, c ∈ y'.2.said := by
  obtain ⟨n, x⟩ := y
  obtain ⟨h1, h2, h3, h4, h5⟩ := State.dealer_iff.1 hy
  obtain ⟨y, e, a, b, -, c, d⟩ := h n x h2
  obtain ⟨d1, d2, d3⟩ := d (by cases hm : x.members <;> simp_all)
  exact ⟨(n, y), State.dealer_iff.2 ⟨h1, e, a ▸ h3, b ▸ h4, d1 ▸ h5⟩, rfl, d2, d3, c⟩
theorem Sourced.later {s s' : State p π} (h : s.Later s') {i m} (e : Sourced s i m) : Sourced s' i m := by
  cases m with
  | hello n job k =>
    obtain ⟨x, h1, h2, h3, h4⟩ := e
    obtain ⟨y, e, a, b, c, -⟩ := h n x h1
    exact ⟨y, e, a ▸ h2, b ▸ h3, c ▸ h4⟩
  | head sid k => obtain ⟨y, h1, h2⟩ := e; obtain ⟨y', a, -, -, b, -⟩ := h.dealer h1; exact ⟨y', a, b ▸ h2⟩
  | objection j => exact e
  | claim sid c => obtain ⟨y, h1, h2⟩ := e; obtain ⟨y', a, -, -, -, b⟩ := h.dealer h1; exact ⟨y', a, b c h2⟩
theorem Carries.le {t t' : τ} (h : ρ.Le t t') {sid i l k w} (c : Carries ρ t sid i l k w) : Carries ρ t' sid i l k w :=
  ⟨h.1 _ _ c.1, fun hl => let ⟨a, K, m, b, d, e⟩ := c.2 hl; ⟨a, K, m, b, h.1 _ _ d, e⟩⟩
theorem Fine.later {s s' : State p π} {t t' : τ} (h : s.Later s') (l : ρ.Le t t') {n x} (f : Fine ρ s t n x) : Fine ρ s' t' n x :=
  { f with
    dealt := fun M hM => let ⟨a, k, b, c⟩ := f.dealt M hM; ⟨a, k, b, fun j => ⟨(c j).1, fun w hw => ((c j).2 w hw).le l⟩⟩
    keys := fun M hM i hi k hk => by
      obtain ⟨y, a, b⟩ := f.keys M hM i hi k hk
      obtain ⟨y', c, -, d, -⟩ := h.dealer a
      exact ⟨y', c, d ▸ b⟩ }
theorem later_set {s s' : State p π} {n x y} (hx : s.procs[n]? = some x) (e : s'.procs = s.procs.set n y)
    (k : y.party = x.party ∧ y.job = x.job ∧ y.spare = x.spare ∧ (∀ c ∈ x.said, c ∈ y.said) ∧
      (x.members.isSome → y.members = x.members ∧ y.out = x.out ∧ y.own = x.own)) : s.Later s' := fun m w hw => by
  by_cases h : n = m
  · subst h
    obtain rfl : x = w := by simpa [hx] using hw
    exact ⟨y, by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], k⟩
  · exact ⟨w, by rw [e, List.getElem?_set_ne h, hw], rfl, rfl, rfl, fun _ h => h, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem later_same {s s' : State p π} (e : s'.procs = s.procs) : s.Later s' := fun _ w hw =>
  ⟨w, e ▸ hw, rfl, rfl, rfl, fun _ h => h, fun _ => ⟨rfl, rfl, rfl⟩⟩
/-- The invariant after one process has changed. -/
theorem Good.set {s s' : State p π} {t t' : τ} (g : Good ρ enc s t) (l : ρ.Le t t') {n x y} (hx : s.procs[n]? = some x)
    (e : s'.procs = s.procs.set n y) (later : s.Later s') (f : Fine ρ s' t' n y)
    (new : ∀ i m, ρ.Signed t' i (enc m) → ρ.Signed t i (enc m) ∨ Sourced s' i m) : Good ρ enc s' t' := by
  refine ⟨fun m w hw => ?_, fun i m h => (new i m h).elim (fun h => (g.signed i m h).later later) id⟩
  by_cases h : n = m
  · subst h
    rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hw
    cases hw; exact f
  · rw [e, List.getElem?_set_ne h] at hw
    exact (g.procs m w hw).later later l
theorem Good.same {s s' : State p π} {t t' : τ} (g : Good ρ enc s t) (l : ρ.Le t t') (e : s'.procs = s.procs)
    (new : ∀ i m, ρ.Signed t' i (enc m) → ρ.Signed t i (enc m) ∨ Sourced s' i m) : Good ρ enc s' t' :=
  ⟨fun m w hw => (g.procs m w (e ▸ hw)).later (later_same e) l,
    fun i m h => (new i m h).elim (fun h => (g.signed i m h).later (later_same e)) id⟩

def unmaskAt (x : Proc p π) (sid : Batch p π) (i : Party p) (κ : Digest) (spare : Bool) (a : π.kem.CT × Key) : Code p π (Option Key) := do
  let K ← if spare then pure (π.opens x.spare.2 a.1) else use (.decaps x.party a.1)
  let k : Key := a.2 - (← ask (.mask spare K a.1 sid i x.party κ))
  pure (if (← ask (.kappa k sid i x.party)) = κ then some k else none)
theorem unmask_eq (x : Proc p π) (sid i w a) : unmask x sid i w a = unmaskAt x sid i w.kappa
    (w.spare ∨ (i ∈ x.objected ∧ a.isSome)) (if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)) := rfl
theorem unmask_link {x : Proc p π} {sid i w} (a) (ho : i ∉ x.objected) (hs : w.spare = false) :
    unmask x sid i w a = unmaskAt x sid i w.kappa false (w.ct, w.c) := by simp [unmask_eq, ho, hs]
/-- On an honest dealer's wire, an honest member unmasks the dealer's key. -/
theorem unmask_true {x : Proc p π} {sid i w a k t r t'} (hj : x.party ∉ p.C) (ho : i ∉ x.objected)
    (c : Carries ρ t sid i x.party k w) (h : ρ.Runs (unmask x sid i w a) t r t') : r = some k := by
  obtain ⟨hs, K, m, hK, hm, hc⟩ := c.2 hj
  rw [unmask_link a ho hs] at h
  simp only [unmaskAt, Bool.false_eq_true, if_false] at h
  obtain ⟨K', u, h1, h⟩ := h.bind
  obtain ⟨m', u', h2, h⟩ := h.bind
  obtain ⟨κ, u'', h3, h⟩ := h.bind
  obtain rfl : K' = K := h1.use (P := fun r => r.1 = K) (by simp only [service, serveWith, if_neg hj, hK]; rfl)
  obtain rfl : m' = m := (h2.ask (x := .mask ..) trivial).2 _ (h1.le.1 _ _ hm)
  have e : w.c - m' = k := by rw [hc]; simp
  rw [e] at h3 h
  rw [(h3.ask (x := .kappa ..) trivial).2 _ ((h1.le.trans h2.le).1 _ _ c.1)] at h
  simpa using h.pure.1
end Gyre.Keyed
