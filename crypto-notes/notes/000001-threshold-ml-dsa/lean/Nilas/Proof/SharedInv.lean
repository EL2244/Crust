import Nilas.Proof.SharedBase
/-! # The common game's state as a function of the reduction's state and of Nilas's game -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n : ℕ}

def runsOf (g : State P I) (i : ℕ) : List (Run I.PK P.b) :=
  (List.range g.next).filterMap fun ℓ => (g.runs ℓ).filter (·.p = i)
def put (g : State P I) (ℓ : ℕ) (r : Run I.PK P.b) : State P I := { g with runs := update g.runs ℓ (some r) }
/-- Some run is on the list `L` and holds the hash `h`. -/
def Listed (g : State P I) (L : Committee I.PK) (h : Dig) : Prop := ∃ ℓ r, g.runs ℓ = some r ∧ r.L = L ∧ r.h = h
/-- The entry `e` of Nilas's log comes from the request that machine `x.1` approved in the run `x.2`. -/
def Entry (w : Threshold.Log (scheme P I n)) (g : State P I) (e : ℕ × Vouch × Bytes) (x : Fin n × ℕ) : Prop :=
  e.1 = x.1 ∧ ∃ L m, Listed g L e.2.1.h ∧ (w.Started x.1 x.2 (.sign (request I n L m)) ∧ Revealed w x.1 x.2) ∧
    e.2.1 = ⟨e.2.1.h, m.S, m.pk, m.terms⟩ ∧ e.2.2 = formatted m.ctx m.M ∧ m.ctx.length ≤ 255
variable (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat) (keys : Fin n → I.PK × I.SK)
def mach (books : Fin n → Book I n) (g : State P I) (i : Fin n) : Machine P I n := ⟨a, keys i, runsOf g i, books i⟩
structure Inv (s : Relay P I n) (g : State P I) : Prop where
  pub : s.log.pub = (a, (List.ofFn keys).map (·.1))
  keys : g.keys = List.ofFn keys
  next : s.next = g.next
  shown : ∀ ℓ, s.shown ℓ = (g.runs ℓ).map blank
  runs : ∀ ℓ r, g.runs ℓ = some r → ℓ < g.next ∧ r.h = γ (.list r.L)
  corrupt : ∀ i : Fin n, s.log.Corrupt i ↔ i.val ∈ g.corrupt
  asked : ∀ i run q, (s.books i).asked run = some q → s.log.Started i run (.sign q)
  used : ∃ u : List (Fin n × ℕ), u.Nodup ∧ List.Forall₂ (Entry s.log g) g.log u ∧
    ∀ x ∈ u, (s.books x.1).asked x.2 = none ∧ ∃ t, s.log.Started x.1 x.2 t
variable {γ a keys} {s : Relay P I n} {g : State P I}

theorem started_add {w : Threshold.Log (scheme P I n)} {i run t} (h : w.Started i run t) (e) : (w.add e).Started i run t :=
  let ⟨o, y, m⟩ := h; ⟨o, y, List.mem_cons_of_mem _ m⟩
theorem Entry.mono {w : Threshold.Log (scheme P I n)} {g g' : State P I} (ev) (hL : ∀ L h, Listed g L h → Listed g' L h) {e x}
    (h : Entry w g e x) : Entry (w.add ev) g' e x :=
  let ⟨h1, L, m, h2, h3, h4⟩ := h; ⟨h1, L, m, hL _ _ h2, ⟨started_add h3.1 _,
    let ⟨k, c, s, d, t, o, y, z⟩ := h3.2; ⟨k, c, s, d, t, o, y, List.mem_cons_of_mem _ z⟩⟩, h4⟩
theorem corrupt_step (w : Threshold.Log (scheme P I n)) (i j run x o y) : (w.add (.step j run x o y)).Corrupt i ↔ w.Corrupt i := by
  simp [Threshold.Log.Corrupt, Threshold.Log.add]
/-- A step that changes runs alone. -/
theorem Inv.add (h : Inv γ a keys s g) (i run x o y) {N shown runs}
    (hs : ∀ ℓ, shown ℓ = (runs ℓ).map blank) (hr : ∀ ℓ r, runs ℓ = some r → ℓ < N ∧ r.h = γ (.list r.L))
    (hL : ∀ L d, Listed g L d → Listed { g with runs := runs, next := N } L d) :
    Inv γ a keys ⟨s.log.add (.step i run x o y), s.books, N, shown⟩ { g with runs := runs, next := N } := by
  obtain ⟨u, nd, f, hu⟩ := h.used
  exact ⟨h.pub, h.keys, rfl, hs, hr, fun j => (corrupt_step ..).trans (h.corrupt j),
    fun j r q e => started_add (h.asked j r q e) _, u, nd, f.imp fun _ _ => Entry.mono _ hL,
    fun x hx => ⟨(hu x hx).1, (hu x hx).2.imp fun _ t => started_add t _⟩⟩
theorem Inv.same (h : Inv γ a keys s g) (i run x o y) : Inv γ a keys { s with log := s.log.add (.step i run x o y) } g := by
  have := h.add i run x o y h.shown h.runs fun _ _ l => l
  rwa [← h.next, show ({ g with runs := g.runs, next := s.next } : State P I) = g by rw [h.next]] at this
theorem listed_put {ℓ r r'} (e : g.runs ℓ = some r) (hL : r'.L = r.L) (hh : r'.h = r.h) (L d) (l : Listed g L d) :
    Listed (put g ℓ r') L d := by
  obtain ⟨j, t, e', h1, h2⟩ := l
  by_cases c : j = ℓ
  · subst c
    obtain rfl : t = r := Option.some.inj (e'.symm.trans e)
    exact ⟨j, r', update_self .., hL.trans h1, hh.trans h2⟩
  · exact ⟨j, t, (update_of_ne c ..).trans e', h1, h2⟩
/-- A step on one run, with the public part followed. -/
theorem Inv.put (h : Inv γ a keys s g) (i run x o y) {ℓ r r'} (e : g.runs ℓ = some r) (hL : r'.L = r.L) (hh : r'.h = r.h) :
    Inv γ a keys ⟨s.log.add (.step i run x o y), s.books, s.next, update s.shown ℓ (some (blank r'))⟩ (put g ℓ r') := by
  rw [h.next]
  refine h.add i run x o y (fun j => ?_) (fun j t ht => ?_) (listed_put e hL hh)
  · by_cases c : j = ℓ
    · subst c; simp
    · simp [update_of_ne c, h.shown]
  · by_cases c : j = ℓ
    · subst c
      obtain rfl : r' = t := by simpa using ht
      rw [hL, hh]; exact h.runs j r e
    · exact h.runs j t ((update_of_ne c ..).symm.trans ht)
theorem Inv.keep (h : Inv γ a keys s g) (i run x o y) {ℓ r r'} (e : g.runs ℓ = some r) (hb : blank r' = blank r) :
    Inv γ a keys { s with log := s.log.add (.step i run x o y) } (Shared.put g ℓ r') := by
  have := h.put i run x o y e (r' := r') (congrArg Run.L hb :) (congrArg Run.h hb :)
  rwa [hb, show update s.shown ℓ (some (blank r)) = s.shown from update_eq_self_iff.2 (by rw [h.shown, e]; rfl)] at this

/-! ## The numbers of a machine's keys -/
theorem Inv.number (h : Inv γ a keys s g) (i : Fin n) (k : ℕ) : s.number i k =
    ((List.range g.next).filter fun ℓ => ((g.runs ℓ).filter fun r => r.p = i.val).isSome)[k]? := by
  rw [Relay.number, h.next]
  congr 1
  refine List.filter_congr fun ℓ _ => ?_
  rw [h.shown]
  cases g.runs ℓ with
  | none => simp
  | some r => by_cases c : r.p = i <;> simp [Option.filter, c, blank]
theorem Inv.missing (h : Inv γ a keys s g) {i : Fin n} {k : ℕ} (e : s.number i k = none) : (runsOf g i)[k]? = none := by
  rw [runsOf, get_filterMap, ← h.number, e]; rfl
theorem Inv.found (h : Inv γ a keys s g) {i : Fin n} {k ℓ : ℕ} (e : s.number i k = some ℓ) :
    ∃ r, g.runs ℓ = some r ∧ r.p = i ∧ (runsOf g i)[k]? = some r ∧ ∀ r' : Run I.PK P.b, r'.p = r.p → ∀ books b,
      update (mach a keys books g) i ⟨a, keys i, (runsOf g i).set k r', b⟩ = mach a keys (update books i b) (Shared.put g ℓ r') := by
  have e' := (h.number i k).symm.trans e
  have m := (List.mem_filter.1 (List.mem_of_getElem? e')).2
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 m
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hr
  have hp : r.p = i := by simpa using h2
  refine ⟨r, h1, hp, by rw [runsOf, get_filterMap, e']; exact hr, fun r' hp' books b => funext fun j => ?_⟩
  by_cases c : j = i
  · subst c
    rw [update_self, mach, update_self]
    congr 1
    exact (filterMap_set List.nodup_range e' (fun t ht => by simp [Shared.put, update_of_ne ht])
      (by simp [Shared.put, Option.filter, hp', hp])).symm
  · rw [update_of_ne c, mach, mach, update_of_ne c]
    congr 1
    refine List.filterMap_congr fun t _ => ?_
    by_cases d : t = ℓ
    · subst d
      have : (i : ℕ) ≠ j := fun e => c (Fin.ext e.symm)
      simp [Shared.put, h1, Option.filter, hp', hp, this]
    · simp [Shared.put, update_of_ne d]
theorem mach_same (books : Fin n → Book I n) (g : State P I) (i : Fin n) :
    update (mach a keys books g) i (mach a keys books g i) = mach a keys books g := update_eq_self ..
theorem mach_book (books : Fin n → Book I n) (g : State P I) (i : Fin n) (b) :
    update (mach a keys books g) i ⟨a, keys i, runsOf g i, b⟩ = mach a keys (update books i b) g := by
  funext j
  by_cases c : j = i
  · subst c; simp [mach]
  · simp [mach, update_of_ne c]
theorem mach_fresh (g : State P I) (i : Fin n) {r : Run I.PK P.b} (hp : r.p = i) (books) :
    update (mach a keys books g) i ⟨a, keys i, runsOf g i ++ [r], books i⟩ =
      mach a keys books { g with runs := update g.runs g.next (.some r), next := g.next + 1 } := by
  have old (j : ℕ) : ((List.range g.next).filterMap fun ℓ => (update g.runs g.next (.some r) ℓ).filter (·.p = j)) = runsOf g j :=
    List.filterMap_congr fun t ht => by rw [update_of_ne (List.mem_range.1 ht).ne]
  funext j
  by_cases c : j = i
  · subst c
    rw [update_self, mach]
    congr 1
    show _ = ((List.range (g.next + 1)).filterMap _)
    rw [List.range_succ, List.filterMap_append, old]
    simp [List.filterMap_cons, Option.filter, hp]
  · rw [update_of_ne c, mach, mach]
    congr 1
    have : (i : ℕ) ≠ j := fun e => c (Fin.ext e.symm)
    show _ = ((List.range (g.next + 1)).filterMap _)
    rw [List.range_succ, List.filterMap_append, old]
    simp [hp, this]
end Nilas.Shared
