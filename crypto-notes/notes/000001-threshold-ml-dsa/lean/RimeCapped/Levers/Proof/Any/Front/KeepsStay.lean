import RimeCapped.Levers.Proof.Any.Front.KeepsNext
/-! # Any T of N: what stays of a record, and the counts -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
variable {G : Sharing} {m : Move G} {t t' : St G} {u u' v : Rec G} {h : ℕ}

/-- The record v' is a later form of v. -/
structure Stays (v v' : Rec G) : Prop where
  run : v'.run = v.run
  i : v'.i = v.i
  cm : v'.cm = v.cm
  le : v.passed ≤ v'.passed
  two : 2 ≤ v.passed → v'.vw = v.vw ∧ v'.S = v.S ∧ v'.list = v.list ∧ v'.sums = v.sums ∧ (v'.pk = v.pk ∧ v'.file = v.file) ∧ v'.first = v.first
  four : 4 ≤ v.passed → v' = { v with stage := v'.stage, passed := v'.passed, ready := v'.ready }
  five : v.passed = 5 → v'.passed = 5 ∧ v'.ready = v.ready
theorem Stays.refl (v : Rec G) : Stays v v := ⟨rfl, rfl, rfl, le_rfl, fun _ => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, fun _ => rfl, fun c => ⟨c, rfl⟩⟩
theorem Stays.last {v v' : Rec G} (s : Stays v v') (h4 : 4 ≤ v.passed) :
    v'.last = v.last ∧ v'.lows = v.lows ∧ v'.mu = v.mu ∧ v'.live = v.live ∧ v'.kept = v.kept ∧ v'.es = v.es := by
  rw [s.four h4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Each record has a later form. -/
def Later (t t' : St G) : Prop := ∀ v ∈ t.sessions, ∃ v' ∈ t'.sessions, Stays v v'
theorem Later.of_sub (e : ∀ v ∈ t.sessions, v ∈ t'.sessions) : Later t t' := fun v hv => ⟨v, e v hv, .refl v⟩
theorem Later.of_set (hu : t.sessions[h]? = some u) (e : t'.sessions = t.sessions.set h u') (s : Stays u u') : Later t t' := by
  intro v hv
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hv
  rw [e]
  by_cases c : h = n
  · subst c
    cases hu.symm.trans hn
    exact ⟨u', List.mem_set (List.getElem?_eq_some_iff.1 hu).1 _, s⟩
  · exact ⟨v, List.mem_of_getElem? (i := n) (by rwa [List.getElem?_set_ne c]), .refl v⟩
theorem Later.sound (L : Later t t') (o : t'.Sound) : t.Sound where
  cm u hu v hv e e' := by
    obtain ⟨u', hu', a⟩ := L u hu; obtain ⟨v', hv', b⟩ := L v hv
    rw [← a.run, ← b.run]; exact o.cm u' hu' v' hv' (by rw [a.i, b.i, e]) (by rw [a.cm, b.cm, e'])
  view u hu v hv c c' e := by
    obtain ⟨u', hu', a⟩ := L u hu; obtain ⟨v', hv', b⟩ := L v hv
    obtain ⟨a1, a2, a3, a4, ⟨a5, a6⟩, -⟩ := a.two c; obtain ⟨b1, b2, b3, b4, ⟨b5, b6⟩, -⟩ := b.two c'
    rw [← a2, ← a3, ← a4, ← a5, ← a6, ← b2, ← b3, ← b4, ← b5, ← b6]
    exact o.view u' hu' v' hv' (c.trans a.le) (c'.trans b.le) (by rw [a1, b1, e])
  last u hu v hv c c' e := by
    obtain ⟨u', hu', a⟩ := L u hu; obtain ⟨v', hv', b⟩ := L v hv
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a.last c; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b.last c'
    rw [← a2, ← a3, ← a4, ← a5, ← a6, ← b2, ← b3, ← b4, ← b5, ← b6, ← (a.two (by omega)).1, ← (b.two (by omega)).1]
    exact o.last u' hu' v' hv' (c.trans a.le) (c'.trans b.le) (by rw [a1, b1, e])

theorem St.Steady.passed (s : t.Steady) (hu : t.sessions[h]? = some u) {n : ℕ} (e : u.stage = n + 1) : u.passed = n + 1 := by
  have := s u (List.mem_of_getElem? hu); omega
theorem stays_lose (u : Rec G) : Stays u { u with stage := 0 } :=
  ⟨rfl, rfl, rfl, le_rfl, fun _ => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, fun _ => rfl, fun c => ⟨c, rfl⟩⟩
theorem stays_opened (p : u.passed = 1) {pk F S list sums vw sd y first} : Stays u (u.opened pk F S list sums vw sd y first) :=
  ⟨rfl, rfl, rfl, p.le.trans one_le_two, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
theorem stays_refined (p : u.passed = 2) {sds es lows r v vw} : Stays u (u.refined sds es lows r v vw) :=
  ⟨rfl, rfl, rfl, p.le.trans (Nat.le_succ 2), fun _ => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, fun _ => by omega, fun _ => by omega⟩
theorem stays_revealed (p : u.passed = 3) {mu live vw sd spare} : Stays u (u.revealed mu live vw sd spare) :=
  ⟨rfl, rfl, rfl, p.le.trans (Nat.le_succ 3), fun _ => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, fun _ => by omega, fun _ => by omega⟩
theorem stays_flagged (p : u.passed = 4) {r} : Stays u { u with stage := 5, passed := 5, ready := r } :=
  ⟨rfl, rfl, rfl, p.le.trans (Nat.le_succ 4), fun _ => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, fun _ => rfl, fun _ => by omega⟩
theorem Next.later (n : Next m t t') (s : t.Steady) : Later t t' := by
  cases n with
  | same | deal | name | answered => exact .of_sub fun _ c => c
  | commit i r => cases r; exacts [.of_sub fun _ c => c, .of_sub fun _ c => List.mem_append_left _ c]
  | lose h u hu => exact .of_set hu rfl (stays_lose u)
  | opened h u _ _ _ _ _ _ _ _ _ _ _ hu e => exact .of_set hu rfl (stays_opened (s.passed hu e))
  | refined h u _ _ _ _ _ _ _ hu e => exact .of_set hu rfl (stays_refined (s.passed hu e))
  | revealed h u _ _ _ _ _ _ _ _ _ _ hu e => exact .of_set hu rfl (stays_revealed (s.passed hu e))
  | flagged h u _ _ _ _ hu e => exact .of_set hu rfl (stays_flagged (s.passed hu e))
theorem Next.steady (n : Next m t t') (s : t.Steady) : t'.Steady := by
  have set {h u'} (c : u'.stage = 0 ∨ u'.stage = u'.passed) : ∀ v ∈ t.sessions.set h u', v.stage = 0 ∨ v.stage = v.passed :=
    fun v hv => (List.mem_or_eq_of_mem_set hv).elim (s v) (· ▸ c)
  cases n with
  | same | deal | name | answered => exact s
  | commit i r =>
    cases r
    · exact s
    · exact fun v hv => (List.mem_append.1 hv).elim (s v) fun c => List.mem_singleton.1 c ▸ .inr rfl
  | lose => exact set (.inl rfl)
  | opened | refined | revealed | flagged => exact set (.inr rfl)
theorem Next.count (n : Next m t t') : t'.count ≤ t.count + (!m.isOracle).toNat ∧ ((∀ i, m ≠ .commit i) → t'.count = t.count) := by
  cases n with
  | commit i r e => subst e; cases r <;> exact ⟨le_rfl, fun c => (c i rfl).elim⟩
  | _ => exact ⟨le_self_add, fun _ => rfl⟩

/-! ## The Signs that are left -/
theorem countP_set (p : Rec G → Bool) (hu : t.sessions[h]? = some u) (u' : Rec G) :
    (t.sessions.set h u').countP p + (p u).toNat = t.sessions.countP p + (p u').toNat := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  have := List.boole_getElem_le_countP (p := p) hl
  rw [List.countP_set hl]
  cases e : p t.sessions[h] <;> cases p u' <;> simp_all
theorem sum_att {b : Party G → Books G.ρ} {i : Party G} {x : Books G.ρ} (e : x.att = (b i).att) :
    ∑ l ∈ G.C.1ᶜ, (G.ρ.Qa - (update b i x l).att) = ∑ l ∈ G.C.1ᶜ, (G.ρ.Qa - (b l).att) := sum_congr rfl fun l _ => by
  by_cases c : l = i
  · subst c; rw [update_self, e]
  · rw [update_of_ne c]
theorem sum_drawn {b : Party G → Books G.ρ} {i : Party G} {x : Books G.ρ} (hi : i ∉ G.C.1) (e : (b i).att < x.att) (q : x.att ≤ G.ρ.Qa) :
    ∑ l ∈ G.C.1ᶜ, (G.ρ.Qa - (update b i x l).att) < ∑ l ∈ G.C.1ᶜ, (G.ρ.Qa - (b l).att) := by
  refine sum_lt_sum (fun l _ => ?_) ⟨i, mem_compl.2 hi, by rw [update_self]; omega⟩
  by_cases c : l = i
  · subst c; rw [update_self]; omega
  · rw [update_of_ne c]
theorem Next.left (hK : 1 ≤ G.ρ.K) (n : Next m t t') (s : t.Sane) : t'.left + t.tested m ≤ t.left := by
  cases n with
  | same e | deal _ e | name _ e => exact (congrArg _ e).le
  | commit i r e =>
    subst e
    cases r <;> simp [St.left, entered, St.tested, Rec.new]
  | lose h u hu e =>
    have := countP_set (fun u => 2 ≤ u.stage ∧ u.stage ≤ 4) hu { u with stage := 0 }
    have a := sum_att (b := t.books) (i := u.i) (x := (t.books u.i).closed u.slots) rfl
    simp only [St.left, St.lose, St.put, a] at this ⊢
    rcases e with e | ⟨e, e'⟩ <;> simp_all <;> omega
  | opened h u pk F S n list sums vw sd y J e hu hs _ _ q =>
    have := countP_set (fun u => 2 ≤ u.stage ∧ u.stage ≤ 4) hu (u.opened pk F S list sums vw sd y (t.books u.i).next)
    have a := sum_drawn (b := t.books) (x := ((t.books u.i).opened G.ρ.ns).drawn G.ρ.K) (s.well u (List.mem_of_getElem? hu)).honest
      (Nat.lt_add_of_pos_right hK) q
    simp only [St.left, St.put, e] at this ⊢
    generalize ∑ l ∈ G.C.1ᶜ, (G.ρ.Qa - (update t.books u.i _ l).att) = x at a ⊢
    generalize ∑ l ∈ G.C.1ᶜ, (G.ρ.Qa - (t.books l).att) = x' at a ⊢
    simp [Rec.opened, hs] at this ⊢
    omega
  | refined h u sds es lows r v vw e hu hs =>
    have := countP_set (fun u => 2 ≤ u.stage ∧ u.stage ≤ 4) hu (u.refined sds es lows r v vw)
    simp only [St.left, St.put, e] at this ⊢
    simp [Rec.refined, hs] at this ⊢
    omega
  | revealed h u S msg mu live vw sd spare X τ e hu hs =>
    have := countP_set (fun u => 2 ≤ u.stage ∧ u.stage ≤ 4) hu (u.revealed mu live vw sd spare)
    simp only [St.left, St.put, e] at this ⊢
    simp [Rec.revealed, hs] at this ⊢
    omega
  | flagged h u S X r e hu hs =>
    have := countP_set (fun u => 2 ≤ u.stage ∧ u.stage ≤ 4) hu { u with stage := 5, passed := 5, ready := r }
    simp only [St.left, Middle.flagged, St.put] at this ⊢
    simp [hs] at this ⊢
    omega
  | answered u j r z out e =>
    have a := sum_att (b := t.books) (i := u.i) (x := (t.books u.i).answered (u.first + j % G.ρ.ns) r.1.I r.1.c) rfl
    simp only [St.left, Middle.answered, a, e, add_zero, le_refl]
end RimeCapped.Levers.Any.Middle
