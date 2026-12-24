import Gyre.Records.Proof.FollowTie
/-! # The frame of a step: both sides run one core of code -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' : Shadow p π} {t : Reshare.State p} {α : Type}

abbrev TiedAt (g : Whole p π) (z : Seeds p.N π) (wd : Batch p π → Script p π → ℕ) (ω : Coins p) (gf : ℕ → Party p → Vec 5 Fq)
    (enc : Text p π → Bytes) := Tied g z ω enc (reader g z wd ω gf)
abbrev Goal (g : Whole p π) (z : Seeds p.N π) (wd : Batch p π → Script p π → ℕ) (ω : Coins p) (gf : ℕ → Party p → Vec 5 Fq)
    (enc : Text p π → Bytes) {β : Type} (r : β × Shadow p π)
    (r' : β × Shadow p π × Reshare.State p) : Prop := r.2.Bad ∨ r.1 = r'.1 ∧ TiedAt g z wd ω gf enc r.2 r'.2.1 r'.2.2
theorem procs_bare {a b : State p π} (e : b.bare = a.bare) (n : ℕ) : (b.procs[n]?).map Proc.bare = (a.procs[n]?).map Proc.bare := by
  simpa [State.bare] using congrArg (·.procs[n]?) e
theorem Tied.proc' (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) {n : ℕ} {x : Proc p π} (h : s.state.procs[n]? = some x) :
    ∃ v, s'.state.procs[n]? = some { x with points := v, mine := x.fill } := by
  have := procs_bare T.bare.1 n; rw [h] at this
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 this
  refine ⟨y.points, hy.trans (congrArg some ?_)⟩
  have := T.bare.2 y (List.mem_of_getElem? hy)
  cases x; cases y; simp_all [Proc.bare, Proc.fill]
theorem Tied.seeds (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) : s'.state.seeds = s.state.seeds := (congrArg State.seeds T.bare.1 :)
theorem Tied.none' (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) {n : ℕ} (h : s.state.procs[n]? = none) : s'.state.procs[n]? = none := by
  have := procs_bare T.bare.1 n; rw [h] at this; simpa using this
theorem dealer_bare' (a : State p π) (sid i) : a.bare.dealer sid i = (a.dealer sid i).map fun w => (w.1, w.2.bare) := by
  simp only [State.dealer, State.bare, List.getElem?_map]
  cases sid.2 i with
  | none => rfl
  | some n =>
    simp only [Option.bind_some]
    cases a.procs[n]? with
    | none => rfl
    | some x => simp only [Option.map_some, Option.filter, Proc.bare]; split <;> rfl
theorem sieve_bare (a : State p π) (mv : Move p π) : sieve a.bare mv = sieve a mv := by
  have sc (x : Proc p π) sid y τ : scrub a.bare x.bare sid y τ = scrub a x sid y τ := by
    funext i; unfold scrub; split
    · congr 1; simp [dealer_bare', Proc.bare]
    · rfl
  unfold sieve; simp only [State.bare, List.getElem?_map]
  cases a.procs[mv.proc]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    have := sc x; simp only [State.bare] at this
    simp only [this, show x.bare.members = x.members from rfl, show x.bare.script = x.script from rfl, show x.bare.job = x.job from rfl]
theorem Tied.sieved (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (mv) : (if mv.proc ∈ s'.opened then mv else sieve s'.state mv) = sieved s mv := by
  rw [← sieve_bare, T.bare.1, sieve_bare, show s'.opened = s.opened by rw [T.twin]; rfl]; rfl
theorem bad_on {u : Shadow p π} {a} : (u.on a).Bad ↔ u.Bad := Iff.rfl
theorem good_on {a b : State p π} {u : Shadow p π} (G : Good (reader g z (widthOf Γ H E) ω gf) enc b u) (e : u.state = a)
    (d : ∀ sid i, ∀ w ∈ b.dealer sid i, ∃ w' ∈ a.dealer sid i, w'.2.out = w.2.out) : Good (reader g z (widthOf Γ H E) ω gf) enc b (u.on b) :=
  G.carry rfl fun sid i w hw => ⟨let ⟨w', h, o⟩ := d sid i w hw; ⟨_, shadow_dealer.2 ⟨w', e ▸ h, rfl⟩, o⟩, _, shadow_dealer.2 ⟨w, hw, rfl⟩, rfl⟩
/-- A move other than dealing makes no new dealer. -/
theorem frame_dealer {n} {a b : State p π} (f : State.Frame n a b) (sid i) : ∀ w ∈ b.dealer sid i, ∃ w' ∈ a.dealer sid i, w'.2.out = w.2.out := by
  rintro ⟨m, y⟩ hw
  obtain ⟨h1, h2, h3, h4, h5⟩ := State.dealer_iff.1 hw
  rcases f with e | ⟨x, y', hx, e, k⟩ | ⟨y', e, hm, -⟩
  · exact ⟨(m, y), State.dealer_iff.2 ⟨h1, e ▸ h2, h3, h4, h5⟩, rfl⟩
  · rw [e] at h2; by_cases c : n = m
    · subst c; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at h2; cases h2
      exact ⟨(n, x), State.dealer_iff.2 ⟨h1, hx, k.party ▸ h3, k.job ▸ h4, k.members ▸ h5⟩, k.out.symm⟩
    · rw [List.getElem?_set_ne c] at h2; exact ⟨(m, y), State.dealer_iff.2 ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  · rw [e] at h2; by_cases c : m < a.procs.length
    · rw [List.getElem?_append_left c] at h2; exact ⟨(m, y), State.dealer_iff.2 ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    · rw [List.getElem?_append_right (by omega)] at h2
      obtain rfl : y' = y := by have := List.mem_of_getElem? h2; simpa using (List.mem_singleton.1 this).symm
      simp [hm] at h5
/-- The shadowed step, when both sides run the code `core`. -/
theorem couple_shadowed (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) {mv : Move p π} (hk : (sieved s mv).kind ≠ 3)
    {core : Code p π α} {fL fR : α → Sent p π × State p π} (eL : drive enc Γ H E (sieved s mv) s.state = fL <$> core)
    (eR : drive enc Γ H E (sieved s mv) s'.state = fR <$> core) (calm : Calm core) :
    Coupled (fun r r' => ∃ a u, r = (fL a, u) ∧ r' = (((fR a).1, (fR a).2.procs ≠ s'.state.procs), u.on (fR a).2, t) ∧ Moved g s u ∧
        (reader g z (widthOf Γ H E) ω gf).Runs core s a u ∧ Good (reader g z (widthOf Γ H E) ω gf) enc (fL a).2 (u.on (fL a).2) ∧ s.state.Later (fL a).2) 1 0
      (lft g (trueRun z (widthOf Γ H E) ω gf (drive enc Γ H E (sieved s mv) s.state)) s) (rgt g ω Γ H E (shadowed z enc Γ H E mv) (s', t)) := by
  have hd : ¬ (sieved s mv) matches .deal .. := by revert hk; cases sieved s mv <;> simp [Move.kind]
  unfold shadowed; rw [rgt_get, T.sieved, eR, eL, run_map, bind_map_left, rgt_bind, show trueRun z (widthOf Γ H E) ω gf (fL <$> core) = fL <$> trueRun z (widthOf Γ H E) ω gf core from
    funext fun s => serve_map .., lft_map, ← PMF.bind_pure_comp]
  have c := couple_code (g := g) (z := z) (wd := widthOf Γ H E) (ω := ω) (gf := gf) (Γ := Γ) (H := H) (E := E) (c := core) (φ := id) (φ' := id) rfl calm (lv_true _)
    T.listed T.shows T.same
  rw [← T.twin] at c
  refine coupled_bind c ?_
  rintro ⟨a, u⟩ ⟨_, _, _⟩ ⟨rfl, ⟨⟩, m, -, run⟩
  have run' : (reader g z (widthOf Γ H E) ω gf).Runs (drive enc Γ H E (sieved s mv) s.state) s (fL a) u := by
    rw [eL]; unfold Reader.Runs; rw [lawWith_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, run, rfl⟩
  obtain ⟨G, l⟩ := drive_good inj T.good hk run'
  have fr := frame_dealer (run'.leaves (drive_frame enc Γ H E _ hd s.state))
  exact Coupled.pure ⟨a, u, rfl, rfl, m, run, good_on G m.state fr, l⟩
end Gyre.Records
