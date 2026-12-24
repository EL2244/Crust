import Seed.Proof.EpochSeededTrade
/-! # The game behind the simulator is the game with drawn seeds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World.Grow
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
variable {w : World} {Φ : Type} [Fintype Φ] [Nonempty Φ] {seeds : Bool}

theorem first_some {α β : Type} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → β) {f : α → Option β}
    (h : ∀ a, f a = if p a then some (g a) else none) :
    (l.map f).findSome? id = (l.find? fun a => decide (p a)).map g := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [h, c, ← ih]
section
variable {ψ : w.Pr → w.Ss} {d : w.SeedDraws} {e : w.KeysDraws} (hl : w.keys.keys.limit = w.f)
local notation "κ" => phaseKeys ψ
local notation "H" => host seeds (phaseKeys ψ) ψ d e
variable (ψ d) in
/-- v' is v after calls of the simulator that only look. -/
def Quiet (v v' : St w) : Prop := v'.1 = v.1 ∧ Near κ d v.2 v'.2 ∧ Inv κ d v'.1.1 v'.2
include hl
theorem known_spec {v : St w} (hv : Inv κ d v.1.1 v.2) (φ : w.Pr → Φ) (a i x) :
    (exec (outer H) (known φ a i x) v).1 = (seek (bk κ d v.2.1).exposedTail φ (a, i, x)).map (fun π => (π, ψ π)) ∧
      Quiet ψ d v (exec (outer H) (known φ a i x) v).2 := by
  obtain ⟨h1, h2⟩ := exec_mapM (h := outer H) (I := Quiet ψ d v) (g := fun π =>
    (fun o : Option w.Ss => o.map (π, ·)) <$> outside (.phaseSeed π))
    (v := fun π => if π ∈ (bk κ d v.2.1).exposedTail then some (π, ψ π) else none)
    (fun π u i => by
      obtain ⟨a1, a2⟩ := out_phase (seeds := seeds) (pk := κ) (ψ := ψ) (d := d) (e := e) u.1 u.2 π
      rw [exec_map, outside, exec_call]
      refine ⟨by rw [a1, i.2.1.book]; split_ifs <;> rfl, ?_, ?_, inv_front hl i.2.2 _⟩ <;> rw [a2]
      exacts [i.1, i.2.1.trans (bared_near _ π)]) ((atPoint a i).filter (φ · = x)) ⟨rfl, ⟨rfl, rfl, rfl⟩, hv⟩
  rw [known, exec_map]
  refine ⟨?_, h2⟩
  rw [h1, first_some _ (· ∈ (bk κ d v.2.1).exposedTail) (fun π => (π, ψ π)) fun _ => rfl, List.find?_filter, seek]
  simp only [Bool.and_comm, Bool.decide_and, Bool.decide_eq_true]
/-- The simulator's answers to calls of the oracles. -/
theorem look_spec {v : St w} (hv : Inv κ d v.1.1 v.2) (T : w.Oracles Φ) (φ X X') {x : w.Seeded Φ}
    (hx : ∀ y, x ≠ .play y) (h : Hosts w) (hX : ∀ r, v.1.1 = some r → ∀ π n, X' π n =
      if ownAt r (w.seed.point π) = some π then e.1.1.1 n (w.seed.point π) else X π n) :
    let o := exec (outer H) (drawnHost T φ X x v.1.1) v
    o.1.1 = midAt h (bk κ d v.2.1).exposed (bk κ d v.2.1).exposedTail (((ψ, d), e), φ, X', T) v x ∧
      o.1.2 = v.1.1 ∧ Quiet ψ d v o.2 := by
  cases x with
  | play y => exact absurd rfl (hx y)
  | phase a i u =>
    obtain ⟨h1, h2⟩ := exec_mapM (h := outer H) (I := Quiet ψ d v) (g := fun π => (fun o : Option (Option w.Gs) =>
      if o = some (some u) then some (φ π) else none) <$> outside (.seed (.processSeed π)))
      (v := fun π => if π ∈ (bk κ d v.2.1).exposed ∧ d.2.1 π = u then some (φ π) else none) (fun π s i => by
        obtain ⟨a1, a2, a3⟩ := out_process (seeds := seeds) (ψ := ψ) (e := e) i.2.2 π
        rw [exec_map, outside, exec_call]
        refine ⟨?_, a2.trans i.1, i.2.1.trans a3, inv_front hl i.2.2 _⟩
        rw [a1, i.2.1.book]
        by_cases c : π ∈ (bk κ d v.2.1).exposed <;> simp [c]) (atPoint a i) ⟨rfl, ⟨rfl, rfl, rfl⟩, hv⟩
    simp only [drawnHost, exec_map]
    refine ⟨?_, trivial, h2⟩
    rw [h1, first_some _ (fun π => π ∈ (bk κ d v.2.1).exposed ∧ d.2.1 π = u) φ fun _ => rfl]
    rfl
  | key a i u =>
    obtain ⟨h1, h2⟩ := known_spec (seeds := seeds) (e := e) hl hv φ a i u
    simp only [drawnHost, exec_map]
    refine ⟨?_, trivial, h2⟩
    rw [h1, midAt, shell]
    cases seek (bk κ d v.2.1).exposedTail φ (a, i, u) <;> rfl
  | batch a i u n =>
    obtain ⟨⟨_ | r, b⟩, σ⟩ := v
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hv⟩
    obtain ⟨h1, h2⟩ := known_spec (seeds := seeds) (e := e) hl hv φ a i u
    simp only [drawnHost, exec_bind, h1, midAt, shell, reduceCtorEq, if_false]
    generalize (exec (outer H) (known φ a i u) ((some r, b), σ)).2 = s at h2
    cases c : seek (bk κ d σ.1).exposedTail φ (a, i, u) with
    | none => exact ⟨rfl, rfl, h2⟩
    | some π =>
      obtain ⟨p1, p2⟩ := seek_some c
      obtain rfl : w.seed.point π = i := congrArg (·.2.1) p1
      simp only [Option.map_some, Option.getD_some, hX r rfl]
      split_ifs with k
      · obtain ⟨s1, s2⟩ := s
        obtain rfl : s1 = (some r, b) := h2.1
        rw [exec_map, outside, exec_call, out_peek h2.2.2 k (h2.2.1.book ▸ p2)]
        exact ⟨rfl, rfl, h2⟩
      · exact ⟨rfl, rfl, h2⟩
  | seedOf π =>
    obtain ⟨a1, a2⟩ := out_phase (seeds := seeds) (pk := κ) (ψ := ψ) (d := d) (e := e) v.1 v.2 π
    simp only [drawnHost, exec_map, outside, exec_call]
    refine ⟨?_, trivial, by rw [a2], ?_, inv_front hl hv _⟩
    · rw [a1, midAt, shell, shown]; split_ifs <;> rfl
    · rw [a2]; exact bared_near _ π
theorem play_spec {v : St w} (T : w.Oracles Φ) (φ X) (x : w.Call) :
    exec (outer H) (drawnHost T φ X (.play x) v.1.1) v = (((outer H x v).1, (outer H x v).2.1.1), (outer H x v).2) := by
  by_cases c : ∀ r u, x ≠ .start r u
  · have := front_other (h := H) c v.1 v.2
    cases x <;> first | exact absurd rfl (c _ _) | exact Prod.ext (Prod.ext rfl this.symm) rfl
  obtain ⟨r, u, rfl⟩ : ∃ r u, x = .start r u := by simpa using c
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change (if (exec H (front (.start r u) v.1) v.2).1.1 = true then some r else v.1.1) =
    (exec H (front (.start r u) v.1) v.2).1.2.1
  rcases front_start (h := H) r u v.1 v.2 with ⟨a, b⟩ | ⟨a, b, -⟩ <;> rw [a, b] <;> rfl
end

variable (seeds)
def simC (ω : All w Φ) (x : w.Seeded Φ) (u : Option w.Run × St w) : x.Reply × Option w.Run × St w :=
  let o := exec (outer (lax seeds ω.1)) (drawnHost ω.2.2.2 ω.2.1 ω.2.2.1 x u.1) u.2; (o.1.1, o.1.2, o.2)
abbrev simSt (ω : All w Φ) (xs : List (w.Seeded Φ)) := run (simC seeds ω) (none, (none, false), ([], {})) xs
/-- The batch seeds of the processes that the run lists at their own points trade places with the phase's. -/
def swapR (r : Option w.Run) (ω : All w Φ) : All w Φ := ((ω.1.1, reseed ω.1.2 (batchSeeds ω.1.2 ω.2.2.1 r)), ω.2.1,
  fun π n => if r.bind (ownAt · (w.seed.point π)) = some π then ω.1.2.1.1.1 n (w.seed.point π) else ω.2.2.1 π n,
  ω.2.2.2)
theorem back (r : Option w.Run) (ω : All w Φ) : batchSeeds (swapR r ω).1.2 (swapR r ω).2.2.1 r = ω.1.2.1.1.1 := by
  funext n j
  simp only [batchSeeds, swapR, reseed]
  cases c : r.bind (ownAt · j) with
  | none => rfl
  | some π =>
    obtain ⟨r, rfl, c'⟩ := Option.bind_eq_some_iff.1 c
    obtain rfl := (own_spec c').2.2
    exact if_pos c
theorem swapR_invol (r : Option w.Run) : (swapR (Φ := Φ) r).Involutive := fun ω => by
  refine Prod.ext (Prod.ext rfl (congrArg (reseed ω.1.2) (back r ω))) (Prod.ext rfl (Prod.ext ?_ rfl))
  funext π n
  simp only [swapR, reseed, batchSeeds]
  split_ifs with c
  · rw [c]; rfl
  · rfl
variable {seeds} (hl : w.keys.keys.limit = w.f)
include hl
theorem sim_step {ω : All w Φ} {r : Option w.Run} {u : Option w.Run × St w} {v : St w} (h0 : u.1 = none ∨ u.1 = r)
    (h1 : u.1 = u.2.1.1) (h2 : Inv (phaseKeys ω.1.1.1) ω.1.1.2 u.2.1.1 u.2.2) (h3 : v.1 = u.2.1)
    (h4 : Near (phaseKeys ω.1.1.1) ω.1.1.2 v.2 u.2.2) (x) : let o := simC seeds ω x u
    let B := bk (phaseKeys ω.1.1.1) ω.1.1.2 v.2.1; let h := midHosts seeds (swapR r ω)
    midAt h B.exposed B.exposedTail (swapR r ω) v x = o.1 ∧ o.2.1 = o.2.2.1.1 ∧
      Inv (phaseKeys ω.1.1.1) ω.1.1.2 o.2.2.1.1 o.2.2.2 ∧ (next h x v).1 = o.2.2.1 ∧
      Near (phaseKeys ω.1.1.1) ω.1.1.2 (next h x v).2 o.2.2.2 ∧ ∀ s, u.1 = some s → o.2.1 = some s := by
  obtain ⟨t, u⟩ := u
  obtain ⟨s, σ⟩ := v
  dsimp only at h0 h1 h3 h4
  subst h1 h3
  intro o B h
  by_cases c : ∀ y, x ≠ .play y
  · obtain ⟨a1, a2, a3⟩ := look_spec (seeds := seeds) (e := ω.1.2) hl h2 ω.2.2.2 ω.2.1 ω.2.2.1 (swapR r ω).2.2.1 c h
      fun s hs π n => by rw [← h0.resolve_left (hs ▸ nofun), hs]; rfl
    have near : Near (phaseKeys ω.1.1.1) ω.1.1.2 (next h x (u.1, σ)).2 σ ∧ (next h x (u.1, σ)).1 = u.1 := by
      cases x with
      | play y => exact absurd rfl (c y)
      | seedOf π => exact ⟨let n := bared_near (pk := phaseKeys ω.1.1.1) (d := ω.1.1.2) σ π
          ⟨n.1.symm, n.2.1.symm, n.2.2.symm⟩, rfl⟩
      | _ => exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    refine ⟨Eq.trans ?_ a1.symm, a2.trans (congrArg (·.1) a3.1).symm, a3.2.2, near.2.trans a3.1.symm,
      near.1.trans (h4.trans a3.2.1), fun s hs => a2.trans hs⟩
    rw [h4.book]
    cases x <;> first | exact absurd rfl (c _) | rfl
  obtain ⟨y, rfl⟩ : ∃ y, x = .play y := by simpa using c
  have e : o = _ := congrArg (fun o => (o.1.1, o.1.2, o.2)) (play_spec hl ω.2.2.2 ω.2.1 ω.2.2.1 y)
  have k : exec (h u.1.1) (front y u.1) σ = exec (lax seeds ω.1) (front y u.1) σ := by
    rcases h0 with h0 | h0
    · obtain ⟨⟨_, n⟩, τ⟩ := u
      cases h0
      exact blind (e := ω.1.2) (h4.2.2 ▸ (h2.unset rfl).1) y _
    · rw [h0]
      exact congrArg (fun sd => exec (host _ _ _ _ (reseed ω.1.2 sd)) _ σ) (back r ω)
  obtain ⟨b1, b2⟩ := h4.front (seeds := seeds) (ψ := ω.1.1.1) (e := ω.1.2) y u.1
  rw [e]
  simp only [midAt, shell, next, outer, k]
  exact ⟨congrArg Prod.fst b1, trivial, inv_front hl h2 y, congrArg Prod.snd b1, b2, fun s hs => front_stays y hs _⟩
end Seed.EpochReal.World.Grow
