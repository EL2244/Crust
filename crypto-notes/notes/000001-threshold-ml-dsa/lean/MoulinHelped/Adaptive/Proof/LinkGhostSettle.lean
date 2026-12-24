import MoulinHelped.Adaptive.Proof.LinkBox
import MoulinHelped.Adaptive.Proof.LinkGhostBase
/-! # A shadow runs until it sends or ends -/
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
variable {G : Setup} {g : Oracles} {w : World G} {s s₀ s₀' : State G} {ds : List (Due G)} {p q : Passed' G} {γ γ' : Gap G} {n : Notes G}
  {l : List KeyState} {C : Crowd G} {a a' b b' : OnlineRun G} {u u' : List (OnlineRun G)} {c m : ℕ}

theorem bare_party (h : bare a' = bare a) : a'.party = a.party := congrArg (·.party) h
theorem bare_transcript (h : bare a' = bare a) : a'.transcript = a.transcript := congrArg (·.transcript) h
theorem bare_no (h : bare a' = bare a) : a'.own.1 = a.own.1 := congrArg (·.own.1) h
theorem bare_wait (h : bare a' = bare a) : a'.wait = a.wait := congrArg (·.wait) h
theorem bare_result (h : bare a' = bare a) : a'.result = a.result := congrArg (·.result) h
theorem bare_log (h : bare a' = bare a) : a'.log.map (fun y => (y.1, ({} : Message G))) = a.log.map fun y => (y.1, {}) := congrArg (·.log) h
theorem get_past {α : Type} (x u : List α) (m : ℕ) : (x ++ u)[x.length + m]? = u[m]? := by
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
theorem set_past {α : Type} (x u : List α) (m : ℕ) (y : α) : (x ++ u).set (x.length + m) y = x ++ u.set m y := by
  rw [List.set_append_right _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left]
theorem bare_set (hu : u'.map bare = u.map bare) (h : bare b' = bare b) : (u'.set m b').map bare = (u.set m b).map bare := by
  rw [List.map_set, List.map_set, hu, h]
theorem ghost_set {cs} (gh : ∀ x ∈ u, Ghost g s cs x) (h : Ghost g s cs b) : ∀ x ∈ u.set m b, Ghost g s cs x := fun x hx =>
  (List.mem_or_eq_of_mem_set hx).elim (gh x) fun e => e ▸ h

theorem settle_shadow [Side] (ahead : Aheads) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (N : Noted g w s ds p q γ n l)
    (hC : (w.crowds ds)[C.no]? = some C) (wide : Bool → X Vals) {pad : Pad G} (e : s₀.runs = s.runs ++ u) (e' : s₀'.runs = s.runs.map (·.less γ) ++ u')
    (hu : u'.map bare = u.map bare) (gh : ∀ x ∈ u, Ghost g s (w.crowds ds) x) (ha : u[m]? = some a) (no : a.own.1 = C.no) (hw : a.wait = none)
    (hk : C.t matches .batch .. → ∀ b, a.result ≠ some (some b)) (P : PostCommit G (Option ReadyBatch))
    (hP : C.t matches .batch .. → P = .fail ∨ P = C.flow g a.party a.transcript ∧ ∃ i, s.Reached C i a.transcript) :
    Shadowed g w s ds p q n l (State.settle (plainHooks wide pad) (s.runs.length + m) P s₀) (State.settle Sim.freeHooks (s.runs.length + m) P s₀') := by
  obtain ⟨a', ha', ba⟩ : ∃ a', u'[m]? = some a' ∧ bare a' = bare a := by
    have := congrArg (·[m]?) hu
    simpa only [List.getElem?_map, ha, Option.map_some, Option.map_eq_some_iff] using this
  obtain ⟨C', hC', un, sh⟩ := gh a (List.mem_of_getElem? ha)
  obtain rfl : C = C' := Option.some.inj (hC.symm.trans (no ▸ hC'))
  have len : (s.runs.map (·.less γ)).length = s.runs.length := List.length_map _
  have g0 : s₀.runs[s.runs.length + m]? = some a := by rw [e, get_past, ha]
  have g1 : s₀'.runs[s.runs.length + m]? = some a' := by rw [e', ← len, get_past, ha']
  have r0 := (called_runs g s₀ a P).trans e
  have r1 := (called_runs g s₀' a' P).trans e'
  have L := fixed_settle g wide (pad := pad) P s₀ g0
  have R := free_settle g n l P s₀' g1
  cases hh : P.head g with
  | send f k =>
    obtain ⟨γ', n', l', hook, bk, J', N', now⟩ : ∃ γ' n' l', (∀ s₁ : State G, onBox G g (Sim.ahead a' f.step s₁ n) l =
        PMF.pure (({ s₁ with runs := s₁.runs.map (·.less (gain γ γ')) }, n'), l')) ∧ (∀ m, boxKey l' m = boxKey l m) ∧ Joined g w s ds p γ' l' ∧
        Noted g w s ds p q γ' n' l' ∧ (C.t matches .batch .. → (∃ i, s.Reached C i a.transcript) ∧ (C.flow g a.party a.transcript).head g = .send f k) := by
      by_cases hb : C.t matches .batch ..
      · rcases hP hb with rfl | ⟨rfl, i, re⟩
        · cases hh
        · obtain ⟨γ', n', l', h1, h2, h3, h4, -⟩ := ahead G g w s ds p q γ n l C i a.party _ a' f k hG W J N hC re hh (bare_transcript ba)
            ((bare_no ba).trans no)
          exact ⟨γ', n', l', h1, h2.1, h3, h4, fun _ => ⟨⟨i, re⟩, hh⟩⟩
      · refine ⟨γ, n, l, fun s₁ => ?_, fun _ => rfl, J, N, fun h => absurd h hb⟩
        rw [ahead_other n (by rwa [bare_transcript ba, un.t]), funext (less_self · γ), List.map_id']
        rfl
    rw [hh] at R
    dsimp only at R
    rw [hook, PMF.pure_map] at R
    have r2 : (s₀'.called g a' P).runs.map (·.less (gain γ γ')) = s.runs.map (·.less γ') ++ u'.map (·.less (gain γ γ')) := by
      rw [r1, List.map_append, List.map_map]
      exact congrArg (· ++ _) (List.map_congr_left fun x _ => less_less x _ _)
    have len' : (s.runs.map (·.less γ')).length = s.runs.length := List.length_map _
    refine ⟨_, _, γ', n', l', u.set m { a with wait := some k, log := (f, f.body a.own.2) :: a.log },
      (u'.map (·.less (gain γ γ'))).set m { a'.less (gain γ γ') with wait := some k, log := (f, f.body (a'.less (gain γ γ')).own.2) :: a'.log }, L, R, ?_, ?_,
      bare_set (by rw [List.map_map]; exact hu) ?_, ghost_set gh ⟨C, hC', un, fun hb => ⟨(sh hb).seat, ?_, fun b h => absurd h (hk hb b)⟩⟩, bk, J', N'⟩
    · simp only [State.ends, hh, State.sends, Run.send, r0, set_past]
    · simp only [State.sends, Run.send, r2]
      rw [← len', get_past, set_past, List.getElem?_map, ha']
      rfl
    · have := ba
      simp only [bare, OnlineRun.less, Run.mk.injEq, List.map_cons] at this ⊢
      obtain ⟨h1, h2, h3, h4, -, h6⟩ := this
      exact ⟨h1, h2, h3, by rw [h4], trivial, h6⟩
    · rintro _ ⟨⟩
      exact ⟨(now hb).1, f, (now hb).2, rfl⟩
  | done b =>
    rw [hh] at R
    refine ⟨_, _, γ, n, l, u.set m (a.ready b), u'.set m (a'.ready b),
      L, R, ?_, ?_, bare_set hu ?_, ghost_set gh ⟨C, hC', un, fun hb => ⟨(sh hb).seat, fun k hk => by simp [OnlineRun.ready, hw] at hk, fun x hx => ?_⟩⟩, fun _ => rfl, J, N⟩
    · simp only [State.ends, hh]
      rw [List.modify_eq_set_getElem?, called_runs, g0, e, ← set_past]; rfl
    · simp only [State.ends, hh]
      rw [List.modify_eq_set_getElem?, called_runs, g1, e', ← set_past, len]; rfl
    · have := ba
      simp only [bare, OnlineRun.ready, Run.mk.injEq] at this ⊢
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := this
      exact ⟨h1, h2, h3, h4, h5, trivial⟩
    · rcases hP hb with rfl | ⟨rfl, re⟩
      · cases hh
      · obtain ⟨S, key, K, ht, h2, rfl⟩ := Crowd.done_pool hh x (by cases b <;> simp [OnlineRun.ready] at hx ⊢; exact hx)
        exact ⟨re, h2, hw, S, key, K, ht, rfl, rfl, rfl, fun _ => .inr rfl⟩
  | _ =>
    rw [hh] at R
    exact ⟨_, _, γ, n, l, u, u', L, R, by simp only [State.ends, hh, r0], by simp only [State.ends, hh, r1], hu, gh, fun _ => rfl, J, N⟩
end MoulinHelped.Adaptive.Link
