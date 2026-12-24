import SeedEngine.Specified.Statement.Parties
import SeedEngine.Keyed.Proof.Base
/-! Tools for the call that shows time. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type}
  {o : Option (Stage G)} {i : G.H} {u : G.Use}

/-- The answer is nothing, or the label is due at the stage of the run. -/
theorem clocked_cases (o : Option (Stage G)) (i : G.H) (u : G.Use) :
    (∀ (Q : Type) (R : Q → Type) (p : Prog Q R (S.long.Raw u)), clocked S o i u p = pure none) ∨
      ∃ t, o = some t ∧ t.Due i u ∧ ∀ (Q : Type) (R : Q → Type) (p : Prog Q R (S.long.Raw u)),
        clocked S o i u p = (fun a : S.long.Raw u => some (S.shown t.prog u a)) <$> p := by
  cases o with
  | none => exact .inl fun _ _ _ => rfl
  | some t =>
    by_cases h : t.Due i u
    · exact .inr ⟨t, rfl, h, fun _ _ _ => if_pos h⟩
    · exact .inl fun _ _ _ => if_neg h

theorem clocked_via (p : Prog Q R (S.long.Raw u)) (g : (x : Q) → Prog Q' R' (R x)) :
    (clocked S o i u p).via g = clocked S o i u (p.via g) := by
  rcases clocked_cases (S := S) o i u with e | ⟨t, -, -, e⟩ <;> rw [e, e]
  · rfl
  · exact via_map ..

theorem clocked_serve {p : Prog Q R (S.long.Raw u)} {p' : Prog Q' R' (S.long.Raw u)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ}
    (e' : p.serve h s = (·, s) <$> p') : (clocked S o i u p).serve h s = (·, s) <$> clocked S o i u p' := by
  rcases clocked_cases (S := S) o i u with e | ⟨t, -, -, e⟩ <;> rw [e, e]
  · rfl
  · rw [serve_map, e', Functor.map_map, Functor.map_map]

/-- On a stream that is given, the answer is a value. -/
theorem clocked_pure (o : Option (Stage G)) (i : G.H) (u : G.Use) (a : S.long.Raw u) :
    ∃ v, ∀ (Q : Type) (R : Q → Type), clocked S o i u (pure a : Prog Q R _) = pure v := by
  rcases clocked_cases (S := S) o i u with e | ⟨t, -, -, e⟩
  exacts [⟨_, fun _ _ => e ..⟩, ⟨_, fun _ _ => e ..⟩]

theorem clocked_calls' {c : Q → Bool} {n : ℕ} {p : Prog Q R (S.long.Raw u)} (h : ∀ t, o = some t → t.Due i u → p.Calls c n) :
    (clocked S o i u p).Calls c n := by
  rcases clocked_cases (S := S) o i u with e | ⟨t, a, b, e⟩ <;> rw [e]
  · trivial
  · exact .map (h t a b)

theorem clocked_calls {c : Q → Bool} {n : ℕ} {p : Prog Q R (S.long.Raw u)} (h : p.Calls c n) : (clocked S o i u p).Calls c n :=
  clocked_calls' fun _ _ _ => h

theorem clocked_congr {p p' : Prog Q R (S.long.Raw u)} (h : ∀ t, o = some t → t.Due i u → p = p') :
    clocked S o i u p = clocked S o i u p' := by
  rcases clocked_cases (S := S) o i u with e | ⟨t, a, b, -⟩
  · rw [e, e]
  · rw [h t a b]

theorem realStage_some {s : G.Real} {n : ℕ} {t : Stage G} (h : realStage s i n = some t) :
    ∃ L, (s.runs i n = .joining L ∨ s.runs i n = .live L) ∧ t = ⟨L.req.prog, L.view.rid, L.view.now⟩ := by
  unfold realStage at h
  split at h <;> cases h
  exacts [⟨_, .inl ‹_›, rfl⟩, ⟨_, .inr ‹_›, rfl⟩]

theorem simStage_some {s : G.Sim} {n : ℕ} {t : Stage G} (h : simStage s i n = some t) :
    ∃ L, (s.runs i n = .joining L ∨ s.runs i n = .live L) ∧ t = ⟨L.req.prog, L.view.rid, L.view.now⟩ := by
  unfold simStage at h
  split at h <;> cases h
  exacts [⟨_, .inl ‹_›, rfl⟩, ⟨_, .inr ‹_›, rfl⟩]

/-- A fixed value tells nothing. -/
theorem leak_const {T V W : Type} [Fintype T] [Nonempty T] [Fintype V] [Nonempty V] (f : T → V) (w : W) :
    leak f (fun _ => w) ≤ statDist ((unif T).map f) (unif V) := by
  have e : ((unif V).bind fun v => (unif T).map fun _ => (v, w)) = (unif V).map (·, w) :=
    congrArg _ (funext fun v => PMF.map_const ..)
  rw [leak, e, show (unif T).map (fun t => (f t, w)) = ((unif T).map f).map (·, w) from (PMF.map_comp f (unif T) (·, w)).symm]
  exact statDist_map ..

/-- Streams that show nothing meet the premise on time. -/
theorem timed_of_const {X : G.Profile} {δ : ℝ} {apart : ℕ} (h : S.long.Reads X δ apart) (w : S.Shown)
    (e : ∀ P u a, S.shown P u a = w) : S.Timed X δ apart := by
  have e' (P) : S.shown P = fun _ _ => w := funext₂ (e P)
  refine ⟨fun x y hx u => ?_, h.one.imp id fun ⟨P, _⟩ => ⟨P, fun _ _ _ => (e' _).trans (e' _).symm⟩⟩
  rw [e']
  exact (leak_const _ w).trans (h.near x y hx u)

end SeedEngine.Specified.Proof
