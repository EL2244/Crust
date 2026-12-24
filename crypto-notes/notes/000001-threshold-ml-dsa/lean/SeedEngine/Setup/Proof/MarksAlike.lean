import SeedEngine.Setup.Proof.MarksTools
/-! Honest parties act alike on two kinds of links that give the same answers. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Marking
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal

variable {G : Setting} {L L' : Type} (g : Fn G L) (g' : Fn G L')

/-- Two runs that differ in their links only, and these give the same answers toward each peer. -/
inductive LiveRel : G.Live L → G.Live L' → Prop
  | mk (i x lk lk' keys) : (∀ l ∈ (G.holders x.1).erase i, ∀ w, g (lk l, x, s(i, l), w) = g' (lk' l, x, s(i, l), w)) →
      LiveRel ⟨i, x, lk, keys⟩ ⟨i, x, lk', keys⟩
/-- The same for states of runs. -/
inductive RunRel : G.Run L → G.Run L' → Prop
  | unused : RunRel .unused .unused
  | salted (i τ a) : RunRel (.salted i τ a) (.salted i τ a)
  | named (i x) : RunRel (.named i x) (.named i x)
  | dealt {r r'} : LiveRel g g' r r' → RunRel (.dealt r) (.dealt r')
  | echoed {r r'} : LiveRel g g' r r' → RunRel (.echoed r) (.echoed r')
  | stored {r r'} : LiveRel g g' r r' → RunRel (.stored r) (.stored r')
  | failed {r r'} : LiveRel g g' r r' → RunRel (.failed r) (.failed r')
/-- The same for all runs. -/
def StateRel (s : G.State L) (s' : G.State L') : Prop := ∀ m, RunRel g g' (s m) (s' m)

variable {g g'}
theorem StateRel.put {s s'} (h : StateRel g g' s s') (m) {a b} (k : RunRel g g' a b) :
    StateRel g g' (update s m a) (update s' m b) := fun n => by
  by_cases c : n = m
  · subst c; rwa [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c]; exact h n
theorem RunRel.input {a b} (h : RunRel g g' a b) : a.input = b.input := by
  rcases h with _ | _ | _ | ⟨⟨_⟩⟩ | ⟨⟨_⟩⟩ | ⟨⟨_⟩⟩ | ⟨⟨_⟩⟩ <;> rfl
theorem StateRel.twice {s s'} (h : StateRel g g' s s') (k : s.Twice) : s'.Twice := by
  simpa only [State.Twice, ← (h _).input] using k

section Ok
variable (ok : G.Ok) {τ : G.Terms} {U : G.S} {i v : G.H}
include ok
theorem partner_mem (h : Derives τ U i) : partner τ U i ∈ (G.holders τ).erase i := by
  obtain ⟨a, b⟩ := ok τ U
  obtain ⟨c, d, e⟩ := b ⟨i, h.1⟩
  unfold partner
  split_ifs with k
  · exact mem_erase.2 ⟨k ▸ e.symm, a d⟩
  · exact mem_erase.2 ⟨Ne.symm k, a c⟩
theorem gets_mem (h : i = G.maker τ U ∧ Gets τ U v) : v ∈ (G.holders τ).erase i := mem_erase.2 ⟨h.1 ▸ h.2.2.1, (ok τ U).1 h.2.1⟩
theorem maker_mem (h : Gets τ U i) : G.maker τ U ∈ (G.holders τ).erase i :=
  mem_erase.2 ⟨h.2.1.symm, (ok τ U).1 ((ok τ U).2 ⟨i, h.1⟩).1⟩

variable {r : G.Live L} {r' : G.Live L'} (h : LiveRel g g' r r')
include h
theorem LiveRel.derived : LiveRel g g' (derived g r) (derived g' r') := by
  obtain ⟨i, x, lk, lk', keys, k⟩ := h
  have : (Proof.derived g ⟨i, x, lk, keys⟩).keys = (Proof.derived g' ⟨i, x, lk', keys⟩).keys :=
    funext fun U => if_ctx_congr Iff.rfl (fun d => k _ (partner_mem ok d) _) fun _ => rfl
  exact (show Proof.derived g' ⟨i, x, lk', keys⟩ = ⟨i, x, lk', _⟩ from congrArg _ this.symm) ▸ .mk i x lk lk' _ k
theorem LiveRel.padded : padded g r = padded g' r' := by
  obtain ⟨i, x, lk, lk', keys, k⟩ := h
  exact funext fun v => funext fun U => if_ctx_congr Iff.rfl (fun d => congrArg _ (k _ (gets_mem ok d) _)) fun _ => rfl
theorem LiveRel.taken (got) : LiveRel g g' (taken g r got) (taken g' r' got) := by
  obtain ⟨i, x, lk, lk', keys, k⟩ := h
  have : (Proof.taken g ⟨i, x, lk, keys⟩ got).keys = (Proof.taken g' ⟨i, x, lk', keys⟩ got).keys :=
    funext fun U => if_ctx_congr Iff.rfl (fun d => congrArg _ (k _ (maker_mem ok d) _)) fun _ => rfl
  exact (show Proof.taken g' ⟨i, x, lk', keys⟩ got = ⟨i, x, lk', _⟩ from congrArg (Live.mk i x lk') this.symm) ▸ .mk i x lk lk' _ k
end Ok
theorem LiveRel.tags {r r'} (h : LiveRel g g' r r') : tags g r = tags g' r' := by
  obtain ⟨i, x, lk, lk', keys, k⟩ := h
  exact funext fun l => if_ctx_congr Iff.rfl (fun d => k _ d _) fun _ => rfl
theorem LiveRel.passes {r r'} (h : LiveRel g g' r r') (macs) : Passes g r macs = Passes g' r' macs := by
  obtain ⟨i, x, lk, lk', keys, k⟩ := h
  exact propext (forall₂_congr fun l d => (congrArg (macs l = ·) (k l d (.inl (.echo l i _)))).to_iff)

/-! ## Steps on fixed answers -/
theorem pure_move (g : Fn G L) (s : G.State L) {c : G.Call L} (n : ∀ m i τ, c ≠ .inl (.start m i τ)) :
    ∃ a s₁ U, fixed g (honest c s) = .pure (a, s₁) ∧ Move g s c a s₁ U := by
  rcases honest_move s c with ⟨m, i, τ, e, -⟩ | ⟨d, k⟩
  · exact absurd e (n m i τ)
  · exact ⟨_, _, _, fixed_eval g d, k g⟩
theorem fixed_idle (g : Fn G L) {s : G.State L} {c : G.Call L} (n : ¬ Acts s c) : fixed g (honest c s) = .pure (refusal c, s) := by
  rw [honest_idle n]; rfl
variable (g) {s : G.State L} {m : G.Id}
theorem fixed_deal {i x} (e : s m = .named i x) (links) : fixed g (honest (.inl (.deal m links)) s) =
    .pure (some (padded g (derived g ⟨i, x, links, 0⟩)), update s m (.dealt (derived g ⟨i, x, links, 0⟩))) := by
  obtain ⟨a, s₁, U, k, h⟩ := pure_move g s (c := .inl (.deal m links)) nofun
  cases h with
  | idle _ n => exact (n ⟨_, _, e⟩).elim
  | deal _ _ _ _ _ d f => cases e.symm.trans d; rw [k, f]
theorem fixed_echo {u} (e : s m = .dealt u) (got) : fixed g (honest (.inl (.echo m got)) s) =
    .pure (some (tags g (taken g u got)), update s m (.echoed (taken g u got))) := by
  obtain ⟨a, s₁, U, k, h⟩ := pure_move g s (c := .inl (.echo m got)) nofun
  cases h with
  | idle _ n => exact (n ⟨_, e⟩).elim
  | echo _ _ _ _ d f => cases e.symm.trans d; rw [k, f]
theorem fixed_finish {r} (e : s m = .echoed r) (macs) : fixed g (honest (.inl (.finish m macs)) s) =
    .pure (Passes g r macs, update s m (if Passes g r macs then .stored r else .failed r)) := by
  obtain ⟨a, s₁, U, k, h⟩ := pure_move g s (c := .inl (.finish m macs)) nofun
  cases h with
  | idle _ n => exact (n ⟨_, e⟩).elim
  | finish _ _ _ d => cases e.symm.trans d; rw [k]

variable {g} {s' : G.State L'} (h : StateRel g g' s s')
/-- Equal answers and related states. -/
abbrev Alike {A : Type} (g : Fn G L) (g' : Fn G L') (p : PMF (A × G.State L)) (p' : PMF (A × G.State L')) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ StateRel g g' r.2 r'.2) 1 0 p p'
include h

theorem alike_start (m i τ) : Alike (A := Option G.Dg) g g' (fixed g (honest (.inl (.start m i τ)) s))
    (fixed g' (honest (.inl (.start m i τ)) s')) := by
  have k := h m
  simp only [honest, steps]
  generalize s m = a at k; generalize s' m = b at k
  cases k
  case unused =>
    dsimp only
    split_ifs
    · rw [fixed_map, fixed_map]
      have (p : PMF G.Dg) {Z : Type} {V : Z → Type} (f : (z : Z) → V z) : fixed f (sample p) = p := PMF.bind_pure p
      rw [this, this]
      exact .map ((Coupled.refl _).mono (fun a b e => e ▸ ⟨rfl, h.put m (.salted ..)⟩) le_rfl le_rfl)
    · exact .pure ⟨rfl, h⟩
  all_goals exact .pure ⟨rfl, h⟩
theorem alike_name (m salts) : Alike (A := Option G.Head) g g' (fixed g (honest (.inl (.name m salts)) s))
    (fixed g' (honest (.inl (.name m salts)) s')) := by
  have k := h m
  simp only [honest, steps]
  generalize s m = a at k; generalize s' m = b at k
  cases k
  case salted =>
    dsimp only
    split_ifs
    · exact .pure ⟨rfl, h.put m (.named ..)⟩
    · exact .pure ⟨rfl, h⟩
  all_goals exact .pure ⟨rfl, h⟩
theorem alike_deal (ok : G.Ok) {m i x links links'} (e : s m = .named i x)
    (k : LiveRel g g' ⟨i, x, links, 0⟩ ⟨i, x, links', 0⟩) : Alike (A := Option (G.H → G.S → G.K)) g g'
      (fixed g (honest (.inl (.deal m links)) s)) (fixed g' (honest (.inl (.deal m links')) s')) := by
  have e' : s' m = .named i x := by
    have := h m
    rw [e] at this; generalize s' m = b at this; cases this; rfl
  rw [fixed_deal g e, fixed_deal g' e']
  exact .pure ⟨congrArg some ((k.derived ok).padded ok), h.put m (.dealt (k.derived ok))⟩
theorem alike_echo (ok : G.Ok) (m got) : Alike (A := Option (G.H → G.K)) g g' (fixed g (honest (.inl (.echo m got)) s))
    (fixed g' (honest (.inl (.echo m got)) s')) := by
  have k := h m
  generalize e : s m = a at k; generalize e' : s' m = b at k
  cases k
  case dealt k =>
    rw [fixed_echo g e, fixed_echo g' e']
    exact .pure ⟨congrArg some (k.taken ok got).tags, h.put m (.echoed (k.taken ok got))⟩
  all_goals simp only [honest, steps, e, e']; exact .pure ⟨rfl, h⟩
theorem alike_finish (m macs) : Alike (A := Prop) g g' (fixed g (honest (.inl (.finish m macs)) s))
    (fixed g' (honest (.inl (.finish m macs)) s')) := by
  have k := h m
  generalize e : s m = a at k; generalize e' : s' m = b at k
  cases k
  case echoed k =>
    rw [fixed_finish g e, fixed_finish g' e', k.passes]
    refine .pure ⟨rfl, h.put m ?_⟩
    split_ifs
    exacts [.stored k, .failed k]
  all_goals simp only [honest, steps, e, e']; exact .pure ⟨rfl, h⟩
theorem alike_look (c : G.Look) : Alike (A := c.Ans) g g' (fixed g (honest (.inr c) s)) (fixed g' (honest (.inr c) s')) := by
  rcases c with m | ⟨m, l, y⟩ <;> have k := h m <;> simp only [honest, looks] <;>
    generalize s m = a at k <;> generalize s' m = b at k <;> cases k
  case result.stored k => obtain ⟨⟩ := k; exact .pure ⟨rfl, h⟩
  case read.stored k =>
    obtain ⟨i, x, lk, lk', keys, k⟩ := k
    dsimp only
    split_ifs with d d' d'
    · exact .pure ⟨congrArg some (k l d (.inr y)), h⟩
    · exact absurd d d'
    · exact absurd d' d
    · exact .pure ⟨rfl, h⟩
  all_goals exact .pure ⟨rfl, h⟩

end SeedEngine.Setup.Proof.Marking
