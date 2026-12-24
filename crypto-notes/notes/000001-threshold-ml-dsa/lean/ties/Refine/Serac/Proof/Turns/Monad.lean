import Refine.Serac.Statement.Turns
import Refine.NunatakCores.Proof.Circuit.Runs.Tools
/-! # Steps of a turn, and loops of the code against folds of a turn -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.SeedEngine.Batch.Build (vec)
open Turn
open ControlFlow
variable {α β σ τ ρ : Type} {r r' : run.Run}

theorem turn_bind (x : Turn α) (f : α → Turn β) (r : run.Run) : (x >>= f) r = (x r).bind fun a => match a.1 with
    | .ok v => f v a.2
    | .error e => some (.error e, a.2) := by
  show (x r).bind _ = _
  congr 1; funext a
  obtain ⟨a | a, s⟩ := a <;> rfl
theorem turn_pure (a : α) (r : run.Run) : (pure a : Turn α) r = some (.ok a, r) := rfl
theorem turn_throw (e : Abort) (r : run.Run) : (throw e : Turn α) r = some (.error e, r) := rfl
theorem turn_map (g : α → β) (x : Turn α) : g <$> x = x >>= fun a => pure (g a) := (bind_pure_comp g x).symm
/-- A step refuses, or the rest runs on its value. -/
theorem bind_some {x : Turn α} {f : α → Turn β} {z} (h : (x >>= f) r = some z) :
    (∃ e s, x r = some (.error e, s) ∧ z = (.error e, s)) ∨ ∃ a s, x r = some (.ok a, s) ∧ f a s = some z := by
  rw [turn_bind] at h
  obtain ⟨⟨a | a, s⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  · exact .inl ⟨a, s, h1, (Option.some.inj h2).symm⟩
  · exact .inr ⟨a, s, h1, h2⟩
theorem bind_value {x : Turn α} {f : α → Turn β} {b} (h : (x >>= f) r = some (.ok b, r')) : ∃ a s, x r = some (.ok a, s) ∧ f a s = some (.ok b, r') := by
  rcases bind_some h with ⟨e, s, -, h⟩ | h
  · cases h
  · exact h
theorem pure_some {a : α} {z} (h : (pure a : Turn α) r = some z) : z = (.ok a, r) := (Option.some.inj h).symm
/-- x never refuses, and a reading step also leaves the state as it is. -/
def Calm (x : Turn α) : Prop := ∀ r z, x r = some z → ∃ a s, z = (.ok a, s)
def Reads (x : Turn α) : Prop := ∀ r z, x r = some z → ∃ a, z = (.ok a, r)
theorem Reads.calm {x : Turn α} (h : Reads x) : Calm x := fun r z e => (h r z e).imp fun _ e => ⟨_, e⟩
theorem Calm.bind {x : Turn α} {f : α → Turn β} {z} (c : Calm x) (h : (x >>= f) r = some z) : ∃ a s, x r = some (.ok a, s) ∧ f a s = some z := by
  rcases bind_some h with ⟨e, s, h, -⟩ | h
  · obtain ⟨_, _, h⟩ := c _ _ h; cases h
  · exact h
theorem Reads.bind {x : Turn α} {f : α → Turn β} {z} (c : Reads x) (h : (x >>= f) r = some z) : ∃ a, x r = some (.ok a, r) ∧ f a r = some z := by
  obtain ⟨a, s, h1, h2⟩ := c.calm.bind h
  obtain ⟨_, e⟩ := c _ _ h1
  cases e; exact ⟨_, h1, h2⟩
theorem reads_pure (a : α) : Reads (pure a : Turn α) := fun _ _ h => ⟨_, pure_some h⟩
theorem Reads.then {x : Turn α} {f : α → Turn β} (c : Reads x) (d : ∀ a, Reads (f a)) : Reads (x >>= f) := fun _ _ h => by
  obtain ⟨a, -, h⟩ := c.bind h; exact d a _ _ h
theorem Calm.then {x : Turn α} {f : α → Turn β} (c : Calm x) (d : ∀ a, Calm (f a)) : Calm (x >>= f) := fun _ _ h => by
  obtain ⟨a, s, -, h⟩ := c.bind h; exact d a _ _ h
theorem Reads.map {x : Turn α} (g : α → β) (c : Reads x) : Reads (g <$> x) := by rw [turn_map]; exact c.then fun _ => reads_pure _
theorem reads_look (f : run.Run → Option α) : Reads (look f) := fun r z h => by
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨a, rfl⟩
theorem look_some {f : run.Run → Option α} {a} (h : look f r = some (.ok a, r')) : f r = some a := by
  obtain ⟨b, e, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact e
theorem reads_need (p : Prop) : Reads (need p) := fun r z h => by unfold need at h; split at h <;> simp_all
theorem need_bind {p : Prop} {f : Unit → Turn β} {z} (h : (need p >>= f) r = some z) : p ∧ f () r = some z := by
  obtain ⟨a, h1, h2⟩ := (reads_need p).bind h
  unfold need at h1; split at h1
  · exact ⟨‹_›, h2⟩
  · cases h1
theorem plan_bind {f : Plan → Turn β} {z} (h : (plan >>= f) r = some z) : f r.plan r = some z := h
theorem done_bind {f : ℕ → Turn β} {z} (h : (done >>= f) r = some z) : f r.done.val r = some z := h
theorem refuses_bind {x : Except Abort α} {f : α → Turn β} {z} (h : (refuses x >>= f) r = some z) :
    (∃ e, x = .error e ∧ z = (.error e, r)) ∨ ∃ a, x = .ok a ∧ f a r = some z := by
  cases x with
  | error e => exact .inl ⟨e, rfl, (Option.some.inj h).symm⟩
  | ok a => exact .inr ⟨a, rfl, h⟩
theorem Reads.mapM {l : List α} {f : α → Turn β} (c : ∀ a ∈ l, Reads (f a)) : Reads (l.mapM f) := by
  induction l with
  | nil => exact reads_pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (c a (by simp)).then fun _ => (ih fun b h => c b (by simp [h])).then fun _ => reads_pure _
theorem Reads.foldlM {l : List α} {f : τ → α → Turn τ} (c : ∀ t a, Reads (f t a)) (t : τ) : Reads (l.foldlM f t) := by
  induction l generalizing t with
  | nil => exact reads_pure _
  | cons a l ih => rw [List.foldlM_cons]; exact (c t a).then ih
theorem Calm.foldlM {l : List α} {f : τ → α → Turn τ} (c : ∀ t a, Calm (f t a)) (t : τ) : Calm (l.foldlM f t) := by
  induction l generalizing t with
  | nil => exact (reads_pure _).calm
  | cons a l ih => rw [List.foldlM_cons]; exact (c t a).then ih
theorem forM_fold (l : List α) (f : α → Turn Unit) : l.forM f = l.foldlM (fun _ a => f a) () := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons, List.forM, ih]
theorem Calm.forM {l : List α} {f : α → Turn Unit} (c : ∀ a, Calm (f a)) : Calm (l.forM f) := by
  rw [forM_fold]; exact Calm.foldlM (fun _ a => c a) ()
/-- The values that reading steps give, one for each item. -/
theorem mapM_reads {l : List α} {f : α → Turn β} (c : ∀ a ∈ l, Reads (f a)) {out} (h : l.mapM f r = some (.ok out, r')) :
    List.Forall₂ (fun a b => f a r = some (.ok b, r)) l out := by
  induction l generalizing out with
  | nil => cases pure_some h; exact .nil
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := (c a (by simp)).bind h
    have c' := fun b h => c b (List.mem_cons_of_mem a h)
    obtain ⟨u, h2, h⟩ := (Reads.mapM c').bind h
    cases pure_some h
    exact .cons h1 (ih c' h2)

/-- A loop on a..b against a fold with one item for each turn. After a refusal the loop goes on and does nothing. R k s t r holds after k
turns, with the value or refusal t. -/
theorem loop_turns (body : Span × σ → Result (ControlFlow (Span × σ) ρ)) (l : List α) (f : τ → α → Turn τ)
    (R : ℕ → σ → Except Abort τ → run.Run → Prop) (post : ρ → Prop) (a b : Usize) (s : σ) {t z} (hab : b.val = a.val + l.length)
    (e : l.foldlM f t r = some z) (h0 : R 0 s (.ok t) r)
    (hs : ∀ (i : Usize) k it it' s t r x y, i.val = a.val + k → l[k]? = some x → nextOf it = ok (some i, it') → R k s (.ok t) r →
      f t x r = some y → body (it, s) ⦃ u => ∃ s', u = cont (it', s') ∧ R (k + 1) s' y.1 y.2 ⦄)
    (he : ∀ (i : Usize) k it it' s err r, i.val = a.val + k → k < l.length → nextOf it = ok (some i, it') → R k s (.error err) r →
      body (it, s) ⦃ u => ∃ s', u = cont (it', s') ∧ R (k + 1) s' (.error err) r ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → R l.length s z.1 z.2 → body (it, s) ⦃ u => ∃ y, u = .done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun i s => ∃ k, i = a.val + k ∧ ((∃ t r, (l.drop k).foldlM f t r = some z ∧ R k s (.ok t) r) ∨
    ∃ err, z.1 = .error err ∧ R k s z.1 z.2)) post a b s (by omega) ⟨0, rfl, .inl ⟨t, r, e, h0⟩⟩ ?_ ?_
  · rintro i it it' s hi en ⟨k, e1, ⟨t, r, e2, h⟩ | ⟨err, e2, h⟩⟩
    · have hk : k < l.length := by omega
      rw [List.drop_eq_getElem_cons hk, List.foldlM_cons] at e2
      rcases bind_some e2 with ⟨err, r₁, u, rfl⟩ | ⟨t₁, r₁, u, v⟩ <;>
        refine spec_mono (hs i k it it' s t r _ _ e1 (List.getElem?_eq_getElem hk) en h u) ?_ <;> rintro _ ⟨s', rfl, h'⟩
      · exact ⟨s', rfl, k + 1, by omega, .inr ⟨err, rfl, h'⟩⟩
      · exact ⟨s', rfl, k + 1, by omega, .inl ⟨t₁, r₁, v, h'⟩⟩
    · refine spec_mono (he i k it it' s err z.2 e1 (by omega) en (e2 ▸ h)) ?_
      rintro _ ⟨s', rfl, h'⟩
      exact ⟨s', rfl, k + 1, by omega, .inr ⟨err, e2, e2 ▸ h'⟩⟩
  · rintro it it' s en ⟨k, e1, h⟩
    obtain rfl : k = l.length := by omega
    refine hd it it' s en ?_
    rcases h with ⟨t, r, e2, h⟩ | ⟨err, -, h⟩
    · rw [List.drop_length] at e2; cases pure_some e2; exact h
    · exact h
/-- The same for a fold that gave a value. -/
theorem loop_calm (body : Span × σ → Result (ControlFlow (Span × σ) ρ)) (l : List α) (f : τ → α → Turn τ)
    (R : ℕ → σ → τ → run.Run → Prop) (post : ρ → Prop) (a b : Usize) (s : σ) {t t'} (hab : b.val = a.val + l.length)
    (e : l.foldlM f t r = some (.ok t', r')) (h0 : R 0 s t r)
    (hs : ∀ (i : Usize) k it it' s t r x t₁ r₁, i.val = a.val + k → l[k]? = some x → nextOf it = ok (some i, it') → R k s t r →
      f t x r = some (.ok t₁, r₁) → body (it, s) ⦃ u => ∃ s', u = cont (it', s') ∧ R (k + 1) s' t₁ r₁ ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → R l.length s t' r' → body (it, s) ⦃ u => ∃ y, u = .done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun i s => ∃ k t r, i = a.val + k ∧ (l.drop k).foldlM f t r = some (.ok t', r') ∧ R k s t r) post a b s
    (by omega) ⟨0, t, r, rfl, e, h0⟩ ?_ ?_
  · rintro i it it' s hi en ⟨k, t, c, e1, e2, h⟩
    have hk : k < l.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.foldlM_cons] at e2
    obtain ⟨t₁, c₁, u, v⟩ := bind_value e2
    refine spec_mono (hs i k it it' s t c _ t₁ c₁ e1 (List.getElem?_eq_getElem hk) en h u) ?_
    rintro _ ⟨s', rfl, h'⟩
    exact ⟨s', rfl, k + 1, t₁, c₁, by omega, v, h'⟩
  · rintro it it' s en ⟨k, t, c, e1, e2, h⟩
    obtain rfl : k = l.length := by omega
    rw [List.drop_length] at e2
    cases pure_some e2
    exact hd it it' s en h

end Refine.Serac.Proof
