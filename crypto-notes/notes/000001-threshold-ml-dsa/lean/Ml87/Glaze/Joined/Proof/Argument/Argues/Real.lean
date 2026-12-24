import Ml87.Glaze.Joined.Proof.Argument.Argues.Good
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Real` at the constants of ML-DSA-87.
/-! # The whole protocol is the environment beside the argument -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) (cap : ℕ) {α : Type}
attribute [local irreducible] HashTree.grow each

theorem leaves_seq {Q β : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem pool_key (id) (i : Party Γ.ρ) (K B k e) : Leaves (·.key = k) (commitPool id i K B k e) := by
  unfold commitPool
  iterate 4 refine leaves_seq fun _ => ?_
  rfl
theorem law_via_as {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} {H : (y : Q') → τ → PMF (R' y × τ)} {e : (x : Q) → Prog Q' R' (R x)}
    (H' : (x : Q) → τ → PMF (R x × τ)) (he : ∀ x t, lawWith H (e x) t = H' x t) (p : Prog Q R α) (t) : lawWith H (p.via e) t = lawWith H' p t := by
  rw [lawWith_via]; congr 1; funext x t; exact he x t
/-- The oracles of the argument, drawn as they are read. -/
def drawn : (z : Ora₃ Γ) → Table₃ Γ → PMF (z.Ans × Table₃ Γ) := (Env.random Ora₃.law).answer
/-- All oracles, where those of the argument alone are still random. -/
def hash₃ : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Table₃ Γ → PMF (Hashes₃ Γ y × Table₃ Γ)
  | .inl x, T => .pure (g (.inl x), T)
  | .inr (.inl z), T => .pure (g (.inr z), T)
  | .inr (.inr z), T => drawn z T
abbrev Mades (Γ : Setting) := Sid × Party Γ.ρ → Option Made
def realHost : (x : Ora₃ Γ ⊕ Use Γ) → (Noted Γ × Mades Γ) × Table₃ Γ → PMF (Uses Γ x × (Noted Γ × Mades Γ) × Table₃ Γ) :=
  under drawn (serving C cap (fun z s => (·, s) <$> ora₃ z) arguing)
theorem real_use {C cap} {x : Use Γ} {n m T} (h : Noted.Allows n C cap x) : lawWith (realHost C cap) (use x) ((n, m), T) =
    (lawWith drawn (arguing n x m) T).map fun r => (r.1.1, (n.after x, r.1.2), r.2) := by
  simp only [use, lawWith_call, realHost, under, serving, if_pos h, lawWith_map, PMF.map_comp]; rfl
/-- What lies below a party in the game. -/
def below (S : Session Γ) (i : Party Γ.ρ) : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Run Γ) → S.State × Table₃ Γ →
    PMF (Two (Hashes₃ Γ) Run.Ans y × S.State × Table₃ Γ)
  | .inl y, u => (hash₃ g y u.2).map fun r => (r.1, u.1, r.2)
  | .inr x, u => (S.own (· ∈ C) i x u.1).map fun r => (r.1, r.2, u.2)
theorem law_proving (i : Party Γ.ρ) (p : Code₃ Γ α) (z : S.State) (T) :
    lawWith (below g C S i) (proving p) (z, T) = (lawWith drawn p T).map fun r => (r.1, z, r.2) := by
  rw [proving, lawWith_via, ← lawWith_abs (h := drawn) (fun T => (z, T))]
  intro x T
  simp only [lawWith_call, below, hash₃]
variable (i : Party Γ.ρ) (os : Party Γ.ρ → Option Evidence)
def partyHost (S : Session Γ) (x : Ask₂ Γ) := under (below g C S i) (argue i os) (.inr x)
theorem law_step (run x s u) : lawWith (under (below g C S i) (argue i os)) (step₂ false i run x s) u =
    lawWith (partyHost g C i os S) (stepAt g i run x s) u := by
  rw [stepAt, lawWith_via]; congr 1; funext y u
  rcases y with (y | y) | y
  · simp only [under, argue, lawWith_map, lawWith_call, below, hash₃, PMF.pure_map]; rfl
  · simp only [under, argue, lawWith_map, lawWith_call, below, hash₃, PMF.pure_map]; rfl
  · exact (lawWith_call (partyHost g C i os S) y u).symm
/-- What a party keeps for the argument fits the notes and the pools. -/
def Stores (e : Kept) (o : Own) (m : Mades Γ) : Prop := (∀ id, e.2 id = m (id, i)) ∧ o.1 = e.1 ∧ ∀ id, o.2 id = (e.2 id).map (·.key)
/-- The relation inside a step. -/
def InStep (m₀ : Mades Γ) (G : Ghost S) (u : (Kept × Option Evidence) × S.State × Table₃ Γ) (v : Mid S × (Noted Γ × Mades Γ) × Table₃ Γ) : Prop :=
  G = (v.1.1, v.1.2.1, v.2.1.1) ∧ u.2.1 = v.1.1 ∧ u.1.2 = v.1.2.2 ∧ u.2.2 = v.2.2 ∧ Stores i u.1.1 v.1.2.1 v.2.1.2 ∧ ∀ id l, l ≠ i → v.2.1.2 (id, l) = m₀ (id, l)
theorem real_call (m₀) (x : Ask₂ Γ) (G : Ghost S) (u v) (ready : Ready C cap i x G) (rel : InStep i m₀ G u v) :
    Tied (fun r r' => r.1 = r'.1 ∧ ∃ G', Goes C i True x G r.1 G' ∧ InStep i m₀ G' r.2 r'.2) (partyHost g C i os S x u)
      (under (realHost C cap) (using' C i os) x v) := by
  obtain ⟨⟨⟨K, e⟩, π⟩, z, T⟩ := u
  obtain ⟨⟨z', ⟨K', ks⟩, π'⟩, ⟨n, m⟩, T'⟩ := v
  obtain ⟨rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩ : G = (z', (K', ks), n) ∧ z = z' ∧ π = π' ∧ T = T' ∧
    ((∀ id, e id = m (id, i)) ∧ K' = K ∧ ∀ id, ks id = (e id).map (·.key)) ∧ ∀ id l, l ≠ i → m (id, l) = m₀ (id, l) := rel
  have still : InStep i m₀ (z, (K', ks), n) (((K', e), π), z, T) ((z, (K', ks), π), (n, m), T) := ⟨rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩
  rcases x with x | x
  · cases x <;> simp only [partyHost, under, argue, using', lawWith_map, lawWith_call, below, lawWith_sample, PMF.map_comp] <;>
      exact Tied.maps _ fun r hr => ⟨by first | rfl | trivial, (r.2, _), ⟨hr, rfl⟩, rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩
  cases x with
  | bind => simp only [partyHost, under, argue, using', lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨trivial, _, rfl, still⟩
  | commit id B κ ν f =>
    simp only [partyHost, under, argue, using', lawWith_map, real_use (x := .commit id i (K' id) B (κ, ν) f) ready, arguing]
    rw [law_proving]; simp only [PMF.map_comp]
    refine Tied.maps _ fun r hr => ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, ⟨fun id' => ?_, rfl, fun id' => ?_⟩, fun id' l hl => ?_⟩
    · by_cases e' : id' = id
      · subst e'; simp
      · simpa [update_of_ne e', update_of_ne (show (id', i) ≠ (id, i) by simpa using e')] using st id'
    · by_cases e' : id' = id
      · subst e'
        have : r.1.key = (κ, ν) := lawWith_leaves (pool_key ..) _ r hr
        simp [this]
      · simpa [update_of_ne e'] using st' id'
    · simpa [update_of_ne (show (id', l) ≠ (id, i) by simp [hl])] using far id' l hl
  | accept id l x =>
    simp only [partyHost, under, argue, using', lawWith_map, real_use (x := .accept id l (K' id) x) ready, arguing, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨trivial, _, rfl, rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩
  | prove r c radius =>
    simp only [partyHost, under, argue, using', lawWith_map, real_use (x := .prove r.1 i c radius) ready, arguing, PMF.map_comp, st]
    cases m (r.1, i)
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩
    · simp only [Option.elim_some]
      rw [law_proving]; simp only [PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩
  | proveKey r c =>
    obtain ⟨al, κ, e₁, e₂⟩ := ready
    obtain ⟨y, e₃, rfl⟩ := Option.map_eq_some_iff.1 ((st' r.1).symm.trans e₁)
    simp only [partyHost, under, argue, using', lawWith_map, real_use al, arguing, PMF.map_comp, e₃, ← st, Option.elim_some]
    rw [law_proving]; simp only [PMF.map_comp, Made.proveKey, if_pos e₂, lawWith_map]
    exact Tied.maps _ fun r _ => ⟨rfl, _, ⟨fun _ => rfl, rfl⟩, rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩
  | verify r c =>
    simp only [partyHost, under, argue, using']
    rcases (os r.2.1).bind Sum.getLeft? with _ | y
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, still⟩
    · simp only [Option.elim_some, lawWith_map, real_use (ready.2 y), arguing, show n.size r.1 = _ from ready.1, Option.getD_some]
      rw [law_proving]; simp only [PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩
  | verifyKey r c =>
    simp only [partyHost, under, argue, using']
    rcases (os r.2.1).bind Sum.getRight? with _ | y
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, still⟩
    · simp only [Option.elim_some, lawWith_map, real_use (ready y), arguing]
      rw [law_proving]; simp only [PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, ⟨st, rfl, st'⟩, far⟩

variable (Qa Qs : ℕ) (k : Public) (f : S.State → Sid → Option (Order Γ))
/-- The relation between the game and the environment beside the argument. -/
def Real (u : Config (scheme₃ Γ S) × Table₃ Γ) (v : Play S × (Noted Γ × Mades Γ) × Table₃ Γ) : Prop :=
  Good C cap f k v.1 v.2.1.1 ∧ ¬ v.1.dead ∧ u.1.log = v.1.log ∧ u.1.shared = v.1.z ∧ u.2 = v.2.2 ∧
    ∀ l ∉ C, (u.1.state l).1 = v.1.state l ∧ Stores l (u.1.state l).2 (v.1.own l) v.2.1.2
theorem real_move (base : Base g C f) (x : Move (scheme₃ Γ S)) (u v) (rel : Real C (Γ.ρ.N * Qa) k f u v) :
    Tied (fun r r' => r.1 = r'.1 ∧ Real C (Γ.ρ.N * Qa) k f r.2 r'.2) (under (hash₃ g) (model₃ Γ S Qa Qs).answer x u)
      (under (realHost C (Γ.ρ.N * Qa)) (hosting g C Qa Qs) x v) := by
  obtain ⟨⟨log, state, z⟩, T⟩ := u
  obtain ⟨w, ⟨n, m⟩, T'⟩ := v
  obtain ⟨good, live, rfl, rfl, rfl, st⟩ : Good C (Γ.ρ.N * Qa) f k w n ∧ ¬ w.dead ∧ log = w.log ∧ z = w.z ∧ T = T' ∧
    ∀ l ∉ C, (state l).1 = w.state l ∧ Stores l (state l).2 (w.own l) m := rel
  have still : Real C (Γ.ρ.N * Qa) k f (⟨w.log, state, w.z⟩, T) (w, (n, m), T) := ⟨good, live, rfl, rfl, rfl, st⟩
  cases x with
  | oracle y =>
    rcases y with y | y | y <;>
      simp only [under, Model.answer, hosting, lawWith_map, lawWith_call, hash₃, lawWith_pure, PMF.pure_map, realHost, serving, ora₃, PMF.map_comp]
    · exact Coupled.pure ⟨rfl, still⟩
    · exact Coupled.pure ⟨rfl, still⟩
    · exact Tied.maps _ fun r _ => ⟨rfl, good, live, rfl, rfl, rfl, st⟩
  | corrupt i =>
    simp only [under, Model.answer, hosting, lawWith_pure, PMF.pure_map, model₃, Model.static, false_and, if_false]
    exact Coupled.pure ⟨rfl, still⟩
  | ideal c x =>
    simp only [under, Model.answer, hosting, good.bad]
    by_cases hc : ∀ l ∈ c, l ∈ C
    · simp only [if_pos hc, lawWith_map, lawWith_sample, PMF.map_comp]
      exact Tied.maps _ fun r hr => ⟨rfl, good.moved base.orders hr, live, rfl, rfl, rfl, st⟩
    · simp only [if_neg hc, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
  | step i run x =>
    simp only [under, Model.answer, hosting, good.bad]
    by_cases may : May C Qa Qs w.log i run x
    swap
    · rw [if_neg may, if_neg (by exact may)]; simp only [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
    rw [if_pos may, if_pos (by exact may), lawWith_sample_seq]
    refine (congrArg (fun p => Tied _ (PMF.map _ p) _) (PMF.pure_bind ..)).mpr ?_
    simp only [serve_map, bind_pure_comp, lawWith_map, lawWith_serve, PMF.map_comp]
    rw [law_via_as (below g C S i) fun y u => by
      rcases y with y | y <;> refine (lawWith_call ..).trans ?_ <;>
        simp only [under, Scheme.link, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp] <;> rfl]
    simp only [step₃, lawWith_map, lawWith_serve, PMF.map_comp]
    refine Coupled.map (Tied.imp (p := lawWith (under (below g C S i) (argue i (Input.came x))) _ _) (by
      rw [law_step, (st i may.1).1]
      exact Wp.tied (real_call g C _ i _ m) (steps base may.1 (good.sound i may.1) good.sized (good.room may))
        ⟨rfl, rfl, rfl, rfl, (st i may.1).2, fun _ _ _ => rfl⟩) ?_)
    rintro ⟨⟨y, s⟩, ⟨e, π⟩, z, T⟩ ⟨r', ⟨z', o', π'⟩, ⟨n', m'⟩, T'⟩ ⟨rfl, G, a | a, rfl, rfl, rfl, rfl, st', far⟩
    swap; · exact (a.1 trivial).elim
    refine ⟨rfl, good.step a, fun c => c.elim live a.alive, rfl, rfl, rfl, fun l hl => ?_⟩
    by_cases e' : l = i
    · subst e'; simp only [Function.comp, Play.stepped, update_self]; exact ⟨trivial, st'⟩
    · simp only [Function.comp, Play.stepped, update_apply, e', if_false]
      exact ⟨(st l hl).1, fun id => ((st l hl).2.1 id).trans (far id l e').symm, (st l hl).2.2⟩

end Glaze.Game.Joined.Arguing
