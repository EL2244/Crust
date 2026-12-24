import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Good
/-! # The whole protocol is the environment beside the argument -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed Tied Took Wp blocks radius stepAt took took_none took_other)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (imp maps)
end Glaze.Game.At228.Argument.Host.Tied
namespace Glaze.Game.At228.Argument.Host.Wp
export Glaze.Game.Argument.Host.Wp (tied)
end Glaze.Game.At228.Argument.Host.Wp
noncomputable section
namespace Glaze.Game.At228.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) (cap : ℕ) {α : Type}

/-- The oracles of the argument, drawn as they are read. -/
def drawn : (z : Ora₃ Γ) → Table₃ Γ → PMF (z.Ans × Table₃ Γ) := (Env.random Ora₃.law).answer
/-- All oracles, where those of the argument alone are still random. -/
def hash₃ : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → Table₃ Γ → PMF (Hashes₃ Γ y × Table₃ Γ)
  | .inl x, T => .pure (g (.inl x), T)
  | .inr (.inl z), T => .pure (g (.inr z), T)
  | .inr (.inr z), T => drawn z T
abbrev Mades (Γ : Setting) := B32 × Party Γ.ρ → Option Made
def realHost : (x : Ora₃ Γ ⊕ Use Γ) → (Noted Γ × Mades Γ) × Table₃ Γ → PMF (Uses Γ x × (Noted Γ × Mades Γ) × Table₃ Γ) :=
  under drawn (serving C cap (fun z s => (·, s) <$> ora₃ z) arguing)
theorem real_use {C cap} {x : Use Γ} {n m T} (h : Noted.Allows n C cap x) : lawWith (realHost C cap) (use x) ((n, m), T) =
    (lawWith drawn (arguing n x m) T).map fun r => (r.1.1, (n.after x, r.1.2), r.2) := by
  simp only [use, lawWith_call, realHost, under, serving, if_pos h, lawWith_map, PMF.map_comp]; rfl
/-- What lies below a party in the game. -/
def linked (i : Party Γ.ρ) := under (hash₃ g) ((scheme₃ Γ).link (· ∈ C) i)
theorem law_proving (i : Party Γ.ρ) (p : Code₃ Γ α) (z : Ideal Γ) (T) :
    lawWith (linked g C i) (proving p) (z, T) = (lawWith drawn p T).map fun r => (r.1, z, r.2) := by
  rw [proving, lawWith_via, ← lawWith_abs (h := drawn) (fun T => (z, T))]
  intro x T
  simp only [lawWith_call, linked, under, Scheme.link, lawWith_map, hash₃, PMF.map_comp]; rfl
variable (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening)
def partyHost (x : Ask₂ Γ) := under (linked g C i) (argue i os) (.inr x)
theorem law_step (run x s u) : lawWith (under (linked g C i) (argue i os)) (step₂ i run x s) u =
    lawWith (partyHost g C i os) (stepAt g i run x s) u := by
  rw [stepAt, lawWith_via]; congr 1; funext y u
  rcases y with (y | y) | y
  · simp only [under, argue, lawWith_map, lawWith_call, linked, Scheme.link, hash₃, PMF.pure_map]; rfl
  · simp only [under, argue, lawWith_map, lawWith_call, linked, Scheme.link, hash₃, PMF.pure_map]; rfl
  · exact (lawWith_call (partyHost g C i os) y u).symm
/-- What a party keeps for the argument fits coins and pools. -/
def Stores (e : Kept) (z : Ideal Γ) (m : Mades Γ) : Prop := (∀ id, e.2 id = m (id, i)) ∧ ∀ id, Took z id i → e.1 id = blocks z id
/-- The relation inside a step. -/
def InStep (m₀ : Mades Γ) (G : Ghost Γ) (u : (Kept × Option Opening) × Ideal Γ × Table₃ Γ)
    (v : (Ideal Γ × Option Opening) × (Noted Γ × Mades Γ) × Table₃ Γ) : Prop :=
  G = (v.1.1, v.2.1.1) ∧ u.2.1 = v.1.1 ∧ u.1.2 = v.1.2 ∧ u.2.2 = v.2.2 ∧ Stores i u.1.1 v.1.1 v.2.1.2 ∧ ∀ id l, l ≠ i → v.2.1.2 (id, l) = m₀ (id, l)
theorem real_call (m₀) (x : Ask₂ Γ) (G u v) (ready : Ready C cap i x G) (rel : InStep i m₀ G u v) :
    Tied (fun r r' => r.1 = r'.1 ∧ ∃ G', Goes C i x G r.1 G' ∧ InStep i m₀ G' r.2 r'.2) (partyHost g C i os x u)
      (under (realHost C cap) (using' C i os) x v) := by
  obtain ⟨⟨e, o⟩, z, T⟩ := u
  obtain ⟨⟨z', o'⟩, ⟨n, m⟩, T'⟩ := v
  obtain ⟨rfl, rfl, rfl, rfl, st, far⟩ : G = (z', n) ∧ z = z' ∧ o = o' ∧ T = T' ∧ Stores i e z' m ∧ ∀ id l, l ≠ i → m (id, l) = m₀ (id, l) := rel
  have still : InStep i m₀ (z, n) ((e, o), z, T) ((z, o), (n, m), T) := ⟨rfl, rfl, rfl, rfl, st, far⟩
  cases x with
  | make | bind => simp only [partyHost, under, argue, using', lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨trivial, _, rfl, still⟩
  | take id S B =>
    simp only [partyHost, under, argue, using', lawWith_map, lawWith_call, linked, Scheme.link, lawWith_sample, PMF.map_comp]
    refine Tied.maps _ fun ⟨c, z'⟩ hr => ⟨rfl, (z', n), ⟨hr, rfl⟩, rfl, rfl, rfl, rfl, ⟨st.1, fun id' tk => ?_⟩, far⟩
    rcases c with _ | c
    · obtain rfl := took_none hr; exact st.2 id' tk
    · simp only [Function.comp, reduceCtorEq, if_false]
      by_cases e' : id' = id
      · subst e'; rw [update_self]; exact (took hr).2.2.symm
      · obtain ⟨a, b⟩ := took_other hr e'
        rw [update_of_ne e', a]; exact st.2 id' (b ▸ tk)
  | commit id f =>
    simp only [partyHost, under, argue, using', lawWith_map, real_use ready.2, arguing, st.2 id ready.1]
    rw [law_proving]; simp only [PMF.map_comp]
    refine Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, ⟨fun id' => ?_, st.2⟩, fun id' l hl => ?_⟩
    · by_cases e' : id' = id
      · subst e'; simp
      · simpa [update_of_ne e', update_of_ne (show (id', i) ≠ (id, i) by simpa using e')] using st.1 id'
    · simpa [update_of_ne (show (id', l) ≠ (id, i) by simp [hl])] using far id' l hl
  | accept r =>
    simp only [partyHost, under, argue, using', lawWith_map, real_use (x := .accept r _) ready, arguing, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨trivial, _, rfl, rfl, rfl, rfl, rfl, st, far⟩
  | prove r c radius =>
    simp only [partyHost, under, argue, using', lawWith_map, real_use (x := .prove r.1 i c radius) ready, arguing, PMF.map_comp, st.1]
    cases m (r.1, i)
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, st, far⟩
    · simp only [Option.elim_some]
      rw [law_proving]; simp only [PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, st, far⟩
  | verify r c =>
    simp only [partyHost, under, argue, using']
    rcases os r.2.1 with _ | y
    · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, _, rfl, still⟩
    · simp only [Option.elim_some, lawWith_map, real_use (x := .verify r c y) ready.2.2, arguing, show n.size r.1 = _ from ready.2.1,
        Option.getD_some, st.2 _ ready.1]
      rw [law_proving]; simp only [PMF.map_comp]
      exact Tied.maps _ fun r _ => ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, st, far⟩

variable (Qa Qs Qr : ℕ) (k : Public)
/-- The relation between the game and the environment beside the argument. -/
def Real (u : Config (scheme₃ Γ) × Table₃ Γ) (v : Run Γ × (Noted Γ × Mades Γ) × Table₃ Γ) : Prop :=
  Good C k v.1 v.2.1.1 ∧ u.1.log = v.1.log ∧ u.1.shared = v.1.coins ∧ u.2 = v.2.2 ∧
    ∀ l ∉ C, (u.1.state l).1 = v.1.state l ∧ Stores l (u.1.state l).2 v.1.coins v.2.1.2
theorem real_move (tame : g.Tame) (x : Move (scheme₃ Γ)) (u v) (rel : Real C k u v) :
    Tied (fun r r' => r.1 = r'.1 ∧ Real C k r.2 r'.2) (under (hash₃ g) (model₃ Γ Qa Qs Qr).answer x u)
      (under (realHost C (Γ.ρ.N * Qa)) (hosting g C Qa Qs Qr) x v) := by
  obtain ⟨⟨log, state, z⟩, T⟩ := u
  obtain ⟨w, ⟨n, m⟩, T'⟩ := v
  obtain ⟨good, rfl, rfl, rfl, st⟩ : Good C k w n ∧ log = w.log ∧ z = w.coins ∧ T = T' ∧
    ∀ l ∉ C, (state l).1 = w.state l ∧ Stores l (state l).2 w.coins m := rel
  have still : Real C k (⟨w.log, state, w.coins⟩, T) (w, (n, m), T) := ⟨good, rfl, rfl, rfl, st⟩
  cases x with
  | oracle y =>
    rcases y with y | y | y <;>
      simp only [under, Model.answer, hosting, lawWith_map, lawWith_call, hash₃, lawWith_pure, PMF.pure_map, realHost, serving, ora₃, PMF.map_comp]
    · exact Coupled.pure ⟨rfl, still⟩
    · exact Coupled.pure ⟨rfl, still⟩
    · exact Tied.maps _ fun r _ => ⟨rfl, good, rfl, rfl, rfl, st⟩
  | corrupt i =>
    simp only [under, Model.answer, hosting, lawWith_pure, PMF.pure_map, model₃, Model.static, false_and, if_false]
    exact Coupled.pure ⟨rfl, still⟩
  | ideal c x =>
    simp only [under, Model.answer, hosting, good.bad]
    by_cases hc : ∀ l ∈ c, l ∈ C
    · simp only [if_pos hc, lawWith_map, lawWith_sample, PMF.map_comp]
      refine Tied.maps _ fun r hr => ⟨rfl, good.coins hc hr, rfl, rfl, rfl, fun l hl => ⟨(st l hl).1, (st l hl).2.1, fun id tk => ?_⟩⟩
      have a := (coins_grow hr good.sized).1
      have tk' := (a.others l fun e => hl (hc l e)).2.2 id tk
      exact ((st l hl).2.2 id tk').trans (a.blocks id tk'.ne).2.symm
    · simp only [if_neg hc, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
  | step i run x =>
    simp only [under, Model.answer, hosting, good.bad]
    by_cases may : May C Qa Qs Qr w.log i run x
    swap
    · rw [if_neg may, if_neg (by exact may)]; simp only [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
    rw [if_pos may, if_pos (by exact may), lawWith_sample_seq]
    refine (congrArg (fun p => Tied _ (PMF.map _ p) _) (PMF.pure_bind ..)).mpr ?_
    by_cases ne : Empty₃ x
    · simp only [if_pos ne, serve_pure, pure_bind, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, good.skip, rfl, rfl, rfl, by simpa only [Run.stepped, update_eq_self] using st⟩
    simp only [if_neg ne, serve_map, bind_map_left, bind_pure_comp, lawWith_map, lawWith_serve, PMF.map_comp]
    refine Coupled.map (Tied.imp (p := lawWith (under (linked g C i) (argue i (Input.came x))) _ _) (by
      rw [law_step, (st i may.1).1]
      exact Wp.tied (real_call g C _ i _ m) (steps tame may.1 (good.sound i may.1) good.sized (good.room may ne))
        ⟨rfl, rfl, rfl, rfl, (st i may.1).2, fun _ _ _ => rfl⟩) ?_)
    rintro ⟨⟨y, s⟩, ⟨e, o⟩, z, T⟩ ⟨r', ⟨z', o'⟩, ⟨n', m'⟩, T'⟩ ⟨rfl, G, a, rfl, rfl, rfl, rfl, st', far⟩
    refine ⟨rfl, good.step a, rfl, rfl, rfl, fun l hl => ?_⟩
    by_cases e' : l = i
    · subst e'; simp only [Function.comp, Run.stepped, update_self]; exact ⟨trivial, st'⟩
    · simp only [Function.comp, Run.stepped, update_apply, e', if_false]
      refine ⟨(st l hl).1, fun id => ((st l hl).2.1 id).trans (far id l e').symm, fun id tk => ?_⟩
      have tk' := (a.grows.others l fun e => e' (Option.some_inj.1 e).symm).2.2 id tk
      exact ((st l hl).2.2 id tk').trans (a.grows.blocks id tk'.ne).2.symm

end Glaze.Game.At228.Argument.Host
