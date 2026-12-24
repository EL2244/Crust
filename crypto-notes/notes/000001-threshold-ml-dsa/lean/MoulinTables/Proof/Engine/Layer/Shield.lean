import MoulinTables.Proof.Engine.Layer.Plan
import MoulinTables.Proof.Engine.Layer.ShieldFunc
import MoulinTables.Proof.Engine.Opened.StepMemory
import MoulinTables.Proof.Engine.Opened.Counts

/-! # The shield changes nothing over layer and functionality, if the hidden streams hold its table -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Layer
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Step
open MoulinCores.Run.Enters (both)
open Setup.Setting (Gate)

section General
variable {Q Q' σ τ α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem calls_of_map {o : Q → Bool} {f : α → β} {x : Prog Q R α} {n} (h : (f <$> x).Calls o n) : x.Calls o n := by
  induction x generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_and {J J' : α → Prop} {x : Prog Q R α} (h : Leaves J x) (h' : Leaves J' x) : Leaves (fun a => J a ∧ J' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask c k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_quiet {o : Q → Bool} {J : σ → Prop} {k : (c : Q) → σ → Prog Q' R' (R c × σ)} (e : ∀ c s, o c = false → J s → Leaves (fun r => J r.2) (k c s))
    {x : Prog Q R α} (h : x.Calls o 0) {s} (j : J s) : Leaves (fun r => J r.2) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact j
  | draw l f ih => exact fun b => ih b (h b) j
  | ask c f ih => exact leaves_bind (e c s (by simpa using h.1) j) fun r a => ih r.1 (by simpa using h.2 r.1) a
/-- Two hosts that agree under an invariant, up to a map of states, agree on whole runs. -/
theorem serve_under {k : (c : Q) → σ → Prog Q' R' (R c × σ)} {k' : (c : Q) → τ → Prog Q' R' (R c × τ)} (a : σ → τ) (J : σ → Prop)
    (e : ∀ c s, J s → (fun r => (r.1, a r.2)) <$> k c s = k' c (a s) ∧ Leaves (fun r => J r.2) (k c s)) (x : Prog Q R α) {s} (j : J s) :
    (fun r => (r.1, a r.2)) <$> x.serve k s = x.serve k' (a s) := by
  induction x using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih _ j]
  | hc c f ih =>
    simp only [serve_seq, serve_call, ← (e _ _ j).1, bind_map_left, map_bind]
    exact bind_leaves (e _ _ j).2 fun r hr => ih _ hr
end General

variable {G : Setting} [G.Chosen] (V : Build G) (X : G.Profile) (M : G.Program → G.Matching) (x₀ : V.S.Other) (S : Finset G.H)
abbrev Below := Full V.S V.O.simulator × G.Func
variable (k : G.Dg → G.Sets → G.Stream) (F : V.P.Dg → V.S.short.Fn) (g : V.S.long.Streams)
abbrev layer := lay V.T X V.I M V.O.opens V.O.simulator F g
/-- The functionality with the table of known streams. -/
def bottom (c : Late G) (f : G.Func) : Prog G.Hash (Hash.Ans G) (c.Ans × G.Func) := (showing k c).serve (both X M) f
/-- Layer and functionality. -/
def deep (c : V.Call) (s : Below V) : Prog G.Hash (Hash.Ans G) (c.Ans V.O.Ans × Below V) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer V X M F g c s.1).serve (bottom X M k) s.2
/-- The hidden streams, with the table `κ` under the label. -/
def mix (κ : G.KeyName → V.S.long.Out x₀) : V.S.long.Streams
  | .inl u => g (.inl u)
  | .inr (a, x) => if h : x₀ = x ∧ a ∈ hiddenKeys {G.plus} then h.1 ▸ κ a else g (.inr (a, x))
variable (κ : G.KeyName → V.S.long.Out x₀)

/-! ## The steps of the layer -/
def lateDraw : Late G → Bool | .inl c => isDraw c | _ => false
theorem layer_quiet (c : V.Call) (hc : ∀ j z, c ≠ .inl (.inr (.draw j z))) (s) : (layer V X M F g c s).Calls lateDraw 0 := by
  have a := host_calls V.T X V.I M V.O.opens V.O.simulator F g lateDraw (fun _ => rfl) (fun _ _ _ => rfl) rfl (lk := 0) (fun _ => le_rfl) c (s.1, s.2.1)
  have b : (host V.T X V.I M V.O.opens V.O.simulator F g c (s.1, s.2.1)).Calls (Sum.elim lateDraw fun _ => false) 0 := a.mono (by
    rcases c with (_ | (c | _ | _ | _ | _)) | _ <;> try exact le_rfl
    · cases c <;> exact le_rfl
    · exact absurd rfl (hc _ _))
  refine calls_of_map (host_keeps V.T X V.I M V.O.opens V.O.simulator F g c (s.1, s.2.1) s.2.2 ▸ zero_serve ?_ b _)
  rintro (z | z) t e
  · exact (Calls.call_zero (o := lateDraw) (x := z) e 0).map
  · simp only [keeps]; split
    exacts [trivial, (Calls.sample _ _).map]
/-- An admitted run stays. -/
theorem gate_runs (c) (t : Gate G V.P) : Leaves (fun r => ∀ j, (t.runs j).isSome → (r.2.runs j).isSome) (Specified.gate (RB := V.O.Ans) V.T c t) := by
  rcases c with (c | n | ⟨n, l, y⟩) | c | ⟨j, z⟩ | ⟨j, n⟩ | ⟨j, a, x⟩ | z | _
  · exact fun _ _ => id
  · intro a
    obtain _ | a := a
    · exact fun _ => id
    · show ∀ j, _ → _; dsimp only; split <;> exact fun _ => id
  · refine Run.Local.leaves_ite (fun a => ?_) fun _ _ => id
    obtain _ | a := a
    · exact fun _ => id
    · exact Run.Local.leaves_ite (fun _ => id) fun _ _ => id
  · exact fun _ _ => id
  · exact Run.Local.leaves_ite (fun _ _ => id) fun _ => id
  · intro a
    obtain _ | a := a
    · exact fun _ => id
    · refine Run.Local.leaves_ite (fun _ l h => ?_) fun _ => id
      show (update t.runs j (some n) l).isSome
      by_cases e : l = j
      exacts [by rw [e, update_self]; rfl, by rwa [update_of_ne e]]
  · simp only [Specified.gate]; split
    exacts [Run.Local.leaves_ite (fun _ _ => id) fun _ => id, fun _ => id]
  · exact fun _ _ => id
  · exact fun _ _ => id
theorem layer_runs (c : V.Call) (s) : Leaves (fun r => ∀ j, (s.1.1.runs j).isSome → (r.2.1.1.runs j).isSome) (layer V X M F g c s) := by
  refine leaves_map' (leaves_served (J := fun r => ∀ j, (s.1.1.runs j).isSome → (r.2.1.runs j).isSome) ?_ _ _) fun _ h => h
  rcases c with c | ⟨x, κ, (_ | _ | _ | _ | _) | l⟩
  · exact leaves_map' (leaves_served (gate_runs V c _) _ _) fun _ h => h
  · exact leaves_map _ fun _ _ => id
  all_goals exact fun _ => id
theorem clerk_mix (c) (hc : ∀ i m a x, c ≠ .inr (.stream i m a x)) (s) :
    clerk V.T X V.I M V.O.opens V.O.simulator F (mix V x₀ g κ) c s = clerk V.T X V.I M V.O.opens V.O.simulator F g c s := by
  rcases c with c | x | ⟨c, runs⟩ | ⟨j, z⟩ | _ | z | ⟨i, n, u, _⟩
  · rfl
  · simp only [clerk]; rfl
  · cases c <;> rfl
  · rfl
  · exact absurd rfl (hc _ _ _ _)
  · rfl
  · cases u <;> rfl
def downStream : (V.O.Post ⊕ V.P.Look) ⊕ Down V.S V.P → Bool | .inr (.stream ..) => true | _ => false
theorem serve_quiet {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {k k' : (c : Q) → σ → Prog Q' R' (R c × σ)}
    (e : ∀ c s, o c = false → k c s = k' c s) {x : Prog Q R α} (h : x.Calls o 0) (s) : x.serve k s = x.serve k' s := by
  induction x generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) s)
  | ask c f ih =>
    show (k c s).bind _ = (k' c s).bind _
    rw [e c s (by simpa using h.1)]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using h.2 r.1) r.2)
theorem gate_quiet (c) (hc : ∀ j a x, c ≠ .inr (.stream j a x)) (t : Gate G V.P) : (Specified.gate (RB := V.O.Ans) V.T c t).Calls (downStream V) 0 := by
  rcases c with (c | n | ⟨n, l, y⟩) | c | ⟨j, z⟩ | ⟨j, n⟩ | ⟨j, a, x⟩ | z | _
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Calls.ite ⟨le_rfl, fun a => ?_⟩ ⟨le_rfl, fun _ => trivial⟩
    obtain _ | a := a
    exacts [trivial, Calls.ite trivial ⟨le_rfl, fun _ => trivial⟩]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Calls.ite ⟨le_rfl, fun _ => trivial⟩ trivial
  · refine ⟨le_rfl, fun a => ?_⟩
    obtain _ | a := a
    exacts [trivial, Calls.ite ⟨le_rfl, fun _ => trivial⟩ trivial]
  · exact absurd rfl (hc _ _ _)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem layer_mix (c : V.Call) (hc : ∀ j a x, c ≠ .inl (.inr (.stream j a x))) (s) : layer V X M F (mix V x₀ g κ) c s = layer V X M F g c s := by
  rcases c with c | ⟨x, κ, (_ | _ | _ | _ | _) | l⟩
  · simp only [layer, lay, counter]
    rw [serve_quiet (o := downStream V) (fun c s e => clerk_mix V X M x₀ F g κ c (by rintro _ _ _ _ rfl; cases e) s)
      (gate_quiet V c (fun j a x e => hc j a x (e ▸ rfl)) _)]
  all_goals rfl
/-- A read under a key that is not hidden, or under another label. -/
theorem layer_other {j a x} (h : ¬ (x₀ = x ∧ a ∈ hiddenKeys {G.plus})) (s) :
    layer V X M F (mix V x₀ g κ) (.inl (.inr (.stream j a x))) s = layer V X M F g (.inl (.inr (.stream j a x))) s := by
  have e : mix V x₀ g κ (.inr (a, x)) = g (.inr (a, x)) := dif_neg h
  simp only [layer, lay, counter, Specified.gate]
  split
  · split
    · simp only [serve_map, ← call.eq_1, serve_call, clerk, e]
    · rfl
  · rfl
/-- A read under a hidden key. -/
theorem layer_hidden {j a x} (h : a ∈ hiddenKeys {G.plus}) (s) : layer V X M F g (.inl (.inr (.stream j a x))) s =
    pure (if (s.1.1.runs j).isSome ∧ Has j a then some (g (.inr (a, x))) else none, s) := by
  simp only [layer, lay, counter, Specified.gate]
  split
  · rename_i m e
    split
    · rename_i b
      simp only [serve_map, ← call.eq_1, serve_call, clerk, if_pos h, e, b, Option.isSome_some, and_self, if_true]
      rfl
    · rename_i b
      simp only [b, and_false, if_false]; rfl
  · rename_i e
    simp only [e, Option.isSome_none, Bool.false_eq_true, false_and, if_false]; rfl

/-! ## One step with the shield -/
variable (hX : ∀ x y, X.parse x = some y → ∀ j ∈ S, j ∈ y.prog.targets ∧ j ∉ G.corrupt)
/-- The shield over layer and functionality. -/
def guarded (c : V.Call) (v : Set G.H × Below V) : Prog G.Hash (Hash.Ans G) (c.Ans V.O.Ans × Set G.H × Below V) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (shield V x₀ S κ c v.1).serve (deep V X M k F g) v.2
/-- Who has drawn a salt has admitted a run, and the functionality keeps its invariant. -/
def Fine (v : Set G.H × Below V) : Prop := (∀ j ∈ v.1, (v.2.1.1.1.runs j).isSome) ∧ Drew S v.1 v.2.2
include hX in
theorem deep_fine (c : V.Call) (hc : ∀ j z, c ≠ .inl (.inr (.draw j z))) {D s} (h : Fine V S (D, s)) :
    Leaves (fun r => Fine V S (D, r.2)) (deep V X M k F g c s) := by
  refine leaves_map' (leaves_and (leaves_served (layer_runs V X M F g c s.1) _ _)
    (leaves_quiet (J := Drew S D) (fun c f e j => ?_) (layer_quiet V X M F g c hc s.1) h.2)) fun r a => ⟨fun j m => a.1 j (h.1 j m), a.2⟩
  rcases c with c | _ | _
  · rw [bottom, showing, serve_call]; exact drew_both hX j c e
  · exact j.same rfl rfl j.stand
  · exact j
theorem deep_draw (j z) {D s} (h : Fine V S (D, s)) : Leaves (fun r => Fine V S (if Option.isSome r.1 then insert j D else D, r.2))
    (deep V X M k F g (.inl (.inr (.draw j z))) s) := by
  by_cases a : (s.1.1.1.runs j).isSome
  · obtain ⟨u, hu, e⟩ : ∃ u : Option G.Dg → Full V.S V.O.simulator, (∀ b, (u b).1.1 = s.1.1.1) ∧
        layer V X M F g (.inl (.inr (.draw j z))) s.1 = (fun b => (b, u b)) <$> call (R := Late.Ans) (.inl (.inl (.draw j))) := by
      refine ⟨fun a => ((s.1.1.1, s.1.1.2.1, (if a.isSome then { s.1.1.2.2.1.1 with count := update s.1.1.2.2.1.1.count j (s.1.1.2.2.1.1.count j + 1) }
        else s.1.1.2.2.1.1, s.1.1.2.2.1.2), s.1.1.2.2.2), { s.1.2.1 with salted := s.1.2.1.salted ∨ a.isSome }, s.1.2.2), fun _ => rfl, ?_⟩
      simp only [layer, lay, counter, Specified.gate, if_pos a]; rfl
    rw [deep, e, serve_map, serve_call, bottom, showing, serve_call]
    rw [Functor.map_map]
    refine leaves_map' (drew_draw (X := X) h.2 j) fun r d => ⟨fun l m => ?_, d⟩
    show ((u r.1).1.1.runs l).isSome
    rw [hu]
    split_ifs at m
    exacts [m.elim (· ▸ a) (h.1 l), h.1 l m]
  · have e : layer V X M F g (.inl (.inr (.draw j z))) s.1 = pure (none, s.1) := by
      simp only [layer, lay, counter, Specified.gate, if_neg a]; rfl
    rw [deep, e]; exact h
include hX in
theorem guarded_step (c : V.Call) (v) (h : Fine V S v) :
    (fun r => (r.1, r.2.2)) <$> guarded V X M x₀ S k F g κ c v = deep V X M k F (mix V x₀ g κ) c v.2 ∧
      Leaves (fun r => Fine V S r.2) (guarded V X M x₀ S k F g κ c v) := by
  obtain ⟨D, s⟩ := v
  have plain (c : V.Call) (e : shield V x₀ S κ c D = (·, D) <$> call (R := Outer.Ans V.O.Ans) c) (a : ∀ j z, c ≠ .inl (.inr (.draw j z)))
      (b : deep V X M k F (mix V x₀ g κ) c s = deep V X M k F g c s) :
      (fun r => (r.1, r.2.2)) <$> guarded V X M x₀ S k F g κ c (D, s) = deep V X M k F (mix V x₀ g κ) c s ∧
        Leaves (fun r => Fine V S r.2) (guarded V X M x₀ S k F g κ c (D, s)) := by
    simp only [guarded, e, serve_map, serve_call, Functor.map_map, b]
    exact ⟨id_map _, leaves_map' (deep_fine V X M S k F g hX c a h) fun _ a => a⟩
  have same (c : V.Call) (a : ∀ j a x, c ≠ .inl (.inr (.stream j a x))) : deep V X M k F (mix V x₀ g κ) c s = deep V X M k F g c s := by
    rw [deep, layer_mix V X M x₀ F g κ c a, deep]
  rcases c with (c | c | ⟨j, z⟩ | ⟨j, n⟩ | ⟨j, a, x⟩ | z | _) | y
  · exact plain _ rfl nofun (same _ nofun)
  · cases c
    case result j n =>
      have e (g) : deep V X M k F g (.inl (.inr (.run (.result j n)))) s =
          pure (match s.2.stand j n with | .passed out => some out | _ => none, s) := rfl
      simp only [guarded, shield, Build.top, serve_map, serve_call, Functor.map_map, e, map_pure]
      refine ⟨congrArg (fun o => pure (o, s)) ?_, h⟩
      split_ifs with b
      · rfl
      · split
        · rename_i out d
          exact absurd (h.2.stand j n (by rw [d]; trivial)) b
        · rfl
    all_goals exact plain _ rfl nofun (same _ nofun)
  · simp only [guarded, shield, Build.top, serve_map, serve_call, Functor.map_map, same (.inl (.inr (.draw j z))) nofun]
    exact ⟨id_map _, leaves_map' (deep_draw V X M S k F g j z h) fun _ a => a⟩
  · exact plain _ rfl nofun (same _ nofun)
  · by_cases b : x₀ = x ∧ a ∈ hiddenKeys {G.plus}
    · obtain ⟨rfl, b⟩ := b
      have m : mix V x₀ g κ (.inr (a, x₀)) = κ a := dif_pos ⟨rfl, b⟩
      have e (g) : deep V X M k F g (.inl (.inr (.stream j a x₀))) s =
          pure (if (s.1.1.1.runs j).isSome ∧ Has j a then some (g (.inr (a, x₀))) else none, s) := by
        rw [deep, layer_hidden V X M F g b]; rfl
      simp only [guarded, shield, Build.top, serve_map, serve_call, Functor.map_map, e, m, map_pure]
      refine ⟨congrArg (fun o => pure (o, s)) ?_, h⟩
      rw [shown, dif_pos ⟨rfl, b⟩]
      split_ifs with c d d
      · rfl
      · exact absurd ⟨h.1 j c.1, c.2⟩ d
      · rfl
      · rfl
    · refine plain _ ?_ nofun (by rw [deep, layer_other V X M x₀ F g κ b, deep])
      simp only [shield, shown, dif_neg b]; rfl
  all_goals exact plain _ rfl nofun (same _ nofun)
include hX in
/-- **A whole run.** -/
theorem run_shielded {α : Type} (A : V.Game α) {s : Below V} (h : Drew S ∅ s.2) :
    Prod.fst <$> (shielded V x₀ S κ A).serve (deep V X M k F g) s = Prod.fst <$> A.serve (deep V X M k F (mix V x₀ g κ)) s := by
  have := serve_under (k := guarded V X M x₀ S k F g κ) Prod.snd (Fine V S) (guarded_step V X M x₀ S k F g κ hX) A (s := (∅, s)) ⟨nofun, h⟩
  rw [← this, shielded, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map, Functor.map_map]
  rfl

end MoulinTables.Layer
