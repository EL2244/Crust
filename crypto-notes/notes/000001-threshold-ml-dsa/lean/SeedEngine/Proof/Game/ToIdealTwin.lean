import SeedEngine.Proof.Game.ToIdealDrop
/-! Programs with the helper and programs of the simulator that give one distribution over the functionality. -/
noncomputable section
namespace SeedEngine.Proof.Game.ToIdeal
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {α β : Type}

/-- An additive map onto a finite group keeps the uniform distribution. -/
theorem mean_unif_hom {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] (f : A →+ B)
    (hf : Surjective f) (g : B → ℝ≥0∞) : mean (unif A) (fun a => g (f a)) = mean (unif B) g := by
  have e (b : B) : mean (unif A) (fun a => g (f a)) = mean (unif A) fun a => g (f a + b) := by
    obtain ⟨a₀, rfl⟩ := hf b
    rw [← mean_unif_equiv (Equiv.addRight a₀)]
    simp only [Equiv.coe_addRight, map_add]
  calc _ = mean (unif B) fun b => mean (unif A) fun a => g (f a + b) := by simp only [← e, mean_const]
    _ = mean (unif A) fun a => mean (unif B) fun b => g (f a + b) := mean_comm _ _ _
    _ = _ := by
      have (a : A) : mean (unif B) (fun b => g (f a + b)) = mean (unif B) g := mean_unif_equiv (Equiv.addLeft (f a)) g
      simp only [this, mean_const]

theorem mean_msg_at (y : G.Spot) (g : Spot.V G y → ℝ≥0∞) :
    mean (unif G.Msg) (fun u => g (u y)) = mean (unif (Spot.V G y)) g :=
  mean_unif_hom (Pi.evalAddMonoidHom _ y) (surjective_eval y) g

theorem mean_msg_prog (g : G.Replies → ℝ≥0∞) :
    mean (unif G.Msg) (fun u => g fun p => u (.prog p)) = mean (unif G.Replies) g :=
  mean_unif_hom (A := G.Msg) (B := G.Replies) ⟨⟨fun u p => u (.prog p), rfl⟩, fun _ _ => rfl⟩
    (fun e => ⟨fun y => match y with | .prog p => e p | _ => 0, rfl⟩) g

variable (X M) in
/-- The host of programs with the helper. -/
def h₀ (c : Ext G) (u : G.Func × Tb G) : PMF (Ext.Ans c × G.Func × Tb G) := lawWith (fh X M) (drop c) u

variable (X M) in
/-- The host of programs of the simulator. -/
def h₁ (c : G.Adv) (u : G.Func × Tb G) : PMF (Adv.Ans G c × G.Func × Tb G) := fh X M (.inr c) u

variable (X M) in
/-- The two programs give one distribution of result and state. -/
def Twin (p : Plays G α) (p' : G.Acts α) : Prop := ∀ u, lawWith (h₀ X M) p u = lawWith (h₁ X M) p' u

theorem law_adv (c : G.Adv) (u : G.Func × Tb G) : lawWith (h₀ X M) (adv c) u = h₁ X M c u := by
  rw [adv, lawWith_call, h₀, drop, lawWith_call]; rfl

theorem law_show (rid : G.Dg) (S : Finset G.Place) (u : G.Func × Tb G) :
    h₁ X M (.show rid S) u = .pure (fun p => if p ∈ S then shows M u rid p else 0, u) := fh_show rid S u

theorem law_reveal (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (z : ℕ → G.K.Λ) (ask : Finset G.Place) (u : G.Func × Tb G) :
    lawWith (h₀ X M) (help (.reveal rid S v z ask)) u =
      (unif G.Msg).map fun w => (mixed S ask (fun p => if p ∈ ask then shows M u rid p else 0) w, u) := by
  rw [help, lawWith_call, h₀, drop, lawWith_call_seq, fh_show, PMF.pure_bind]; rfl

namespace Twin
theorem pure (a : α) : Twin X M (pure a) (pure a) := fun _ => rfl
theorem bind {p : Plays G α} {p' : G.Acts α} {f : α → Plays G β} {f' : α → G.Acts β} (e : Twin X M p p')
    (e' : ∀ a, Twin X M (f a) (f' a)) : Twin X M (p >>= f) (p' >>= f') := fun u => by
  rw [lawWith_seq, lawWith_seq, e]; exact congrArg _ (funext fun r => e' _ _)
theorem map {p : Plays G α} {p' : G.Acts α} (e : Twin X M p p') (f : α → β) : Twin X M (f <$> p) (f <$> p') :=
  e.bind fun _ => pure _
theorem adv (c : G.Adv) : Twin X M (adv c) (call c) := fun u => by rw [law_adv, lawWith_call]
theorem plain (p : G.Acts α) : Twin X M (plain p) p := fun u => by
  rw [Game.plain, lawWith_via]; simp only [law_adv]
theorem ite {c : Prop} {i i' : Decidable c} {p q : Plays G α} {p' q' : G.Acts α} (e : c → Twin X M p p')
    (e' : ¬ c → Twin X M q q') : Twin X M (@_root_.ite _ c i p q) (@_root_.ite _ c i' p' q') := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact e h
  · rw [if_neg h, if_neg h]; exact e' h
theorem world (rid : G.Dg) (test : G.Stream → Prop) :
    Twin X M (help (.world rid test)) (sample (given (unif G.Stream) test)) := fun u => by
  rw [help, lawWith_call, h₀, drop]; rfl
theorem pure_eq {a b : α} (e : a = b) : Twin X M (Pure.pure a) (Pure.pure b) := e ▸ pure a
theorem reveal {γ : Type} (π : G.Msg → γ) {l : PMF γ} (hπ : ∀ g, mean (unif G.Msg) (fun w => g (π w)) = mean l g)
    {rid : G.Dg} {S : Finset G.Spot} {v : G.Seen} {z : ℕ → G.K.Λ} {f : G.Msg → Plays G α} {f' : γ → G.Acts α}
    (e : ∀ a w, Twin X M (f (mixed S ∅ a w)) (f' (π w))) :
    Twin X M (help (.reveal rid S v z ∅) >>= f) (sample l >>= f') := fun u => ext_mean fun φ => by
  rw [mean_lawWith_seq, law_reveal, mean_map, mean_lawWith_sample_seq, ← hπ]
  exact congrArg _ (funext fun w => congrArg (mean · φ) (e _ w u))
end Twin

theorem twin_grow {g : G.Dg} {j : G.H} {part : ℕ → (ℕ → G.K.Λ) → Plays G (G.K.Λ × G.K.Λ)}
    {part' : ℕ → (ℕ → G.K.Λ) → G.Acts (G.K.Λ × G.K.Λ)} (n : ℕ) (e : ∀ i < n, ∀ z, Twin X M (part i z) (part' i z)) :
    Twin X M (grow (fun c => adv (.hash c)) g j part n) (grow (fun c => call (Adv.hash c)) g j part' n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    exact (ih fun i hi => e i (by omega)).bind fun y => (e n (by omega) _).bind fun b => (Twin.adv _).bind fun a => .pure _

theorem twin_trees (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H) :
    Twin X M (trees (fun c => adv (.hash c)) P g m l) (trees (fun c => call (Adv.hash c)) P g m l) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => exact (twin_grow _ fun _ _ _ => .pure _).bind fun _ => ih.bind fun _ => .pure _

theorem twin_advance (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Twin X M (advance (fun c => adv (.hash c)) X P j v sent e) (advance (fun c => call (Adv.hash c)) X P j v sent e) := by
  unfold advance
  dsimp only
  cases X.read P (v.len + 1) e with
  | none => exact .pure _
  | some m =>
    repeat' first
      | refine .ite (fun _ => ?_) fun _ => ?_
      | refine .bind ?_ fun _ => ?_
      | exact .pure _
      | exact Twin.adv _
      | exact twin_trees _ _ _ _

theorem twin_spoils (N : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    Twin X M (spoils₀ N P t rid T) (spoils N P t rid T) := by
  unfold spoils₀ spoils
  refine .ite (fun _ => (Twin.adv _).bind fun a => ?_) fun _ => .pure _
  rcases a with _ | ⟨rest, car, priv⟩
  · exact .pure _
  · dsimp only
    split
    · exact (Twin.world _ _).map _
    · exact .pure _

theorem twin_follows (P : G.Program) (v : G.View) (T : G.Track) : Twin X M (follows₀ P v T) (follows P v T) := by
  unfold follows₀ follows
  dsimp only
  refine .ite (fun _ => (Twin.adv _).bind fun a => .reveal (fun w p => w (.prog p)) mean_msg_prog fun a' w => ?_) fun _ => ?_
  · refine .bind (.pure_eq ?_) fun _ => .ite (fun _ => (Twin.adv _).bind fun _ => .pure _) fun _ => .pure _
    have e (p : G.Place) (h : P.round p = v.len ∧ P.Formed p ∧ T.record (.prog p) = none) (h' : ¬ P.Asks False p) :
        mixed {y | ∃ p, y = .prog p ∧ (P.round p = v.len ∧ P.Formed p ∧ T.record (.prog p) = none) ∧ ¬ P.Asks False p} ∅ a' w
          (.prog p) = w (.prog p) := by
      simp [mixed, h, h']
    have e' (p : G.Place) : (if P.round p = v.len ∧ P.Formed p ∧ T.record (.prog p) = none then some (if P.Asks False p then a p
        else mixed {y | ∃ p, y = .prog p ∧ (P.round p = v.len ∧ P.Formed p ∧ T.record (.prog p) = none) ∧ ¬ P.Asks False p} ∅ a' w
          (.prog p)) else T.record (.prog p)) = if P.round p = v.len ∧ P.Formed p ∧ T.record (.prog p) = none then
          some (if P.Asks False p then a p else w (.prog p)) else T.record (.prog p) := by
      split_ifs with h h'
      exacts [rfl, by rw [e p h h'], rfl]
    simp only [e']
    rfl
  · exact (Twin.pure _).bind fun _ => .ite (fun _ => (Twin.adv _).bind fun _ => .pure _) fun _ => .pure _

end SeedEngine.Proof.Game.ToIdeal
