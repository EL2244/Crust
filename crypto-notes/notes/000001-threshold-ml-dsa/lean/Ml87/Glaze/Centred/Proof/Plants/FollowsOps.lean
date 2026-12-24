import Ml87.Glaze.Centred.Proof.Plants.FollowsCore
-- A copy of `Glaze.Centred.Proof.Plants.FollowsOps` at the constants of ML-DSA-87.
/-! # The operations that keep the run as it is -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}

variable (π D R R₀) in
/-- What is fixed during one step of the party `i`: the other runs, the openings so far and the stored keys. -/
structure Scene where
  (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32) (X : Fin R → Full Γ)
  (i : Party Γ.ρ) (run : ℕ) (runs : Runs π Γ) (sts : Party Γ.ρ → Stored D) (honest : i ∉ C) (sizes : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N)
abbrev Left (π : Primitives) (D : Draws Γ.Δ Γ.R) := Kept π Γ.ρ × Below π D
abbrev Fact (π : Primitives) (D : Draws Γ.Δ Γ.R) (R₀ : ℕ) := Left π D → Seen π D → Safe π Γ R₀ → Prop
abbrev Post (π : Primitives) (D : Draws Γ.Δ Γ.R) (R R₀ : ℕ) := Left π D → Tab (Hashes₅ Γ π) → Seen π D → Safe π Γ R₀ × Outer D R → Prop
namespace Scene
variable (c : Scene π D R R₀)
/-- The two sides in the middle of a step, with a fact `P` on the run. -/
structure At (O : Openings Γ) (P : Fact π D R₀) (l : Left π D) (T₅ : Tab (Hashes₅ Γ π)) (v : Seen π D) (t : Safe π Γ R₀ × Outer D R) : Prop where
  core : Core c.C c.z c.u c.runs O v t.1
  tie : Tie t.2.2 T₅ t.1.2
  register : v.register = l.2.2.1
  signed : v.signed = l.2.2.2
  stored : v.stored = update c.sts c.i l.2.1.2
  fact : P l v t.1
def Cur (cm : Dig) (stage : ℕ) (sid : Option Dig) : Fact π D R₀ := fun l v t => Away c.runs c.i cm ∧ Here c.C c.z c.u c.i cm stage sid l.1 l.2.1.1 v t
abbrev left := actL (D := D) c.C c.z c.u c.test c.i c.run
abbrev right (x : Act π Γ) := machine (D := D) c.test c.C c.U c.n c.Qr 0 c.z c.X (.act c.i c.run x)
abbrev Pair (p : On₅ π Γ α) (T₅) (p' : Code π D R β) (t) (L) (Z := fun _ => False) := Both c.test c.C c.n c.Qr c.z c.u c.X p T₅ p' t L Z
/-- One program of checks over both sides. -/
def Leads (p : Lead π Γ α) (l : Left π D) (T₅ : Tab (Hashes₅ Γ π)) (m : Mach π D R) (t : Safe π Γ R₀ × Outer D R) (P : α → Post π D R R₀) (Z : α → Prop := fun _ => False) : Prop :=
  c.Pair (p.serve c.left l) T₅ (p.serve c.right m) t (fun r r' => r.1.1 = r'.1.1 ∧ P r.1.1 r.1.2 r.2 (seen r'.1.2) r'.2) fun r => Z r.1.1
end Scene
/-- The fact reads the run, its secrets, the opened coins and the notes of the safe, and it stays when the table grows. -/
def Stable (P : Fact π D R₀) : Prop := ∀ l l' v v' t t', P l v t → l'.1 = l.1 → l'.2.1.1 = l.2.1.1 → v'.secrets = v.secrets → v'.opened = v.opened → t'.1 = t.1 →
  Le t.2 t'.2 → P l' v' t'
variable {c : Scene π D R R₀} {O : Openings Γ} {P : Fact π D R₀} {l : Left π D} {T₅ T₅' : Tab (Hashes₅ Γ π)} {m : Mach π D R} {v : Seen π D} {t t' : Safe π Γ R₀ × Outer D R}
theorem stable_cur (cm stage sid) : Stable (c.Cur cm stage sid) := fun _ _ _ _ _ _ h a b d _ e f => ⟨h.1, a ▸ b ▸ h.2.move (by rw [d]) (by rw [e]) f⟩
theorem Scene.At.calm (h : c.At O P l T₅ v t) : Calm t.1.1 T₅ t := ⟨rfl, h.tie⟩
/-- Table, register, signed texts and stored keys may change. -/
theorem Scene.At.quiet (h : c.At O P l T₅ v t) (s : Stable P) (k : Calm t.1.1 T₅' t') (up : Up t t') {g sg St g' sg' st} (e : g' = g) (e' : sg' = sg)
    (e'' : st = update c.sts c.i St) : c.At O P (l.1, (l.2.1.1, St), g, sg) T₅' { v with register := g', signed := sg', stored := st } t' :=
  ⟨h.core.change (fun _ _ _ _ => ⟨rfl, by rw [k.1]⟩) up (k.1 ▸ h.core.owner) (fun _ a => a) (k.1 ▸ h.core.tossed) h.core.once rfl rfl, k.2, e, e', e'',
    s _ _ _ _ _ _ h.fact rfl rfl rfl rfl k.1 up⟩
theorem Scene.At.still (h : c.At O P l T₅ v t) (s : Stable P) (k : Calm t.1.1 T₅' t') (up : Up t t') : c.At O P l T₅' v t' := h.quiet s k up h.register h.signed h.stored
theorem Scene.At.with (h : c.At O P l T₅ v t) {P' : Fact π D R₀} (e : P' l v t.1) : c.At O P' l T₅ v t := { h with fact := e }
namespace Scene.Leads
variable {p : Lead π Γ α} {Q : α → Post π D R R₀} {Q' : β → Post π D R R₀} {Z : β → Prop}
theorem pure {a} {Z} (h : Q a l T₅ (seen m) t) : c.Leads (pure a) l T₅ m t Q Z := Pairs.pure ⟨rfl, h⟩
theorem bind (h : c.Leads p l T₅ m t Q) {f : α → Lead π Γ β} (k : ∀ a l T₅ m t, Q a l T₅ (seen m) t → c.Leads (f a) l T₅ m t Q' Z) : c.Leads (p >>= f) l T₅ m t Q' Z := by
  simp only [Leads, serve_seq]
  exact Pairs.bind h fun ⟨⟨a, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, e⟩ => k a _ _ _ _ e
theorem map {Z₀} (h : c.Leads p l T₅ m t Q Z₀) {f : α → β} (k : ∀ a l T₅ v t, Q a l T₅ v t → Q' (f a) l T₅ v t) (z : ∀ a, Z₀ a → Z (f a) := by exact fun _ => False.elim) :
    c.Leads (f <$> p) l T₅ m t Q' Z := by
  simp only [Leads, serve_map]
  exact Pairs.map h (fun _ _ ⟨a, e⟩ => ⟨congrArg f a, k _ _ _ _ _ e⟩) fun _ => z _
theorem ite {a : Prop} [Decidable a] {q : Lead π Γ α} {Z} (h : a → c.Leads p l T₅ m t Q Z) (k : ¬ a → c.Leads q l T₅ m t Q Z) : c.Leads (if a then p else q) l T₅ m t Q Z := by
  split
  exacts [h ‹_›, k ‹_›]
theorem each {I : Post π D R R₀} {k : ℕ} {f : Fin k → Lead π Γ α} (one : ∀ j l T₅ m t, I l T₅ (seen m) t → c.Leads (f j) l T₅ m t fun _ => I) (h : I l T₅ (seen m) t) :
    c.Leads (each k f) l T₅ m t fun _ => I := Pairs.eachServe (I := fun l T₅ m t => I l T₅ (seen m) t) one h
/-- A single operation. -/
theorem act {x : Act π Γ} {Q : x.Ans → Post π D R R₀} {Z} (h : c.Pair (c.left x l) T₅ (acting c.test c.C c.U 0 c.z c.X c.i c.run x m) t
    (fun r r' => r.1.1 = r'.1.1 ∧ Q r.1.1 r.1.2 r.2 (seen (r'.1.2.after c.C (.act c.i c.run x) r'.1.1)) r'.2) fun r => Z r.1.1) : c.Leads (act x) l T₅ m t Q Z := by
  simp only [Leads, Plants.act, serve_call, machine, Nat.reduceLeDiff, false_and, if_false, answer]
  exact Pairs.right h fun _ _ e => e
end Scene.Leads
theorem seen_note (y : Ora₅ π Γ.ρ) : seen (m.note y) = seen m := by cases y <;> rfl
theorem asking_zero (C : Finset (Party Γ.ρ)) (a) (x : Ask₅ Γ π) (m : Mach π D R) :
    asking C 0 a x m = (fun r => (r.1, { m with register := r.2 })) <$> register (· ∈ C) a x m.register := by cases x <;> rfl
theorem lower_ora {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {i} (y : Ora₅ π Γ.ρ) (s) : (ora₅ (.inr y)).serve (lower C z i) s = (·, s) <$> rd y := serve_call ..
theorem two_le (c : Scene π D R R₀) : 2 ≤ Γ.ρ.m := by have := c.lt; unfold Row.m; omega

variable (s : Stable P) (h : c.At O P l T₅ (seen m) t)
include s h
theorem ora_leads (y : Ora₅ π Γ.ρ) : c.Leads (act (.ora y)) l T₅ m t fun a l T₅ v t => c.At O P l T₅ v t ∧ t.1.2 (.pub y) = some a := .act <| by
  simp only [Scene.left, actL, coded, serve_map, hashed, op₅, serve_call, opL_ora, Functor.map_map, acting]
  exact (pub_both h.calm y).map fun _ _ ⟨a, b, d⟩ => ⟨a.1, (seen_note y).symm ▸ h.still s b d, a.1 ▸ a.2⟩
theorem ora_leads' (y : Ora₅ π Γ.ρ) : c.Leads (act (.ora y)) l T₅ m t fun _ => c.At O P := Pairs.mono (ora_leads s h y) fun _ _ e => ⟨e.1, e.2.1⟩
theorem describe_leads : c.Leads (act .describe) l T₅ m t fun _ => c.At O P := .act <| by
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, ask₅, lower, Functor.map_map, acting, asking_zero, show m.register = _ from h.register]
  exact (asks_both h.calm _ _ _).map fun _ _ ⟨a, b, d⟩ => ⟨by rw [a], b ▸ d ▸ h.quiet s h.calm (.refl _) (by rw [a]; rfl) h.signed h.stored⟩
theorem sign_leads (y) : c.Leads (act (.sign y)) l T₅ m t fun _ => c.At O P := .act <| by
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, lower, Functor.map_map, acting, show m.signed = _ from h.signed]
  exact (Pairs.closed _ (L := fun r r' => r.1 = r'.1 ∧ r.2 = T₅ ∧ r'.2 = t) fun _ => ⟨rfl, rfl, rfl⟩).map fun _ _ ⟨a, b, d⟩ => ⟨a, b ▸ d ▸ h.quiet s h.calm (.refl _) h.register rfl h.stored⟩
omit s in
theorem verify_leads (j vk y σ) : c.Leads (act (.verify j vk y σ)) l T₅ m t fun _ => c.At O P := .act <| by
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, lower, map_pure, acting, show m.signed = _ from h.signed]
  exact .pure ⟨rfl, h⟩
omit s in
theorem load_leads (kid) : c.Leads (act (.load kid)) l T₅ m t fun _ => c.At O P := .act <| by
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, serve_pure, map_pure, acting]
  exact .pure ⟨trivial, h⟩
theorem session_leads (kid y) : c.Leads (act (.session kid y)) l T₅ m t fun _ => c.At O P := .act <| by
  have st : m.stored c.i = l.2.1.2 := (congrFun h.stored _).trans (update_self ..)
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, Functor.map_map, acting, Nat.zero_le, if_true, st]
  cases l.2.1.2 kid
  · exact .pure ⟨rfl, h⟩
  simp only [Option.elim_some, serve_map, serve_via, Functor.map_map]
  refine (Pairs.serve (I := fun g T₅ m' t' => Calm t.1.1 T₅ t' ∧ Up t t' ∧ g.2 = l.2.2.2 ∧ m' = { m with register := g.1 }) ?_ _
    ⟨h.calm, .refl _, rfl, by rw [← show m.register = _ from h.register]⟩).map ?_
  · rintro (x | x) g T₅ _ t' ⟨a, b, d, rfl⟩
    · simp only [ora₅, serve_call, lower]
      exact (hash_both a x).map fun _ _ e => ⟨e.1, e.2.1, b.trans e.2.2, d, rfl⟩
    · simp only [ask₅, serve_call, lower, asking_zero]
      exact (asks_both a _ _ _).map fun _ _ ⟨e, f, k⟩ => ⟨by rw [e], f ▸ k ▸ a, k ▸ b, d, by rw [e]⟩
  · rintro ⟨⟨y, g⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, a, b, d, rfl⟩
    exact ⟨rfl, h.quiet s a b rfl (h.signed.trans d.symm) ((congrArg (update · c.i _) h.stored).trans (update_idem ..))⟩

end Glaze.Game.Generated.Plants.Follow
