import Ml87.Glaze.Centred.Proof.Names.Defs
import Ml87.Glaze.Centred.Proof.Names.StepsTools
-- A copy of `Glaze.Centred.Proof.Names.Steps` at the constants of ML-DSA-87.
/-! # What a step of the layer below asks and keeps -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}

/-- One program under two hosts that agree on its calls. -/
theorem tied_only {Q : Type} {R : Q → Type} {G : Q → Prop} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (step : ∀ x s t, G x → Inv s t → Tied (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t)) {p : Prog Q R α} (hp : KeyOnly.Only G p) {s : σ} {t : τ}
    (hs : Inv s t) : Tied (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact Tied.both l fun b hb => ih b (hp b hb) hs
  | ask x k ih => exact Tied.seq (step x s t hp.1 hs) fun r r' e => by rw [← e.1]; exact ih r.1 (hp.2 _) e.2

/-! ## Where coins are taken -/
section Takes
variable (J : B32 → Finset (Party Γ.ρ) → Order Γ → Prop)
def opJoins : Op Γ → Prop | .join id S B => J id S B | _ => True
def askJoins : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inr (.join id S B) => J id S B | _ => True
def askTakes : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Prop | .inr (.take id S B) => J id S B | _ => True
def inJoins (x : Command (types Γ) ⊕ In Γ) : Prop := ∀ id S B, x = .inr (.join id S B) → J id S B
variable {J} {i : Party Γ.ρ} {run : ℕ}
theorem only_members {Q : Type} {R : Q → Type} {G : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l, KeyOnly.Only G (f l)) : KeyOnly.Only G (forMembers S d f) := only_each fun l => by split; exacts [h l, trivial]
attribute [local irreducible] each forMembers
theorem only_control (k x l) (h : inJoins J x) : KeyOnly.Only (opJoins J) (control k i run x l) := by
  have d (pk m) : KeyOnly.Only (opJoins J) (digest (fun x => op (Γ := Γ) (.hash x)) pk m) :=
    only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial
  have s (R k mu x) : KeyOnly.Only (opJoins J) (steer (Γ := Γ) R k mu x) :=
    only_bind (only_each fun _ => only_call trivial) fun _ => only_bind (only_each fun _ => only_map (only_call trivial)) fun _ => trivial
  rcases x with t | x
  · cases t <;> trivial
  cases x <;> rw [control] <;> repeat' first
    | exact True.intro | exact d .. | exact s .. | exact only_call trivial | exact only_call (h _ _ _ rfl) | split
    | refine only_members fun _ => ?_ | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | refine only_elim ?_ fun _ => ?_
theorem only_operate (k x s) (h : opJoins J x) : KeyOnly.Only (askJoins J) (D.operate k i x s) := by
  obtain ⟨s, t⟩ := s
  cases x <;> simp only [Draws.operate, Game.operate, masks] <;> repeat' first
    | exact True.intro | exact only_sample _ | exact only_call trivial | exact only_call h | split
    | refine only_members fun _ => ?_ | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_
theorem only_adapt (pair sent x s) (h : askJoins J x) : KeyOnly.Only (askTakes J) (adapt i pair sent x s) := by
  rcases x with (x | x) | x
  · exact only_map (only_call trivial)
  · exact only_map (only_call trivial)
  obtain e | ⟨p, e⟩ := Option.eq_none_or_eq_some (s x.pool) <;> rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _, _, _⟩ <;>
    simp only [adapt, e] <;> repeat' first
    | exact True.intro | exact only_sample _ | exact only_call trivial | exact only_call h | split
    | refine only_members fun _ => ?_ | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | refine only_map ?_ | refine only_elim ?_ fun _ => ?_
theorem only_next (tr pair) (p : Round Γ) (x) : KeyOnly.Only (askTakes J) (p.next tr pair i x) := by
  cases x <;> simp only [Round.next] <;> repeat' first
    | exact True.intro | exact only_sample _ | exact only_call trivial | split
    | refine only_members fun _ => ?_ | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_
theorem only_outer (x s) (h : ∀ id S B, x = .inr (.pool1 id S B) → J id S B) :
    KeyOnly.Only (Sum.elim (askTakes J) fun y => inJoins J y.2.1) (outer i x s) := by
  have pool (id x) : KeyOnly.Only (Sum.elim (askTakes J) fun y : Inner Γ => inJoins J y.2.1) (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (Said₂.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    refine only_via (G := askTakes J) (fun y e => ?_) (only_elim ?_ fun _ => only_bind ?_ fun _ => only_map (only_next ..))
    exacts [only_call e, trivial, only_map (only_call trivial)]
  rcases x with t | x
  · exact only_map (only_call nofun)
  cases x <;> first
    | exact pool .. | exact only_map (only_call fun _ _ _ e => by cases e <;> exact h _ _ _ rfl)
    | exact only_bind (pool ..) fun _ => only_map (only_call fun _ _ _ e => by cases e)
theorem only_argue (os y s) (h : askTakes J y) :
    KeyOnly.Only (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → J id S B) (argue i os y s) := by
  have p {α : Type} (p : Code₃ Γ α) : KeyOnly.Only (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → J id S B) (proving p) :=
    only_via (fun _ _ => only_call nofun) (only_true p)
  rcases y with (y | y) | y
  · exact only_map (only_call nofun)
  · exact only_map (only_call nofun)
  cases y <;> first
    | trivial | exact only_map (p _) | exact only_map (only_elim trivial fun _ => p _) | exact only_elim trivial fun _ => only_map (p _)
    | exact only_map (only_call fun _ _ _ _ e => by cases e; exact h)
end Takes
/-- Coins are taken at the first step of a pool alone, for its set and order. -/
theorem step_takes (i run x s) : KeyOnly.Only (fun y => ∀ id S B h, y = .inr ⟨.take id S B, h⟩ → ∃ os, x = .inr (.pool1 id S B, os))
    (D.scheme.step i run x () s) := by
  dsimp only
  split
  · trivial
  refine only_map (only_serve (fun y s => only_argue _ y s) (only_serve (fun y t h => ?_)
    (only_outer (J := fun id S B => ∃ os, x = .inr (.pool1 id S B, os)) _ _ fun id S B e => ?_) _) _)
  · rcases y with y | y
    · exact only_map (only_call h)
    · exact only_map (only_serve (fun x s => only_adapt _ _ x s) (only_serve (fun x s => only_operate _ x s) (only_control _ _ _ h) _) _)
  · rcases x with _ | ⟨x, os⟩ <;> cases e
    exact ⟨os, rfl⟩
/-- A step notes nothing and keeps the public key. -/
theorem step_keeps (i run x s) : Leaves (fun r => r.1.2 = [] ∧ r.2.1.1.1.1 = s.1.1.1.1) (D.scheme.step i run x () s) := by
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  refine Leaves.map _ ((leaves_served (P := fun r : (Said₂ Γ × State₂ Γ) × D.Store => r.1.2.1.1 = s.1.1.1.1) ?_ _ _).mono fun _ e => ⟨rfl, e⟩)
  have inner (sent x) (u : State₂ Γ) (t) : Leaves (fun r => r.1.2.1.1 = u.1.1) (D.inner i run (sent, x, u) t) := Hop.leaves_map _ fun _ => rfl
  have pool (id x) : Leaves (fun r => r.2.1 = s.1.1.1) ((s.1.1.2 id).elim (pure (.inner .refused, s.1.1)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.1.1.pk.encode))
      (·.elim (Said₂.inner .refused, s.1.1) fun r => (r.1, s.1.1.1, update s.1.1.2 id (some r.2))) <$> p.next tr s.1.1.1.2.2.pair i x) := by
    cases s.1.1.2 id
    · exact rfl
    · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun o => by cases o <;> rfl
  rcases x with t | ⟨x, os⟩
  · simp only [Draws.step₂, Sum.map_inl, id, outer, serve_map, serve_call]
    exact Leaves.map _ (inner ..)
  cases x <;> simp only [Draws.step₂, Sum.map_inr, outer, serve_map, serve_call, serve_seq] <;> first
    | exact Leaves.map _ (inner ..)
    | exact (leaves_served (leaves_through (pool ..) _) _ _).mono fun _ e => congrArg Prod.fst e
    | exact Hop.leaves_bind (leaves_served (leaves_through (pool ..) _) _ _) fun _ e =>
        Leaves.map _ ((inner ..).mono fun _ e' => e'.trans (congrArg Prod.fst e))
/-- An install that passes leaves its file under its name. -/
theorem install_filed (H : (z : Bytes) → σ → PMF (Out × σ)) (a r f k u) :
    ∀ y ∈ (lawWith (beside H) (install Γ a r f k) u).support, ∀ x ∈ y.1, Filed Γ y.2.1 a x f := by
  have read (z v) : ∀ y ∈ (lawWith (beside H) (ora₇ z) v).support, y.2.1 z = some y.1 := fun y hy => by
    rw [ora₇, lawWith_call] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    show w.2 z = some w.1
    rw [(mem_ro _ hw).1, update_self]
  intro y hy x hx
  unfold install at hy
  split at hy
  swap; · rw [mem_lawWith_pure.1 hy] at hx; cases hx
  obtain ⟨b, hb, hy⟩ := mem_lawWith_seq.1 hy
  have g := beside_grows H _ _ y hy
  obtain ⟨⟨_ | pd, v⟩, -, hy⟩ := mem_lawWith_seq.1 hy
  · rw [mem_lawWith_pure.1 hy] at hx; cases hx
  obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hy
  cases hx
  exact ⟨b.1, pd, g _ _ (read _ _ b hb), read (.name ..) _ d hd⟩

end Glaze.Game.Named
