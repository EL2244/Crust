import Glaze.Finer.Game.Proof.Generated.RunsLate
-- A copy of `Glaze.Game.Proof.Generated.RunsEnd` for cells of 11 bits and more signers.
/-! # Honest key generation: step 8, and the run up to the openings beside its draws -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {test : Pair → Prop} {binds : Prop} {u α : Type} {i : Party Γ.ρ} {H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)}
  {bad : Party Γ.ρ → Prop} {w : Around Γ u} {R₀ Qa Qs Qr : ℕ} {z : Outer Γ test binds u} {r : Turn Γ test binds}
  {e₁ e₂ e₃ e₄ : Entries Γ.ρ} {sec : Party Γ.ρ → Secrets Γ.ρ} {x : PieceSet Γ.ρ → B32}
variable {e₅ e₆ e₇ : Entries Γ.ρ} {salt : Dig} {y : Drawn Γ.ρ}

theorem shift_own (d : Deal Γ.ρ) (v : Pair) : shift (own d i) v = (shift d (v - d.estimate ∅)).heldBy i := by
  refine congrArg (Deal.mk _) (funext fun G => ?_)
  by_cases e : G = ∅
  · subst e; simp [own, shift]
  · simp [own, shift, e]
theorem rest_congr (un : Unweighted Γ.Δ) (d : Deal Γ.ρ) (v : Pair) (S) : Γ.Δ.rest ⟨d.piece, update d.estimate ∅ v⟩ S i = Γ.Δ.rest d S i := by
  unfold Dealer.rest
  rw [← un S i (d.heldBy i).estimate v]
  refine congrArg (fun e => (d.heldBy i).share S i - Γ.Δ.cut S i e) (funext fun G => ?_)
  by_cases e : G = ∅
  · subst e; simp [Deal.heldBy]
  · simp [Deal.heldBy, e]
theorem clear_own (un : Unweighted Γ.Δ) (d : Deal Γ.ρ) (v : Pair) : Clear Γ.Δ test (shift (own d i) v) i ↔ Clear Γ.Δ test d i := by
  simp only [Clear, shift_own, rest_heldBy]
  simp only [shift, rest_congr un]
/-- The identifier that the openings `es` give. -/
def identOf (v : Entries Γ.ρ) (salt : Dig) (a : Rho × Mat) (es : Entries Γ.ρ) : Ident Γ.ρ :=
  let y := ∑ l, trim Γ.ρ (es l).part; ⟨v, salt, (a, y.2 - image a.2 (centredPair y.1)), y.1⟩
/-- How step 8 ends at party `i`, where `mine` says that it got its own opening back. -/
structure Ends (i : Party Γ.ρ) (X : Ident Γ.ρ) (clear mine : Prop) (sec : Secrets Γ.ρ) (o : Said₅ Γ) (r : Option (Run Γ.ρ) × Secrets Γ.ρ)
    (w : Around Γ u) : Prop where
  said : o = .quiet ∨ o = .signed (.inr X)
  only : ∀ x, .inr x ∈ w.1.signed i → x = X ∧ clear
  pass : mine → clear → o = .signed (.inr X) ∧ r.1.bind (·.ident) = some X ∧ r.2 = sec ∧ .inr X ∈ w.1.signed i
theorem eighth_step (un : Unweighted Γ.Δ) (h : At bad [e₁, e₂, e₃, e₄, e₅, e₆] e₇ sec r z) (b : Bound e₁ e₂ e₃ e₄ e₅ sec salt y z.2.2)
    (es : Entries Γ.ρ) (signed : ∀ l, .inl ([e₁, e₂, e₃, e₄, e₅, e₆], es l) ∈ z.1.shared.signed l)
    (opens : binds → ∀ l, z.2.2 (.commit l [e₁, e₂, e₃, e₄] (es l).part (es l).bytes) = some (e₅ l).digest) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next es)) r.2) z fun r' z' => Stepped (· = 6) (.inr (.next es)) z r' z' ∧
      ∀ i, Ends i (identOf e₁ salt y.1 es) (Clear Γ.Δ test y.2.1 i) (es i = e₇ i) (sec i) (r'.1 i) ((full r'.2 z'.1 i).1 0) z'.around := by
  refine h.round' es (fun i => Ends i (identOf e₁ salt y.1 es) (Clear Γ.Δ test y.2.1 i) (es i = e₇ i) (sec i))
    (fun i j _ _ _ _ n c p => ⟨p.said, c.others i n.symm ▸ p.only, fun a b => c.others i n.symm ▸ p.pass a b⟩) fun i bad ld w g e => ?_
  have no (x) : .inr x ∉ w.1.signed i := e ▸ h.unsigned i x
  by_cases mine : es i = e₇ i
  swap
  · rw [advance_eq]
    refine does_bind (does_checks ?_)
    dsimp only
    rw [if_pos fun c => mine c.2.1]
    exact sat_pure.2 ⟨.inl rfl, fun x m => (no x m).elim, fun c => (mine c).elim⟩
  rw [← mine]
  refine does_advance (fun l => g.signed l (signed l)) (does_bind (does_oras
    (z := fun l => .commit l [e₁, e₂, e₃, e₄] (es l).part (es l).bytes) (fun _ => rfl) (fun d T k c => ?_) fun _ => HEq.rfl))
  dsimp only
  rw [if_pos (by exact fun a l => Option.some.inj ((c l).symm.trans (k _ _ (g.table _ _ (opens a l)))))]
  refine does_bind (does_expand (k _ _ (g.table _ _ b.salt)) (k _ _ (g.table _ _ b.matrix)) (does_bind (does_op (sat_pure.2 ?_))))
  dsimp only
  rw [b.key, clear_own un]
  split
  · next clear =>
    have e (X : Item Γ.ρ) : update w.1.signed i (insert X (w.1.signed i)) i = insert X (w.1.signed i) := update_self ..
    exact does_bind (does_op (sat_map.2 (sat_sign (sat_pure.2 ⟨.inr rfl, fun x m => ⟨Sum.inr.inj (((e _).subset m).resolve_right (no x)), clear⟩,
      fun _ _ => ⟨rfl, rfl, rfl, (e _).superset (Set.mem_insert ..)⟩⟩))))
  · next fail => exact sat_pure.2 ⟨.inl rfl, fun x m => (no x m).elim, fun _ c => (fail c).elim⟩

theorem mean_summed (g) : mean (drawing (summed Γ.ρ Γ.ρ.N)) g =
    mean (drawing (deal Γ.ρ)) fun y => mean (each Γ.ρ.N fun _ => ownNoise Γ.ρ) fun ψ => g (widen y ψ) := by
  simp only [drawing, summed, mean_bind', mean_pure']
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_comm ..))
/-- **The frame.** A network that relays steps 1 to 7 and goes on with `tail` runs beside a draw of matrix, deal and pair keys. -/
theorem frame {β} (C : Finset (Party Γ.ρ)) (lt : Γ.ρ.T < Γ.ρ.N) (pos : 0 < R₀) (tail : Turn Γ test binds → Net Γ test binds α)
    (W : α × Config (scheme₅ Γ test binds) → Prog (Below Γ ⊕ Ora₅ Γ.ρ) (Hashes₅ Γ) β) (P : Drawn Γ.ρ → β → Prop)
    (h : ∀ y r z, Shown (· ∈ C) y r z → Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (tail r) z fun a z' =>
      Sat (base Ora₅.law H) (W (a, z'.1)) z'.2 fun b _ => P y b) (s : u) (φ : β → ℝ≥0∞) (g) (e : ∀ y b, P y b → φ b ≤ g y) :
    mean (lawWith H (aside Ora₅.law ((model₅ Γ test binds R₀ Qa Qs Qr).play C (fun x => relayed x.2 6 >>= tail) >>= W)) s) (fun r => φ r.1) ≤
      mean (drawing (summed Γ.ρ Γ.ρ.N)) g := by
  rw [mean_aside, mean_summed]
  simp only [Model.play, relayed_six, bind_assoc, pure_bind, serve_seq]
  rw [mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have four := four_steps (H := H) (test := test) (binds := binds) (bad := (· ∈ C)) (Qa := Qa) (Qs := Qs) (Qr := Qr)
    (st := fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none) else none)
    (z := (⟨⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => (none, {}), fun _ => none), {}⟩, s, fun _ => none)) lt pos
    (fun i => by simp [Log.Corrupt]) (funext fun i => by simp [Log.Corrupt]) (fun _ _ _ _ _ m => by simp at m) (fun _ _ m => m) fun _ _ => rfl
  obtain ⟨e₁, e₂, e₃, e₄, sec, x, o, fresh⟩ := (sat_serve (P := fun a t => ∃ e₁ e₂ e₃ e₄ sec x,
    Opened (· ∈ C) e₁ e₂ e₃ e₄ sec x a.1 (a.2, t) ∧ Fresh t.2)).2 four r hr
  refine (early_base _ H (ahead e₁ (fun l => (e₄ l).bytes) x) _ φ r.2.1 r.2.2).trans_le ?_
  rw [← law_ahead (v := e₁) (c := fun l => (e₄ l).bytes) (x := x) fun z k => fresh z (by cases z <;> simp [rank] at k <;> trivial)]
  refine mean_mono _ fun b hb => ?_
  have o' : Opened (· ∈ C) e₁ e₂ e₃ e₄ sec x r.1.1 (r.1.2, r.2.1, b.2) :=
    ⟨⟨o.stage.tied, o.stage.corrupt, o.stage.said, o.stage.run, o.stage.signed, o.stage.unsigned, o.stage.logged⟩, o.seeds,
      fun i => keeps_run _ b hb _ _ (o.coins i)⟩
  exact (via_served (P := fun ψ a t => Shown (· ∈ C) (widen b.1.drawn ψ) a.1 (a.2, t))
    (three_steps (H := H) (R₀ := R₀) (Qa := Qa) (Qs := Qs) (Qr := Qr) lt o' (holds_ahead b hb))).bind (P' := fun ψ c _ => P (widen b.1.drawn ψ) c)
    (fun ψ a t c => sat_bind.2 (sat_serve.2 (h _ _ _ c))) _ _ fun ψ r => e _ _

end Glaze.Game.Generated.Runs
