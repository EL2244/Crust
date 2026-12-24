import Glaze.Finer.Game.Proof.Parts.Tables
import Glaze.Finer.Game.Proof.Engine.WireTop
-- A copy of `Glaze.Game.Proof.Parts.Engine` for cells of 11 bits and more signers.
/-! # The game and the compiler by parts, from the constant matrices -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.Channels Function Classical OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Crs crs)
open OnWire (limits desk)
open MoulinUnaided.EngineWire hiding openGame chance cost compile wired ActAlike Move
open MoulinUnaided.Joined (serve_calls via_calls)

attribute [local irreducible] constants in
theorem actAlike : ActAlike := fun G α F K ρ Φ A => by
  refine ⟨(parted_same _).trans ?_, fun x => (parted_same _).trans ?_⟩
  · rw [wholly, serve_seq, OnWire.openGame]
    erw [wholly_constants, bind_map_left, _root_.map_bind]
    refine .right _ fun s => ?_
    erw [serve_seq, wholly_outside, bind_map_left, _root_.map_bind]
    refine .right _ fun ⟨i, k⟩ => ?_
    have := glue (φ := fun z T => (z.1, z.2.1, Tosses.join z.2.2 T)) (below_same ρ s K) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      limits s.W asWhole (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (A (i, s)) (desk s) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _) fun _ => none
    refine .trans (.of_eq ?_) (.trans (this.left fun r => (· = true) <$> (K.last r.1.1 r.2.1.2).via fun y => .ask (.inl y) .ret) (.of_eq ?_))
    · erw [serve_seq, wired, serve_map, serve_map, bind_map_left, _root_.map_bind, bind_map_left]
      refine congrArg _ (funext fun r => ?_)
      erw [serve_map, wholly_outside, Functor.map_map, Functor.map_map]
    · symm; unfold OnWire.wired; dsimp only; erw [serve_map, bind_map_left]; rfl
  · have := glue (φ := rejoin) (compiling_same limits x.2) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) limits
      ((naming limits G).str x.2 ⟨.make 0⟩).W asWhole (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (A (x.1, (naming limits G).str x.2 ⟨.make 0⟩))
      (desk ((naming limits G).str x.2 ⟨.make 0⟩)) (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩) fun _ => none
    refine .trans (.of_eq ?_) (.trans (this.map (·.1.1)) (.of_eq ?_))
    · simp only [wired, wholly, serve_map, Functor.map_map]
    · simp only [OnWire.compile, OnWire.wired, serve_map, Functor.map_map]; rfl
section
variable {G : Setup} {α : Type} {F : Face G} {Φ : Suite G} (ρ : Moulin.Engine.Rules G) (K : After F α) (A : Asker F Φ α)
theorem chance_eq : chance ρ K A = OnWire.chance ρ K (unparted A) :=
  ((((show Prog.Same _ _ from (actAlike G α F K ρ Φ A).1).via _).serve _ _).map _).pr _
theorem cost_eq (m q) : cost ρ K A m q = OnWire.cost ρ K (unparted A) m q := by
  have h1 : Prog.Same _ _ := (actAlike G α F K ρ Φ A).1
  unfold cost OnWire.cost prfMany collision MoulinUnaided.EngineWire.toPrf toHash aside
  dsimp only
  rw [(((h1.via _).serve _ _).map _).pr _, (((h1.via _).serve _ _).map _).pr _, (((h1.serve _ _).left _).left _).pr _]
end
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {P : Above Γ} {M : Model P.scheme} {Φ : Suite (setup Γ C R)} {r : ℕ}
theorem compile_same (A : Attacker M Φ) (x) : (compile A x).Same (OnWire.compile (unparted A) x) :=
  (actAlike _ _ _ ((rest C R M).after layout) (rules 0) Φ A).2 x
theorem total_eq (A : Attacker M Φ) (m q x) : total r A m q x = OnWire.total r (unparted A) m q x := by
  unfold total OnWire.total
  dsimp only
  rw [cost_eq, (terms_same _ _ _ (compile_same A)).1, (terms_same _ _ _ (compile_same A)).2]
theorem reduce_same (A : Attacker M Φ) (x) : (reduce r A x).Same (OnWire.reduce r (unparted A) x) :=
  ((run_same _ (compile_same A) _).serve _ _).map _
theorem adv_same {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (E C win) {A A' : Adversary S α}
    (h : ∀ x, (A x).Same (A' x)) : M.adv E C win A = M.adv E C win A' :=
  ((Prog.Same.right _ fun _ => (h _).serve _ _).left _).pr _
theorem total_mono {A : Attacker M Φ} {m q} {x y : ℝ} (h : x ≤ y) : total r A m q x ≤ total r A m q y := by
  rw [total_eq, total_eq]; exact OnWire.total_mono h
theorem counted_unparted {A : Attacker M Φ} {k l} (h : Counted A k l) : OnWire.Counted (unparted A) k l := fun x =>
  ⟨via_calls (by rintro (_ | ⟨_ | _, _⟩) <;> exact ⟨le_rfl, fun _ => trivial⟩) (h x).1,
    via_calls (by rintro (_ | ⟨_ | _, _⟩) <;> exact ⟨le_rfl, fun _ => trivial⟩) (h x).2⟩
theorem replies {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (ν : (z : O) → PMF (RO z)) : ∀ x : Move S, Nonempty x.Reply
  | .oracle z => ⟨(ν z).support_nonempty.some⟩ | .step .. | .corrupt _ | .ideal .. => ⟨none⟩
attribute [local irreducible] OnWire.reduce reduce Law.Calls OnWire.total total OnWire.chance chance in
theorem toCoins (h : OnWire.ToCoins) : ToCoins := fun Γ P M C R Φ r A m q hρ hC hA => by
  have := h Γ P M C R Φ r (unparted A) m q hρ hC hA.bounded
  refine ⟨?_, fun k l c x => ?_⟩
  · rw [forgery, chance_eq, total_eq, OnEngine.advantage, adv_same M _ _ _ (reduce_same A)]
    exact this.1
  · have u := this.2 k l (counted_unparted c) x
    exact ⟨calls_same (replies P.ν) (reduce_same A x) u.1, calls_same (replies P.ν) (reduce_same A x) u.2⟩

section
variable {G : Setup} {α : Type} {F : Face G} {Φ : Suite G} (Ψ : Wider Φ) (ρ : Moulin.Engine.Rules G) (K : After F α)
def opened (s : Crs G) : MoulinUnaided.EngineWire.Desk G × MoulinUnaided.EngineWire.Held Φ := (desk s, (Whole.init (Γ := Φ)).2.2)
attribute [local irreducible] constants in
theorem openGame_eq (A : Asker F Φ α) : openGame ρ K A = constants >>= fun s => (K.init.via fun y => .ask (.inl y) .ret) >>= fun y =>
    (A (y.1, s)).serve (moved ρ limits s K) (opened s, y.2) >>= fun r => (· = true) <$> (K.last r.1 r.2.2).via fun y => .ask (.inl y) .ret := by
  rw [openGame, parted, serve_seq]
  erw [keeping_constants, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s => ?_)
  erw [serve_seq, keeping_base, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  erw [serve_seq, wired, serve_map, serve_map, moved_serve ρ limits s K (A (y.1, s)) (opened s, y.2)]
  simp only [bind_map_left, _root_.map_bind, serve_map, keeping_base, Functor.map_map]
attribute [local irreducible] constants in
theorem pads (A : Asker F Φ α) : (Env.random K.ν).Pr (Prod.fst <$> (paddedGame ρ K A Ψ).serve (underKeys Ψ.F) fun _ => none) -
    prfMany (.random K.ν) Ψ.F (paddedGame ρ K A Ψ) ≤
    chance ρ K (drawingParts Ψ A) - prfMany (.random K.ν) Φ.F (MoulinUnaided.EngineWire.toPrf K (openGame ρ K (drawingParts Ψ A))) := by
  rw [chance, prfMany, prfMany, sub_sub_cancel, sub_sub_cancel, Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  let hs : (x : K.Z ⊕ Handle G × MoulinUnaided.EngineWire.In G) → Prog (K.Z ⊕ Handle G × Input G Moulin.Engine.Piece Moulin.Engine.Piece)
      (Two K.V fun _ => Φ.Tag × Moulin.Engine.Dealt) (Two K.V (fun _ => Φ.Tag × Moulin.Engine.Dealt) x) :=
    fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Φ.hashed y.2)) .ret
  have wd {β : Type} (p : Open K Φ β) : MoulinUnaided.EngineWire.widen K p = (p.via hs).via (lift _ MoulinUnaided.EngineWire.Pad) := by
    rw [via_via]; exact congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl)
  have inl {β : Type} (p : Prog K.Z K.V β) : (p.via fun y => .ask (.inl y) .ret : Wide K Φ β) =
      ((p.via fun y => .ask (.inl y) .ret : Open K Φ β).via hs).via (lift _ MoulinUnaided.EngineWire.Pad) := by rw [via_via, via_via]; rfl
  have none₂ : Halves (H := Handle G) (X := Input G Moulin.Engine.Piece Moulin.Engine.Piece) (X' := PadInput G) (Y := Φ.Tag × Moulin.Engine.Dealt)
    (Y' := MoulinUnaided.EngineWire.Pad) (fun _ => none) (fun _ => none) fun _ => none := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, paddedGame, MoulinUnaided.EngineWire.toPrf, openGame_eq,
    via_bind, mean_lawWith_seq, mean_lawWith_seq, lawWith_via, lawWith_constants, lawWith_constants, mean_map, mean_map]
  refine mean_mono _ fun s _ => ?_
  erw [via_bind, mean_lawWith_seq, mean_lawWith_seq, inl]
  refine ((lift_le (.random K.ν) none₂ _ e) _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by simp; rfl)
  rintro ⟨⟨i, k⟩, T, e⟩ ⟨_, T₁, _⟩ ⟨rfl, h, rfl⟩
  let net (x : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ) (z : (MoulinUnaided.EngineWire.Desk G × MoulinUnaided.EngineWire.Held Φ) × K.σ) := (moved ρ limits s K x z).via hs
  have := wide_le (.random K.ν) net (Prod.fst <$> (A (i, s)).serve (paddingParts Ψ) .init)
    (fun r => (((· = true) <$> (K.last r.1 r.2.2).via fun y => .ask (.inl y) .ret : Open K Φ Prop)).via hs) (opened s, k) h e
  have ar : (fun x (u : (MoulinUnaided.EngineWire.Desk G × MoulinUnaided.EngineWire.Held Φ) × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (carried ρ limits s x u.1).serve (atop K) u.2) = MoulinUnaided.EngineWire.wide net :=
    funext fun
    | .inl x => funext fun z => by
      rw [carried, serve_map, ground_serve, wd, MoulinUnaided.EngineWire.wide]; simp only [net, moved, via_map, Functor.map_map]
    | .inr _ => rfl
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · refine congrArg (fun p => mean (lawWith _ p _) _) ?_
    have e1 := serve_serve_pair (fun x w => lines Ψ ρ limits s x w) (atop K) (A (i, s)) (.init, opened s) k
    have e2 := serve_serve_pair (paddingParts Ψ) (carried ρ limits s) (A (i, s)) .init (opened s)
    have e3 := serve_serve_pair (carried ρ limits s) (atop K) ((A (i, s)).serve (paddingParts Ψ) .init) (opened s) k
    rw [ar, e2, serve_map] at e3
    erw [e1] at e3
    rw [serve_map, bind_map_left]
    have := congrArg (· >>= fun r : ((α × MoulinUnaided.EngineWire.Book Φ) × MoulinUnaided.EngineWire.Desk G × MoulinUnaided.EngineWire.Held Φ) × K.σ =>
      ((· = true) <$> (K.last r.1.1.1 r.2).via fun y => .ask (.inl y) .ret : Wide K Φ Prop)) e3
    simp only [bind_map_left] at this
    simp only [via_map, ← inl]
    exact this
  · refine congrArg (fun p => mean (lawWith _ p _) _) ?_
    symm
    simp only [via_map, via_serve, net]
    rfl
theorem law_drawing {o : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ → Bool}
    (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))) {A : Asker F Φ α} {n x}
    (hA : Law.Calls o (A x) n) : Law.Calls o (drawingParts Ψ A x) n := by
  refine Law.calls_map.2 (serve_calls (c := Sum.elim o fun _ => false) (fun y T => ?_)
    (Law.calls_map.2 (serve_calls (fun y b => (one_mul (o y).toNat ▸ calls_paddingParts Ψ ho y b).law) hA _)) _)
  rcases y with y | y
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ _ => trivial]
end
theorem realPads : RealPads := fun _ _ M C R _ Ψ r A => ⟨pads Ψ (rules r) ((rest C R M).after layout) A, fun _ _ h => h.drawing Ψ,
  fun _ h x => law_drawing Ψ (fun _ _ _ _ _ _ => rfl) (h x), fun _ _ h x =>
  ⟨law_drawing Ψ (fun _ _ _ _ _ _ => rfl) (h x).1, law_drawing Ψ (fun _ _ _ _ _ _ => rfl) (h x).2⟩⟩

end Glaze.Game.OnParts
