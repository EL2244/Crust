import Block.Joined.Proof.Game.Counts
import Block.Witness.Main
import MoulinUnaided.Proof.Joined.Board
/-! # The real joined game as a host, with any goal -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs World Tossed Top After Face Rules Rest)
open IdealSigner (Oracle)
open MoulinUnaided.Joined (serve_hosts)
attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs
variable {α β : Type}

theorem fixed_map' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f :=
  @Middle.fixed_bind' MoulinTracked.Signer.lines18 _ _ _ _ g p _
section
variable {G : Engine.Setup} {F : Face G} (K : After F α) (ρ : Rules G)
theorem chance_real (A) (p : Prog K.Z K.V Bool) (h : Prog.Same ((K.real ρ).play A) p) :
    (K.real ρ).chance A = (lazy K.ν p (fun _ => none) true).toReal :=
  Hop.chance_law (K.real ρ) A (h.lazy_eq (K.real ρ).ν fun _ => none)
theorem play_any (A : F.I × Crs G → Prog (MoulinBlock.Engine.Move F) MoulinBlock.Engine.Move.Reply α) {u z} (hi : K.init = pure (u, z)) {a}
    (ha : K.around = a) : Prog.Same (Q := K.Z) (R := K.V) ((K.real ρ).play A) (Engine.draws MoulinBlock.Engine.crs >>= fun s =>
      (A (u, s)).serve (fun y (t : World G × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$>
        (ofCoins (MoulinBlock.Engine.answer ρ s (MoulinBlock.Engine.real ρ s) y t.1)).serve a t.2)
        (⟨[], [], [], []⟩, z) >>= fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2) := by
  subst ha
  simp only [Game.play, Hop.play, After.real, After.under, (Hop.plays.1 _ _ _).1, hi]
  erw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun _ => True) (φ := fun t : World G × K.σ => ((s, MoulinBlock.Engine.real ρ s), t))
    (h := fun y t => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (MoulinBlock.Engine.answer ρ s (MoulinBlock.Engine.real ρ s) y t.1)).serve K.around t.2)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (MoulinBlock.Engine.answer ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2)
    (mark := fun _ => false) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun _ _ _ _ => by rw [Functor.map_map])
    (A (u, s)) (Prog.Calls.none _ 0).law (⟨[], [], [], []⟩, z) trivial).left fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2.2
  exact .trans this (.of_eq (bind_map_left ..))
end
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

theorem gate_open {O σ : Type} {RO : O → Type} {live x} (h : Open Q live x) (f) (w : σ) : gate (RO := RO) Q live f x w = f x w := by
  cases x <;> first | rfl | exact if_pos h
theorem gate_shut {live x} (h : ¬ Open Q live x) : ∃ r, ∀ (O σ : Type) (RO : O → Type) f (w : σ), gate (RO := RO) Q live f x w = pure (r, w) := by
  cases x with
  | oracle | corrupt => exact absurd trivial h
  | step | ideal => exact ⟨none, fun _ _ _ _ _ => if_neg h⟩
section
variable (Q Z C R)
/-- A player of both halves. -/
abbrev Plays := Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply
/-- The joined game with the goal `win`. -/
def judged (win : Goal (scheme Q) α) : After (face Q Z C R) α :=
  let K := after Q Z C R; ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, K.enter, fun a w => (decide ·) <$> win a w.1.1⟩
/-- The chance to meet the goal under the rules around the engine, with at most `n` runs. -/
def played (win : Goal (scheme Q) α) (n : ℕ) (A : (face Q Z C R).I × Crs (Z.setup C R) → Plays Q Z C R α) : ℝ :=
  ((judged Q Z C R win).real (rules n)).chance fun i => Prod.fst <$> (A i).serve (admit Q) 0
abbrev Under := World (Z.setup C R) × (Config (scheme Q) × Lives) × Tossed (Z.setup C R)
/-- A move of the scheme's game, which the engine passes on. -/
def below (x : Move (scheme Q)) : Plays Q Z C R (Option x.Reply) := call (MoulinBlock.Engine.Move.base (F := face Q Z C R) (.inl x))
/-- The state at the start. -/
def start : Under Q Z C R :=
  (⟨[], [], [], []⟩, (⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩, fun _ _ => False), [])
end
variable (s : Crs (Z.setup C R)) (n : ℕ)
/-- The real game as a host. -/
def real (y : Play Q Z C R) (t : Under Q Z C R) : Prog Oracle Oracle.Answer (y.Reply × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$>
    (ofCoins (MoulinBlock.Engine.answer (rules n) s (MoulinBlock.Engine.real (rules n) s) y t.1)).serve (after Q Z C R).around t.2
theorem below_real (x) (t : Under Q Z C R) : (below Q Z C R x).serve (real s n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (model Q).answer x t.2.1.1 := by
  rw [below, serve_call, real, MoulinBlock.Engine.answer, if_pos (show (face Q Z C R).outer (Sum.inl x) from rfl)]
  show _ <$> (((rest Q Z C R).functionality layout (.inl x) t.2).bind _) = _
  simp only [Rest.functionality]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
omit s
/-- The game as one program on the oracles. -/
theorem play_real (win : Goal (scheme Q) α) (B : _ → Plays Q Z C R α) : Prog.Same (Q := Oracle) (R := Oracle.Answer)
    (((judged Q Z C R win).real (rules n)).play B) (Engine.draws MoulinBlock.Engine.crs >>= fun s =>
      (B (((), fun i => if i ∈ C then some .init else none), s)).serve (real s n) (start Q Z C R) >>= fun r =>
        (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> win r.1 r.2.2.1.1) :=
  play_any (judged Q Z C R win) _ _ rfl (a := (after Q Z C R).around) (funext₂ fun x _ => by cases x <;> rfl)
theorem chance_judged (win : Goal (scheme Q) α) (B) (p) (h : Prog.Same (((judged Q Z C R win).real (rules n)).play B) p) :
    ((judged Q Z C R win).real (rules n)).chance B = (lazy Oracle.law p (fun _ => none) true).toReal := chance_real _ _ _ _ h
open Block.Witness (caps) in
/-- The coordinator notes a valid signature, and it is built from the four rounds of the signers, of which none is corrupt. -/
def built : Goal (scheme caps) (Session τ × Request τ) := fun x g => do
  pure ((← (model caps).delivered x g) ∧ Witness.Built g.log id g.state (Witness.shown g.shared.2 g.log.Corrupt x.2.msg) 0 x.1 x.2)
end Block.Joined.Path
