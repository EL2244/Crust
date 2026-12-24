import Block.Requests.Joined.Statement
import Block.Joined.Witness.Path
/-! # The real joined game as a host, with any goal -/
noncomputable section
namespace Block.Listed.Path
open Block.Joined Block.Joined.Path
open Block.Requests (τ' lists model' forgery')
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs World Tossed Top After Face Rules Rest)
open IdealSigner (Oracle)
open MoulinUnaided.Joined (serve_hosts)
attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs
variable {α β : Type}

variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

section
variable (Q Z C R)
/-- A player of both halves. -/
abbrev Plays := Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply
/-- The joined game with the goal `win`. -/
def judged (win : Goal (lists Q) α) : After (face Q Z C R) α :=
  let K := after Q Z C R; ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, K.enter, fun a w => (decide ·) <$> win a w.1.1⟩
/-- The chance to meet the goal under the rules around the engine, with at most `n` runs. -/
def played (win : Goal (lists Q) α) (n : ℕ) (A : (face Q Z C R).I × Crs (Z.setup C R) → Plays Q Z C R α) : ℝ :=
  ((judged Q Z C R win).real (rules n)).chance fun i => Prod.fst <$> (A i).serve (admit Q) 0
abbrev Under := World (Z.setup C R) × (Config (lists Q) × Lives) × Tossed (Z.setup C R)
/-- A move of the scheme's game, which the engine passes on. -/
def below (x : Move (lists Q)) : Plays Q Z C R (Option x.Reply) := call (MoulinBlock.Engine.Move.base (F := face Q Z C R) (.inl x))
/-- The state at the start. -/
def start : Under Q Z C R :=
  (⟨[], [], [], []⟩, (⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, 0), .init _⟩, fun _ _ => False), [])
end
variable (s : Crs (Z.setup C R)) (n : ℕ)
/-- The real game as a host. -/
def real (y : Play Q Z C R) (t : Under Q Z C R) : Prog Oracle Oracle.Answer (y.Reply × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$>
    (ofCoins (MoulinBlock.Engine.answer (rules n) s (MoulinBlock.Engine.real (rules n) s) y t.1)).serve (after Q Z C R).around t.2
theorem below_real (x) (t : Under Q Z C R) : (below Q Z C R x).serve (real s n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (model' Q).answer x t.2.1.1 := by
  rw [below, serve_call, real, MoulinBlock.Engine.answer, if_pos (show (face Q Z C R).outer (Sum.inl x) from rfl)]
  show _ <$> (((rest Q Z C R).functionality layout (.inl x) t.2).bind _) = _
  simp only [Rest.functionality]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
omit s
/-- The game as one program on the oracles. -/
theorem play_real (win : Goal (lists Q) α) (B : _ → Plays Q Z C R α) : Prog.Same (Q := Oracle) (R := Oracle.Answer)
    (((judged Q Z C R win).real (rules n)).play B) (Engine.draws MoulinBlock.Engine.crs >>= fun s =>
      (B (((), fun i => if i ∈ C then some (.init, fun _ => none) else none), s)).serve (real s n) (start Q Z C R) >>= fun r =>
        (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> win r.1 r.2.2.1.1) :=
  play_any (judged Q Z C R win) _ _ rfl (a := (after Q Z C R).around) (funext₂ fun x _ => by cases x <;> rfl)
theorem chance_judged (win : Goal (lists Q) α) (B) (p) (h : Prog.Same (((judged Q Z C R win).real (rules n)).play B) p) :
    ((judged Q Z C R win).real (rules n)).chance B = (lazy Oracle.law p (fun _ => none) true).toReal := chance_real _ _ _ _ h
end Block.Listed.Path
