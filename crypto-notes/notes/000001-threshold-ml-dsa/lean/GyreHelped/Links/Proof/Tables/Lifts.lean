import GyreHelped.Links.Proof.Tables.Draw
import GyreHelped.Links.Proof.Tables.Flat
/-! # The simulator inside the ideal game is game I -/
noncomputable section
namespace GyreHelped.Links
open Classical Function Common Common.Channels GyreHelped.Engine
open scoped ENNReal
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

theorem lazy_map' {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : α → β) (c : Prog Z V α) (T : Tab V) :
    lazy ν (f <$> c) T = (lazy ν c T).map f := by
  refine ext_mean fun φ => ?_
  rw [lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map, mean_map]
  exact mean_lawWith_map (ro ν) (fun r => φ r.1) f c T
/-- The ideal game's private oracles and the simulator's own tables. -/
abbrev Sides (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := (Empty ⊕ Oracle p L) ⊕ Own p L κ
abbrev Sides.Out : Sides p L κ → Type := Two (Two (fun _ => Unit) Oracle.Reply) Own.Out
def deepOf : Sides p L κ → Deep p L κ
  | .inl (.inl e) => e.elim
  | .inl (.inr (.coin x)) => .inr (.coin x)
  | .inl (.inr (.g x)) => .inr (.g x)
  | .inl (.inr (.stream lab g a j)) => .inr (.stream lab g a j)
  | .inl (.inr (.pad1 d)) => .inr (.pads1 d)
  | .inl (.inr (.pad2 d)) => .inr (.pads2 d)
  | .inl (.inr (.pad3 d)) => .inr (.pads3 d)
  | .inr x => .inl x
def readOf : (x : Sides p L κ) → (deepOf x).Out → x.Out
  | .inl (.inl e), _ => e.elim
  | .inl (.inr (.coin _)), v | .inl (.inr (.g _)), v | .inl (.inr (.stream ..)), v | .inr _, v => v
  | .inl (.inr (.pad1 d)), v => shareOut (d.1.1.req.signers \ p.Cs) v
  | .inl (.inr (.pad2 d)), v => shareOut (d.1.1.req.signers \ p.Cs) v
  | .inl (.inr (.pad3 d)), v => shareOut (d.1.1.req.signers \ p.Cs) v
theorem deepOf_injective : Injective (deepOf (p := p) (L := L) (κ := κ)) := by
  rintro ((e | a) | a) y h
  · exact e.elim
  all_goals rcases y with (e | b) | b
  all_goals try exact Empty.elim ‹Empty›
  · cases a <;> cases b <;> simp only [deepOf, Sum.inr.injEq, reduceCtorEq, Block.coin.injEq, Block.g.injEq, Block.stream.injEq,
      Block.pads1.injEq, Block.pads2.injEq, Block.pads3.injEq] at h
    all_goals first | (subst h; rfl) | (obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)
  · cases a <;> simp [deepOf] at h
  · cases b <;> simp [deepOf] at h
  · simp only [deepOf, Sum.inl.injEq] at h; rw [h]
theorem readOf_law (x : Sides p L κ) :
    (deepOf x).law.map (readOf x) = sideLaw (sideLaw (fun e : Empty => e.elim) Oracle.law) Own.law x := by
  rcases x with (e | x) | x
  · exact e.elim
  · cases x
    case coin | g | stream => exact PMF.map_id _
    all_goals exact zs_fill _
  · exact PMF.map_id _

variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- An adversary with tables of its own, in the ideal game's play on the table `ω`, is a run on the deep tables. -/
theorem play_deep {α : Type} (ω : Table p L) (X : Prog (Engine.Move p L ⊕ Own p L κ) (Two Engine.Move.Reply Own.Out) α) :
    Env.closed.law (aside Oracle.law ((aside Own.law X).serve (answer H expandA sl ω) Engine.State.empty)) =
      lazy Deep.law (X.serve (low₀ H expandA sl ω) .empty) fun _ => none := by
  rw [closed_law fun e : Empty => e.elim, lazy_aside, aside_serve, lazy_aside]
  refine (lazy_relabel deepOf readOf deepOf_injective readOf_law _ fun _ => none).trans ?_
  rw [via_serve]
  congr 2
  funext x s
  rcases x with mv | x
  · simp only [liftHost, low₀, via_via, via_call]
    congr 1
    funext y
    rcases y with e | y
    · exact e.elim
    · cases y <;> rfl
  · rfl
theorem accepted_le (pk : (Rho × Mat) × Vec 6 Fq) (m : Bytes) (σ : Sig) (P : Prop) :
    ind (Accepted H pk m σ ∧ P) ≤ mean (Env.closed.law (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (PK.of pk.1 pk.2) m σ))
      fun a => ind (a ∧ P) := by
  by_cases h : Accepted H pk m σ ∧ P
  swap; · rw [ind_neg h]; exact zero_le
  have e : (Env.closed.law (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (PK.of pk.1 pk.2) m σ)) True = 1 :=
    (ENNReal.toReal_eq_one_iff _).1 h.1
  simp only [h.2, and_true]
  rw [mean_ind_true, e]
  exact ind_le_one _
theorem closed_bind {α β : Type} (c : Prog Empty Nil α) (f : α → Prog Empty Nil β) :
    Env.closed.law (c >>= f) = (Env.closed.law c).bind fun a => Env.closed.law (f a) := by
  simp only [Env.closed, Env.law_fixed]; exact fixed_bind' _ c f

theorem lifts : Lifts := fun p L sl κ cap H E 𝒜 count n _ _ _ _ _ _ _ _ => by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let X (z : Seeds p L κ cap.runs) := ((𝒜 z.keys₀).serve (answerWith Role.Bad cap.n H E sl) .empty).serve (respond cap z) (.empty, .empty)
  have game : (Layer.W H E).env.law (Engine.game H E sl count n (simulator cap H E sl 𝒜)) True =
      mean (unif (Table p L)) fun ω => mean (Kem.seeds κ ((net p L).host (S := cap.runs))) fun z =>
        mean (lazy Deep.law ((X z).serve (low₀ H E sl ω) .empty) fun _ => none) fun y =>
          mean (Env.closed.law (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55
            (PK.of (keyOf E ω y.2 y.1.1.1.1).1 (keyOf E ω y.2 y.1.1.1.1).2) y.1.1.1.2.1 y.1.1.1.2.2)) fun a =>
            ind (a ∧ y.1.1.1.1 ∈ y.2.born ∧ ¬ y.2.Signed y.1.1.1.1 y.1.1.1.2.1 ∧ y.2.born.length ≤ count ∧
              ∀ r' ∈ y.2.born, (y.2.lanes r').length ≤ n) := by
    rw [← mean_ind_true]
    show mean (Env.closed.law ((play H E sl (simulator cap H E sl 𝒜) : Prog Empty Nil _) >>= fun w =>
      (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (PK.of (keyOf E w.2.2 w.2.1 w.1.1).1 (keyOf E w.2.2 w.2.1 w.1.1).2)
        w.1.2.1 w.1.2.2 >>= fun a => pure (a ∧ w.1.1 ∈ w.2.1.born ∧ ¬ w.2.1.Signed w.1.1 w.1.2.1 ∧ w.2.1.born.length ≤ count ∧
          ∀ r' ∈ w.2.1.born, (w.2.1.lanes r').length ≤ n) : Prog Empty Nil Prop))) ind = _
    rw [closed_bind, mean_bind, play, Env.law_sample_seq, mean_bind]
    refine congrArg _ (funext fun ω => ?_)
    rw [closed_bind, mean_bind, simulator, serve_seq, serve_sample, bind_map_left, aside_sample, Env.law_sample_seq, mean_bind]
    refine congrArg _ (funext fun z => ?_)
    rw [play_deep, serve_map, lazy_map', mean_map]
    refine congrArg _ (funext fun y => ?_)
    rw [Env.law_pure, mean_pure]
    dsimp only
    rw [closed_bind, mean_bind]
    exact congrArg _ (funext fun a => by rw [Env.law_pure, mean_pure])
  rw [game, mean_comm]
  refine mean_mono _ fun ω _ => mean_mono _ fun z _ => ?_
  refine le_trans ?_ ((low_le H E sl ω (X z) (fun y => ind (IdealWins H E count n ω y.1.1.1 y.2)) fun _ => ind_le_one _).trans
    (mean_mono _ fun y _ => accepted_le H _ _ _ _))
  rw [serve_serve_pair, lazy_map', mean_map]
  rfl
end GyreHelped.Links
