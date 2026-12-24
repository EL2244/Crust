import Refine.Nunatak.Statement.KeygenBound
import Refine.Nunatak.Proof.Keygen.Game.Mean
/-! # The game on the public calls and the model's game, with the same draws -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen Function MeasureTheory
open Wire (world)
open Game (Tables Points Coded code padName linkMac mean Takes Rec Twin tabled tables)
open Linked (Outside Identity Keyed)
open Engine.Keygen.Bind (Note byFunction)

abbrev Runs (B : Hashes) (Yb : Type) := List (Engine.Keygen.Bind.Run field (kem B) (Rec Yb))
variable {B : Hashes} {Yb α : Type} [Fintype Yb] [Nonempty Yb] (h : Coded) (C : Outside B) (T : Tables B)
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Identity)
/-- The host of the model's game, with its oracles answered by the table. -/
def modelHost (x : Call field (kem B) ⊕ Engine.Keygen.Bind.Ask field (kem B) Yb) (rs : Runs B Yb) :
    world.Prog (Two Call.Reply Engine.Keygen.Bind.Ask.Reply x × Runs B Yb) :=
  (Engine.Keygen.Bind.host (X := Empty) (RX := fun e => e.elim) c (code h) (padName B) (linkMac B) F expandA
    (byFunction (digest B keys)) x rs).via (tabled T)
/-- A move through the relay, against the model's game. -/
def below (m : Move B Yb) (N : List Game.Note) (rs : Runs B Yb) : world.Prog ((m.Reply × List Game.Note) × Runs B Yb) :=
  (relay c m N).serve (modelHost h T F c keys) rs
/-- The move gives one reply on both sides and keeps Inv. -/
def Matched (Inv : World B → List Game.Note → Runs B Yb → Prop) (m : Move B Yb) : Prop := ∀ w N rs, Inv w N rs →
  Twin (fun a b => a.1 = b.1.1 ∧ Inv a.2 b.1.2 b.2) (host c C T F keys m w) (below h T F c keys m N rs)
theorem twin_run {Inv} (step : ∀ m, Matched h C T F c keys Inv m) (A : Adversary B Yb α) {w N rs} (i : Inv w N rs) :
    Twin (fun a b => a.1 = b.1.1 ∧ Inv a.2 b.1.2 b.2) (A.serve (host c C T F keys) w)
      ((A.serve (relay c) N).serve (modelHost h T F c keys) rs) := by
  induction A generalizing w N rs with
  | ret a => exact .ret ⟨rfl, i⟩
  | draw l k ih => exact .draw l fun x => ih x i
  | ask m k ih =>
    show Twin _ (host c C T F keys m w >>= _) ((relay c m N >>= _).serve _ _)
    rw [Common.serve_seq]
    refine (step m w N rs i).bind fun a b r => ?_
    obtain ⟨⟨r₁, N'⟩, rs'⟩ := b
    obtain ⟨e, i⟩ := r
    dsimp only at e i ⊢
    rw [e]; exact ih r₁ i
/-- The model's game, with its oracles as calls. -/
def bindGame (E : α → List (Note (kem B)) → Prop) (A : Engine.Keygen.Bind.Adversary field (kem B) Yb α) :
    Prog (Call field (kem B)) Call.Reply Prop :=
  ((fun y => E y.1 (y.2.map Engine.Keygen.Bind.Run.note)) <$> Engine.Keygen.Bind.play (X := Empty) (RX := fun e => e.elim) c (code h)
    (padName B) (linkMac B) F expandA (byFunction (digest B keys)) A).via fun
    | .inl x => call x
    | .inr e => e.elim
theorem fixed_bind (E : α → List (Note (kem B)) → Prop) (A : Adversary B Yb α) : fixed T (bindGame h F c keys E (toBind c A)) =
    fixed (fun _ => ()) ((fun y => E y.1.1 (y.2.map Engine.Keygen.Bind.Run.note)) <$>
      (A.serve (relay c) []).serve (modelHost h T F c keys) []) := by
  rw [← Game.fixed_via (Q := world.Q) (S := world.R) (fun _ => ())]
  congr 1
  unfold bindGame Engine.Keygen.Bind.play toBind
  rw [Common.via_via, Common.via_map, Common.via_serve, Common.serve_map, Functor.map_map]
  congr 2
  funext x s
  unfold modelHost
  congr 1
  funext y
  rcases y with z | e
  exacts [Common.via_call _ _, e.elim]
theorem chance_eq (E : α → List (Note (kem B)) → Prop) (A : Engine.Keygen.Bind.Adversary field (kem B) Yb α) :
    Engine.Keygen.Bind.chance c (code h) (padName B) (linkMac B) F expandA (byFunction (digest B keys)) E A =
      (∫⁻ T, fixed T (bindGame h F c keys E A) True ∂tables B).toReal := by
  unfold Engine.Keygen.Bind.chance Env.Pr
  rw [Env.law_random, Threshold.Witness.lazy_eq_lintegral]
  refine congrArg _ (lintegral_congr fun T => congrArg (fun p => fixed T p True) (congrArg (Prog.via · _) (funext fun x => ?_)))
  rcases x with _ | e
  exacts [rfl, e.elim]
/-- What the moves must meet for each table with no node as a point. -/
def Steps : Prop := Words64 → ∀ (h : Coded) (B : Hashes) (C : Outside B) (T : Tables B) (Yb : Type) [Fintype Yb] [Nonempty Yb]
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Identity), Points B T → Takes B → Game.Expands B F → Keyed keys →
  ∃ Inv, Inv ⟨[], false⟩ [] [] ∧ (∀ w N rs, Inv w N rs → w.runs.map (·.note) = rs.map (·.note) ∧
    (Engine.Keygen.Bind.Collides (w.runs.map (·.note)) ↔ Clash B keys (w.runs.map (·.note)))) ∧ ∀ m, Matched h C T F c keys Inv m
theorem carried_of (S : Steps) : Carried := fun W h B C Yb α _ _ F c keys E A t e k => by
  unfold chance
  rw [chance_eq, Game.mean_eq]
  refine congrArg _ (lintegral_congr_ae (Game.points.mono fun T p => ?_))
  obtain ⟨Inv, start, notes, step⟩ := S W h B C T Yb F c keys p t e k
  refine congrArg (· True) (?_ : Common.fixed _ _ = fixed T _)
  rw [fixed_bind]
  exact (twin_run h C T F c keys step A start).eq _ fun a b r => by rw [r.1, (notes _ _ _ r.2).1]
/-- The model's collisions are clashes of the hash. -/
def Clashes : Prop := Words64 → ∀ (_ : Coded) (B : Hashes) (C : Outside B) (Yb α : Type) [Fintype Yb] [Nonempty Yb]
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Identity) (A : Adversary B Yb α), Takes B → Game.Expands B F →
  Keyed keys → chance c C F keys (fun _ => Engine.Keygen.Bind.Collides) A = chance c C F keys (fun _ => Clash B keys) A
theorem clashes_of (S : Steps) : Clashes := fun W h B C Yb α _ _ F c keys A t e k => by
  unfold chance
  rw [Game.mean_eq, Game.mean_eq]
  refine congrArg _ (lintegral_congr_ae (Game.points.mono fun T p => ?_))
  obtain ⟨Inv, start, notes, step⟩ := S W h B C T Yb F c keys p t e k
  have twin := twin_run h C T F c keys step A start
  refine congrArg (· True) ((twin.eq _ (E' := fun b => Clash B keys (b.2.map (·.note))) fun a b r => ?_).trans
    (twin.eq _ fun a b r => ?_).symm)
  · rw [← (notes _ _ _ r.2).1]; exact propext (notes _ _ _ r.2).2
  · rw [← (notes _ _ _ r.2).1]

end Refine.Nunatak.Keygen.Bound
