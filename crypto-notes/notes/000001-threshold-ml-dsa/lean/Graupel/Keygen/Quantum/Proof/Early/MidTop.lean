import Graupel.Keygen.Quantum.Proof.Early.Plan
import Graupel.Keygen.Quantum.Proof.Early.MidToss
import Graupel.Keygen.Quantum.Proof.Early.MidMove
import Graupel.Keygen.Quantum.Proof.Early.IdealHost
/-! # From the middle game to the engine's network, at fixed private functions

The first part repeats Program.Proof.Wire.Ideal and Middle for any host of the tosses. The second part puts in the ideal tosses. -/
noncomputable section
namespace Graupel.Keygen.Program.Fixed.Tossed
open Classical Finset Common MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs World Tossed crs draws nth)
open MoulinUnaided.Engine (Rest)
open MoulinUnaided.Engine.Shared (game real)
section
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} [At.Tossing Γ.plan] (ρ : Rules G) (L : Limits) (K : After F α)
  (C : F.I × Crs G → MoulinUnaided.EngineWire.Code F Γ α)
attribute [local irreducible] crs
def midGame : Prog K.Z K.V Prop := do
  let s ← constants
  let (i, k) ← K.init
  let (a, z) ← (C (i, s)).serve (At.mid ρ s K) ((⟨[], [], 0⟩, k), .init Γ)
  (· = true) <$> K.last a z.1.2
/-- The second game on the string s from the rows T. -/
def hybFrom (s : Crs G) (T : MoulinUnaided.EngineWire.Rows G) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (C (y.1, s)).serve (At.hyb ρ s L K) ((⟨[], [], [], []⟩, y.2), fresh Γ, T) >>= fun r => (· = true) <$> K.last r.1 r.2.1.2
def hybGame : Prog K.Z K.V Prop := draws crs >>= fun s : Crs G => sample (each 128 fun _ => matrix) >>= fun c : Matrices =>
  hybFrom ρ L K C { s with W := fun j => nth c (G.point j - 1) } (fixedRows L G c)
def compile (x : F.I × Crs (naming L G).N) : Net F α :=
  Prod.fst <$> (C (x.1, base₀ x.2)).serve (At.compiling L x.2) (fun _ => none, fresh Γ)
/-- The compiled game on the string S. -/
def idlFrom (S : Crs (naming L G).N) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (C (y.1, base₀ S)).serve (At.idl S K ρ) ((fun _ => none, fresh Γ), ⟨[], [], [], []⟩, y.2) >>= fun r => (· = true) <$> K.last r.1 r.2.2.2
theorem hybFrom_early (s T q) : (sample (MoulinUnaided.EngineWire.value matrix T q) >>= fun y => hybFrom ρ L K C s y.2).Same (hybFrom ρ L K C s T) := by
  unfold hybFrom
  refine (Prog.Same.sample_comm (MoulinUnaided.EngineWire.value matrix T q) K.init fun y i => _).trans (Prog.Same.right _ fun i => ?_)
  rw [← LawfulMonad.bind_assoc]
  refine ((At.early_serve _ _ _ T).left _).trans ?_
  rw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun r => ?_
  rw [bind_map_left]
  dsimp only
  exact Prog.Same.sample_const _ _
theorem link_from (hG : G.Ok) (hρ : ρ.Ok) (S) : Link Eq (hybFrom ρ L K C (base₀ S) (filled S)) (idlFrom ρ L K C S) :=
  .right _ fun _ => (Link.run (At.link_hyb hG hρ) _ ⟨⟨rfl, by simp, by simp, by simp⟩, rfl, rfl, rfl⟩).bind fun _ _ h => by
    rw [h.1, h.2.2.1]; exact .refl _
theorem play_compile : (game (naming L G) ρ K).play (compile L C) =
    (decide ·) <$> ((draws crs : Prog K.Z K.V _) >>= idlFrom ρ L K C) := by
  simp only [Game.play, Hop.play, game, MoulinUnaided.Engine.Shared.under, (Hop.plays.1 _ _ _).1]
  refine (LawfulMonad.bind_assoc (m := Prog K.Z K.V) _ _ _).trans ?_
  rw [_root_.map_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [idlFrom, LawfulMonad.bind_assoc, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  let N (x : Moulin.Engine.Move F) (u : World G × K.σ) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (net ρ ((naming L G).str S) x u.1).serve K.around u.2
  have e : At.idl (Γ := Γ) S K ρ = fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (At.compiling L S x u.1).serve N u.2 := by
    funext x u; rw [At.idl, serve_serve_pair, Functor.map_map]
  erw [pure_bind, ← serve_abs (h := N) ((S, real ρ), ·) (fun _ _ => Functor.map_map ..) _ (_, y.2)]
  simp only [compile, serve_map, serve_serve_pair, e, _root_.map_bind, Functor.map_map, decide_true, Bool.and_true, Bool.decide_eq_true]
  exact bind_map_left ..
theorem ideals (hG : G.Ok) (hρ : ρ.Ok) : (Env.random K.ν).Pr (hybGame ρ L K C) ≤ (game (naming L G) ρ K).chance (compile L C) := by
  rw [chance_decide ρ K _ _ (play_compile ρ L K C), hybGame]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_draws, law_draws]
  simp only [law_sampled]
  refine (mean_crs (L := L) hG (fun s T => (Env.random K.ν).law (hybFrom ρ L K C s T) True) fun s T q => ?_).trans_le
    (mean_mono _ fun S _ => ?_)
  · rw [← (hybFrom_early ρ L K C s T q).env_law, law_sampled]
  · rw [← Env.ofReal_pr, ← Env.ofReal_pr]
    exact ENNReal.ofReal_le_ofReal ((link_from ρ L _ C hG hρ S).pr _)
end
variable {G : Setup} {α : Type} {Γ : Suite G} [At.Tossing Γ.plan] (ρ : Rules G) (L : Limits)
theorem middle (K : Rest G α) {A : MoulinUnaided.EngineWire.Attacker K.face Γ α} {n q} (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hA : Bounded A n q) :
    (Env.random K.ν).Pr (midGame ρ (K.after ρ.lay) (wired L A)) ≤ (Env.random K.ν).Pr (hybGame ρ L (K.after ρ.lay) (wired L A)) := by
  unfold midGame constants
  erw [LawfulMonad.bind_assoc]
  refine Cp.pr (V := K.V) ((Cp.refl _).bind ?_) _
  rintro s₀ _ rfl
  refine Cp.same _ fun c _ => ?_
  let s : Crs G := { s₀ with W := fun j => nth c (G.point j - 1) }
  let f (r : K.I × K.σ) := (r.1, r.2, ([] : Tossed G))
  refine Cp.bind (Cp.map (f := f) (f' := f) (Rel₂ := fun a b => a = b ∧ a.2.2 = []) ((Cp.refl K.init).mono ?_)) ?_
  · rintro r _ rfl; exact ⟨rfl, rfl⟩
  rintro ⟨i, k, _⟩ _ ⟨rfl, rfl⟩
  let u : St K Γ := ⟨0, fun _ => none, ⟨[], [], [], []⟩, fun _ => none, .init _, fixedRows L G c, fun _ _ _ => default, k, [], []⟩
  have no {β : Type} {y : β} {P : Prop} (h : none = some y) : P := nomatch h
  have := At.tri_all (s := s) (L := L) hG hρ hK shapes nevers plants (fun _ _ _ _ _ => rfl) (A (i, s)) n (desk L s.W) u (hA.messages _)
    ⟨nofun, fun _ _ => rfl, nofun, nofun, fun _ _ _ _ _ h => absurd rfl h, nofun, nofun, fun _ _ _ => no, fun _ _ _ _ _ => no, nofun,
      seeded_rows L hG c, fun a z h => absurd (if_neg fun e => z e.1) h⟩ (by simpa [u] using hA.tosses)
  refine Cp.bind (At.Tri.map (Q := fun a b _ => a = b) (this.mono fun _ _ _ h => congrArg _ h)) ?_
  rintro ⟨a, _⟩ ⟨_, _⟩ ⟨u', rfl, rfl, rfl⟩
  exact Cp.refl _
end Graupel.Keygen.Program.Fixed.Tossed
namespace Graupel.Keygen.Quantum.Early
open Classical Common MoulinUnaided.EngineWire
open MoulinUnaided.EngineWire.Tosses
open Moulin.Engine (Setup Face After Rules Crs)
open Program.Fixed (Tossed.midGame Tossed.compile Tossed.middle Tossed.ideals)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} (g : Cells Γ)

/-- The ideal tosses at g have the properties that the steps read. -/
@[reducible] def tossingAt : At.Tossing Γ.plan :=
  ⟨Lifted.hostAt g, Lifted.openAt g, Lifted.hostAt_late, Lifted.openAt_unseeded, Lifted.keeps_G, Lifted.mem_reading, Lifted.mem_commit,
    Lifted.mem_reveal, Lifted.mem_opening'⟩
theorem midAt_eq (ρ : Rules G) (K : After F α) (s : Crs G) : midAt g ρ K s = @At.mid _ _ _ _ (tossingAt g) ρ s K := by
  funext x z
  rcases x with x | (_ | _ | _ | _ | _ | _) <;> rfl
theorem fix_seq (p : Below F Γ β) (f : β → Below F Γ γ) :
    Quantum.fixSide g (p >>= f) = Quantum.fixSide g p >>= fun b => Quantum.fixSide g (f b) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem fix_map (f : β → γ) (p : Below F Γ β) : Quantum.fixSide g (f <$> p) = f <$> Quantum.fixSide g p := fix_seq g p _
theorem fix_net (p : Net F β) : Quantum.fixSide g (inNet (Γ := Γ) p) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem fix_cells (p : Prog (Lifted.Cell Γ.plan) Lifted.Cell.Ans β) :
    (Quantum.fixSide g (inCells (F := F) p)).Same (sample (fixed g p)) := by
  induction p with
  | ret a => exact (Prog.Same.sample_pure a pure).symm
  | draw l k ih => exact (Prog.Same.right (sample l) ih).trans (Prog.Same.sample_bind l (fun b => fixed g (k b)) pure).symm
  | ask x k ih => exact ih _
variable (L : Limits) (S : Crs (naming L G).N)
theorem fix_tossing (x : Tosses.Call Γ.plan) (z) :
    (Quantum.fixSide g (tossing (F := F) L S x z)).Same (@At.tossing _ _ _ (tossingAt g) L S x z) := by
  rcases x with x | _ | ⟨⟨s, e⟩, i, d⟩ | _
  case reveal =>
    rcases h : z.vowed ((s, e), i) with _ | ⟨c, _ | r⟩ <;> simp only [tossing, At.tossing, h]
    · exact fix_cells g _
    · simp only [fix_seq, fix_net]
      exact .right _ fun y => .right _ fun l => .right (sample _) fun v => .right (sample _) fun u => fix_cells g _
    · exact fix_cells g _
  all_goals exact fix_cells g _
theorem fix_compiling (x : Op F ⊕ Prim Γ) (z) :
    (Quantum.fixSide g (compiling L S (.inl x) z)).Same (@At.compiling _ _ _ (tossingAt g) L S x z) := by
  rcases x with x | (_ | _ | _ | _ | x | _)
  case inr.toss =>
    refine .trans (.of_eq (fix_map g _ _)) (.trans ((fix_tossing g L S x z.2.toss).map _) (.of_eq ?_))
    simp only [At.compiling, At.simulated, Functor.map_map]
  all_goals exact .of_eq (fix_net g _)
theorem compileAt_same (C : F.I × Crs G → MoulinUnaided.EngineWire.Code F Γ α) (x) :
    (compileAt g L C x).Same (@Tossed.compile _ _ _ _ (tossingAt g) L C x) :=
  (Prog.Same.serve_host (C (x.1, base₀ x.2)) (fix_compiling g L x.2) (fun _ => none, fresh Γ)).map Prod.fst
attribute [local irreducible] compileAt Tossed.compile in
theorem middle : Middle := fun G α K ρ Γ L g A n q hG hρ hK hA => by
  intro P
  let _ := tossingAt g
  have e : midGameAt g ρ P (Program.Fixed.wired L A) = Tossed.midGame ρ P (Program.Fixed.wired L A) := by
    simp only [midGameAt, Tossed.midGame, midAt_eq]
  rw [e, chance_same _ (compileAt_same g L _)]
  exact (Tossed.middle ρ L K hG hρ hK hA).trans (Tossed.ideals ρ L P _ hG hρ)
end Graupel.Keygen.Quantum.Early
