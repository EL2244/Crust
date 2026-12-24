import MoulinMajority.LateNames.Light.Statement
import MoulinMajority.LateNames.More.Shapes
import MoulinMajority.Proof.LightSimulator.Top
/-! # The light simulator under late names -/
open Common.Hop MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common MoulinMajority.KeyOnly
open Shared.Gauss (Key)
open Quantum (Same)
open Common (lawWith_bind)
variable {G : Setup} {σ α β : Type} {g : (x : Call) → σ → PMF (x.Reply × σ)} {Λ : PMF (Tabs G)} {w : World G}

theorem rename_keeps (a : PrepRun G) (x) : (a.rename Task.plan x).transcript = a.transcript ∧ (a.rename Task.plan x).party = a.party ∧
    (a.rename Task.plan x).wait = a.wait := by
  unfold PrepRun.rename; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem late_runs (x : Move G) (c : ℕ) : ∃ f : PrepRun G → PrepRun G, (w.late Task.plan x).runs[c]? = w.runs[c]?.map f ∧
    ∀ a, (f a).transcript = a.transcript ∧ (f a).party = a.party ∧ (f a).wait = a.wait := by
  cases x with
  | reply c' r p =>
    refine ⟨fun a => if c' = c then a.rename Task.plan p.named else a, List.getElem?_modify .., fun a => ?_⟩
    split_ifs; exacts [rename_keeps a _, ⟨rfl, rfl, rfl⟩]
  | _ => exact ⟨id, (Option.map_id_apply).symm, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem late_tables (x : Move G) : (w.late Task.plan x).tables = w.tables := by cases x <;> rfl
theorem Inv.late (i : Inv w) (x : Move G) : Inv (w.late Task.plan x) := fun c b u => by
  obtain ⟨f, e, k⟩ := late_runs (w := w) x c
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (e.symm.trans u)
  have y := i c a ha; obtain ⟨e₁, e₂, e₃⟩ := k a
  rw [late_tables]
  exact ⟨e₁ ▸ y.ok, by rw [e₁, e₂]; exact y.seat, by rw [e₁, e₃]; exact y.flow, by rw [e₁, e₂]; exact y.named⟩
theorem Fair.late (f : Fair w Λ) (x : Move G) : Fair (w.late Task.plan x) Λ := f.after (late_tables x) fun c a u v => by
  obtain ⟨f, e, k⟩ := late_runs (w := w) x c
  exact ⟨f a, by rw [e, u]; rfl, (k a).2.2.trans v⟩
def lightLate (x : Move G) (z : GameState G) : OverIdeal (x.Reply × GameState G) := host x (z.1.late Task.plan x, z.2)
theorem servedLate (hG : G.Ok) (last : α → State G → OverIdeal β) (p : Prog (Move G) Move.Reply α) : Joins (α := Unit)
    (fun _ z s => lawWith g (p.serve (hostLate (real G)) z >>= fun r => last r.1 r.2.2) s)
    fun _ z s => lawWith g (p.serve lightLate z >>= fun r => last r.1 r.2.2) s := by
  intro _ w z s Λ i f
  induction p generalizing w z s Λ with
  | ret a => exact PMF.bind_const Λ (lawWith g (last a z) s)
  | draw q k ih => exact (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ih b w z s Λ i f))
  | ask x k ih =>
    have u (h : (x : Move G) → GameState G → OverIdeal (x.Reply × GameState G)) (z) :
        lawWith g ((Prog.ask x k).serve h z >>= fun r => last r.1 r.2.2) s =
          (lawWith g (h x z) s).bind fun r => lawWith g ((k r.1.1).serve h r.1.2 >>= fun r => last r.1 r.2.2) r.2 :=
      (congrArg (lawWith g · s) (LawfulMonad.bind_assoc (h x z) _ _)).trans (lawWith_bind ..)
    have e (L) : hostLate (real G) x (retab w L, z) = MoulinMajority.host (real G) x (retab (w.late Task.plan x) L, z) := by cases x <;> rfl
    simp only [u, e]
    exact step hG (i.late x) (f.late x) x z s (V := fun y z s => lawWith g ((k y).serve (hostLate (real G)) z >>= fun r => last r.1 r.2.2) s)
      (V' := fun y z s => lawWith g ((k y).serve lightLate z >>= fun r => last r.1 r.2.2) s) fun y w z s Λ i f => ih y w z s Λ i f
theorem boxedLate (hG : G.Ok) (last : α → State G → OverIdeal β) (p : Prog (Move G) Move.Reply α) :
    Same (p.serve lightLate .init >>= fun r => last r.1 r.2.2) (p.serve (hostLate (real G)) .init >>= fun r => last r.1 r.2.2) := by
  intro σ g s
  refine (servedLate hG last p () (GameState.init : GameState G).1 _ s (pure []) nofun ⟨fun L m => ?_, fun I j _ _ => ?_⟩).symm.trans (PMF.pure_bind ..)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨rfl, fun _ _ _ _ _ => rfl⟩
  · exact ((PMF.pure_bind ([] : Tabs G) fun L => (unif (Table G)).map (put I j · L)).trans (PMF.map_const (unif (Table G)) [])).symm
theorem sameLate (hG : G.Ok) (A : Adversary G Win) : Same ((withLate G).run A ()) ((simulatorLate G).run A ()) := by
  have e (h : (x : Move G) → GameState G → OverIdeal (x.Reply × GameState G)) : ((A ()).serve (fun x z => lowered (h x z)) .init >>= fun r =>
      lowered (Sim.last r.1 r.2.2)) = lowered ((A ()).serve h .init >>= fun r => Sim.last r.1 r.2.2) := by
    rw [lowered_serve, lowered_bind]
  refine Same.aside _ ((Same.of_eq (e lightLate)).trans (Same.trans (fun σ h s => ?_) (Same.of_eq (e (hostLate (real G))).symm)))
  rw [lowered_law, lowered_law]
  exact boxedLate hG Sim.last (A ()) _ _ s
theorem leadsLate (all : Bool) : ShapedAbove (keptLate G all) Move.isOra Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  have a := steps_light (G := G) (c := Sum.elim Call.isOra fun _ => true) (w := 1024) (A := 1) (B := 0) (fun _ => le_rfl)
    (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num)
  have b := steps_light (G := G) (c := onBelow (!Call.isOra ·)) (w := 32) (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)
  refine ⟨ansSim, fun z : GameState G => z.1.Oks ∧ z.2.Tame, ⟨fun s x h => ?_, reads_sim.weigh⟩,
    ⟨a.first, fun x s h i => a.host x _ h ⟨late_oks i.1 x, i.2⟩, fun o => a.last _⟩,
    ⟨b.first, fun x s h i => b.host x _ h ⟨late_oks i.1 x, i.2⟩, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
  cases x with
  | online y => cases y <;> first | rfl | cases h
  | _ => cases h
theorem passesLate (all : Bool) : KeyOnly.Forwards (keptLate G all) Move.isOra Call.isOra := fun x s h => by
  rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem run_kept (all : Bool) (A : Adversary G Win) : (keptLate G all).run A = (withLate G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, keptLate, e, bind_map_left]
  rfl
theorem servesLate : ServesLate := fun G hG => by
  refine ⟨sameLate hG, fun κ all => ⟨⟨fun A i => ?_, fun _ => rfl, ?_, ?_, ?_⟩, fun A i => ?_, fun _ => rfl, ?_, ?_, ?_⟩⟩
  · simp only [forgingLate, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_kept]
    exact (run_same _ (run_same _ (run_same _ fun _ => sameLate hG _)) i).trans (.of_eq (forger_eq ..))
  · exact joined κ (leadsLate all) (leads_for _) (made_solver (I' := (Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact KeyOnly.Forwards.comp (L := keptLate G all) (passesLate all) (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))
  · simp only [findingLate, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_kept]
    exact run_same _ (run_same _ (run_same _ fun _ => sameLate hG _)) i
  · exact joined κ (leadsLate all) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact KeyOnly.Forwards.comp (L := keptLate G all) (passesLate all) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))
theorem algorithmsLate : AlgorithmsLate := fun G κ all ok => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  have : Nonempty Pair := ⟨0⟩
  obtain ⟨sm, -⟩ := KeyOnly.shapes G κ
  obtain ⟨⟨-, -, a, b, c⟩, -, -, a', b', c'⟩ := (servesLate G ok).2 κ all
  exact ⟨Hop.Shaped.reduction a (fun _ => rfl) rfl b (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Common.Out) (.inr (.inr ⟨c, le_rfl⟩)),
    Hop.Shaped.reduction a' (fun _ => rfl) rfl b' (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Common.Out) (.inr (.inr ⟨c', le_rfl⟩))⟩
theorem sameAdvantage : SameAdvantage := fun G κ A ok => Forms.nma_same _ _ fun k => (((servesLate G ok).2 κ false).1.1 A _)
end MoulinMajority.LightSimulator
